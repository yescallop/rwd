#!/usr/bin/env python3
"""Verify the Lean build, audited paper links, axioms, and cold PDF."""
from __future__ import annotations

import argparse
from collections import Counter
from graphlib import CycleError, TopologicalSorter
from hashlib import sha256
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
RWD_LEAN = ROOT / "Rwd.lean"
RWD_DIR = ROOT / "Rwd"
PAPER_TEX = ROOT / "paper" / "rwd.tex"
README_MD = ROOT / "README.md"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MAIN_THEOREM = "Rwd.mainConjecture"
MAIN_DEFINITION = "Rwd.MainConjecture"
CLASSIFICATION = "Rwd.StepList.treatProb_eq_maximum_iff_hasMaximizingGeometry"
SHAPES = ("HasMaximizingGeometry", "HasTransverseOpenHalfPlane", "HasStrictPentagon")
REFERENCE = ROOT / "scripts" / "Reference.lean"
REFERENCE_REPORTS = [
    "Reference.sameBound", "Reference.sameClassification",
    "Reference.mainConjecture", "Reference.treatProb_eq_maximum_iff_hasMaximizingGeometry",
]
# Exact audited Conjecture 4.1 block; the named theorem is a separate paper item.
AUDITED_CONJECTURE_SHA256 = "06209bc82e7048666b31eae63cd1545243ccae9eee35abd992a713412020b615"
IDENT = r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*"
ENVIRONMENTS = "theorem|lemma|proposition|corollary|definition|conjecture|problem|remark"
STATEMENT = re.compile(
    r"\\begin\{(" + ENVIRONMENTS + r")\}"
    r"(.*?)\\end\{\1\}", re.S
)
LEANOK = re.compile(r"(?<!\\)\\leanok(?![A-Za-z@])")
AXIOM_REPORT = re.compile(
    r"^'(" + IDENT + r")'\s+(?:depends\s+on\s+axioms:\s*\[([^\]]*)\]"
    r"|does\s+not\s+depend\s+on\s+any\s+axioms)[ \t]*$", re.M
)
DECL = re.compile(
    r"^\s*(?:@\[[^\]\n]*\]\s*)*"
    r"(?P<modifiers>(?:(?:private|protected|public|noncomputable|unsafe|partial|meta)\s+)*)"
    r"(?P<kind>def|theorem|lemma|structure|abbrev|inductive|coinductive|class(?:\s+inductive)?"
    r"|opaque|instance|axiom|constant|alias)\s+"
    r"(?P<name>" + IDENT + r"|«[^»]+»)(?![A-Za-z0-9_'.])"
)


def find_lake() -> str:
    found = shutil.which("lake")
    if found:
        return found
    elan_lake = pathlib.Path.home() / ".elan" / "bin" / "lake"
    if elan_lake.exists():
        return str(elan_lake)
    raise FileNotFoundError("lake not found on PATH or at ~/.elan/bin/lake")


def strip_tex_comments(tex: str) -> str:
    """Remove unescaped TeX percent comments, preserving line boundaries."""
    return re.sub(r"(?m)(?<!\\)((?:\\\\)*)%[^\n]*", r"\1", tex)


def tex_body(tex: str) -> str:
    text = strip_tex_comments(tex)
    # Examples in verbatim material are not blueprint metadata.
    text = re.sub(r"\\verb\*?([^a-zA-Z\s]).*?\1", "", text)
    text = re.sub(
        r"\\begin\{(verbatim\*?|lstlisting)\}.*?\\end\{\1\}", "", text, flags=re.S
    )
    text = text.partition(r"\begin{document}")[2]
    return text.partition(r"\end{document}")[0]


def macro_args(text: str, name: str) -> list[str]:
    pattern = r"(?<!\\)\\" + re.escape(name) + r"\s*\{([^{}]*)\}"
    return re.findall(pattern, text)


def split_items(values: list[str]) -> list[str]:
    return [name.strip() for value in values for name in value.split(",") if name.strip()]


def extract_lean_tags(tex: str) -> list[str]:
    return split_items(macro_args(tex_body(tex), "lean"))


def scrub_lean(source: str) -> str:
    """Mask comments and quoted strings, including nested Lean block comments."""
    i, level, string = 0, 0, False
    out = []
    while i < len(source):
        ch, pair = source[i], source[i:i + 2]
        if string:
            if pair == '\\"' or pair == "\\\\":
                out.append("  ")
                i += 2
                continue
            if ch == '"':
                string = False
        elif pair == "/-":
            level += 1
            out.append("  ")
            i += 2
            continue
        elif level and pair == "-/":
            level -= 1
            out.append("  ")
            i += 2
            continue
        elif not level and pair == "--":
            j = source.find("\n", i)
            if j < 0:
                j = len(source)
            out.append(" " * (j - i))
            i = j
            continue
        elif not level and ch == '"':
            string = True
            out.append(" ")
            i += 1
            continue
        out.append(ch if ch == "\n" or (not level and not string and ch != '"') else " ")
        i += 1
    return "".join(out)


def source_names(code: str) -> dict[str, str]:
    """Read ordinary named declarations with their declared Lean namespace."""
    scopes: list[tuple[str, str]] = []
    names: dict[str, str] = {}
    for line in code.splitlines():
        scope = re.match(r"^\s*namespace\s+(" + IDENT + r")\s*$", line)
        if scope:
            scopes.append(("namespace", scope[1]))
            continue
        if re.match(r"^\s*(?:@\[[^\]\n]*\]\s*)*(?:(?:public|private)\s+)?section\b", line):
            scopes.append(("section", ""))
            continue
        if re.match(r"^\s*end(?:\s+" + IDENT + r")?\s*$", line):
            if scopes:
                scopes.pop()
            continue
        decl = DECL.match(line)
        if not decl or "private" in decl["modifiers"].split():
            continue
        name = decl["name"]
        if name.startswith("_root_."):
            full = name.removeprefix("_root_.")
        else:
            parts = [value for kind, value in scopes if kind == "namespace"]
            full = ".".join([*parts, name])
        names[full] = decl["kind"]
    return names


def tex_fields(text: str, separator: str) -> list[str]:
    """Split at unescaped separators outside balanced TeX groups."""
    i, start, braces = 0, 0, 0
    result = []
    while i < len(text):
        if braces == 0 and text.startswith(separator, i):
            result.append(text[start:i].strip())
            i += len(separator)
            start = i
            continue
        if text[i] == "\\" and i + 1 < len(text):
            i += 2
            continue
        if text[i] == "{":
            braces += 1
        elif text[i] == "}":
            braces -= 1
        i += 1
    result.append(text[start:].strip())
    return result


def within_rwd(name: str) -> str:
    return name if name.startswith("Rwd.") else "Rwd." + name


def check_modules(
    row: str, names: list[str], modules: tuple[str, ...], origins: dict[str, str] | None,
    errors: list[str],
) -> None:
    if origins is None:
        return
    declared = set(modules)
    actual = {origins[name] for name in names if name in origins}
    for name in names:
        if name in origins and origins[name] not in declared:
            errors.append(f"{row}: {name} comes from {origins[name]}, not {sorted(declared)}")
    if all(name in origins for name in names) and declared - actual:
        errors.append(f"{row}: extra module names {sorted(declared - actual)}")


def table_inventory(
    body: str, errors: list[str], origins: dict[str, str] | None = None,
) -> tuple[list[str], dict[str, list[str]]]:
    blocks = re.findall(r"\\begin\{xltabular\}(.*?)\\end\{xltabular\}", body, re.S)
    tables = [b for b in blocks if "tab:leanmap" in macro_args(b, "label")]
    if (len(tables) != 1 or body.count(r"\begin{xltabular}") != 1
            or body.count(r"\end{xltabular}") != 1):
        errors.append("paper/rwd.tex: expected exactly one xltabular with label tab:leanmap")
        return [], {}
    table = re.split(r"\\label\s*\{tab:leanmap\}", tables[0], maxsplit=1)[1]
    if r"\endlastfoot" in table:
        table = table.split(r"\endlastfoot", 1)[1]
    inventory: list[str] = []
    rows: dict[str, list[str]] = {}
    row_keys: set[tuple[str, tuple[str, ...]]] = set()
    for row in tex_fields(table, r"\\"):
        row = re.sub(r"^\s*\[[^\]\n]*\]\s*", "", row)
        columns = tex_fields(row, "&")
        if len(columns) == 1 or "paper item" in columns[0].casefold():
            continue
        refs = macro_args(columns[0], "cref") + macro_args(columns[0], "Cref")
        if len(columns) != 4 or len(refs) != 1:
            errors.append(f"Table 1: expected four columns and one statement reference: {row[:90]}")
            continue
        label = refs[0].strip()
        modules = tuple(
            within_rwd("".join(macro_args(module, "leancode")).strip())
            for module in tex_fields(columns[1], ",")
        )
        names = [within_rwd(name.strip()) for name in macro_args(columns[2], "leancode")]
        if not names:
            errors.append(f"Table 1: row {label} has no declarations")
        if any(not re.fullmatch(IDENT, m.rstrip(".*")) for m in modules):
            errors.append(f"Table 1: row {label} has a malformed module field")
        status = "Statement" if label == "conj:main" else "Verified"
        code = rf"\\leancode\{{(?!Rwd\.){IDENT}\}}"
        if (not re.fullmatch(r"\\[cC]ref\{[\w:.-]+\}", columns[0])
                or not re.fullmatch(code, columns[1])
                or not re.fullmatch(rf"{code}(?:\s*,\s*{code})*", columns[2])
                or columns[3] != status):
            errors.append(f"Table 1: {label} needs relative names and status {status}")
        key = (label, tuple(sorted(modules)))
        if key in row_keys:
            errors.append(f"Table 1: duplicate row for {label} and {modules}")
        row_keys.add(key)
        rows.setdefault(label, []).extend(names)
        check_modules(f"Table 1 row {label}", names, modules, origins, errors)
        inventory.extend(names)
    return inventory, rows


def readme_inventory(
    readme: str, errors: list[str], origins: dict[str, str] | None = None
) -> list[str]:
    section = re.split(r"(?m)^## Formalization Status\s*$", readme, maxsplit=1)
    if len(section) != 2:
        errors.append("README.md: missing Formalization Status")
        return []
    body = re.split(r"(?m)^#{1,6}\s", section[1], maxsplit=1)[0]
    inventory: list[str] = []
    have_header = False
    header = ["Module", "Key Declarations (under `Rwd`)", "Scope", "Status"]
    seen_modules = set()
    for line in body.splitlines():
        line = line.strip()
        if not line.startswith("|"):
            continue
        cols = [s.strip() for s in line.strip("|").split("|")]
        if len(cols) < 2:
            errors.append(f"README.md: malformed inventory row: {line[:90]}")
            continue
        if cols[0] == "Module" and "Key Declarations" in cols[1]:
            if have_header or cols != header:
                errors.append("README.md: expected one four-column declaration table")
            have_header = True
            continue
        if re.fullmatch(r":?-+:?", cols[0]):
            continue
        mods = re.findall(r"`([^`]+)`", cols[0])
        if not have_header or len(cols) != 4 or not mods or any(
            not m.startswith("Rwd.") for m in mods
        ):
            errors.append(f"README.md: malformed inventory row: {line[:90]}")
            continue
        names = [within_rwd(name.strip()) for name in re.findall(r"`([^`]+)`", cols[1])]
        if not names:
            errors.append(f"README.md: row {cols[0]} has no declarations")
        code = rf"`(?!Rwd\.){IDENT}`"
        if (not re.fullmatch(rf"`Rwd\.{IDENT}`", cols[0]) or mods[0] in seen_modules
                or not re.fullmatch(rf"{code}(?:\s*,\s*{code})*", cols[1])
                or not cols[2] or cols[3] != "Verified"):
            errors.append(f"README.md: expected one Verified row for {mods[0]} with relative names")
        seen_modules.add(mods[0])
        check_modules("README row", names, tuple(mods), origins, errors)
        inventory.extend(names)
    if not have_header:
        errors.append("README.md: missing Key Declarations inventory table")
    return inventory


def check_opening(tex: str, readme: str, errors: list[str]) -> None:
    """Keep the question identical and the solution below the spoiler break."""
    before, page, after = tex_body(tex).partition(r"\clearpage")
    prefix, quote, rest = before.partition(r"\begin{quote}")
    question, endquote, _ = rest.partition(r"\end{quote}")
    if (not page or macro_args(before, "section") != ["Informal Problem"]
            or not prefix.rstrip().endswith("The problem is posed informally as follows:")
            or not quote or not endquote or macro_args(after, "section")[:3] != [
                "Mathematical Formalization", "Symmetries and Structural Remarks",
                "The Conjecture and Baseline Results"]):
        errors.append("paper/rwd.tex: expected the informal problem before the formal sections")

    intro, start, rest = readme.partition("<details>")
    answers, end, tail = rest.partition("</details>")
    summary = re.match(r"\s*<summary>(.*?)</summary>", answers, re.S)
    if (not start or not end or readme.count("<details>") != 1 or readme.count("</details>") != 1
            or not summary or re.findall(r"^## .+$", intro, re.M) != ["## Informal Problem"]
            or not re.search(r"(?m)^### Conjecture$", answers)
            or re.findall(r"^## .+$", answers, re.M) != [
                "## Repository Structure", "## Formalization Status"]
            or not re.search(r"(?m)^## Building the Project$", tail)):
        errors.append("README.md: fold the solution through Formalization Status")
    target = r"2\s*/\s*\(\s*n\s*-\s*1\s*\)|\\[dt]?frac\s*\{2\}\s*\{n\s*-\s*1\}"
    spoiler = (rf"{target}|staircase|pentagon|separating\s*step|transverse\s+open\s+half"
               r"|conj:main|thm:(?:main|classification)")
    preamble = strip_tex_comments(tex).partition(r"\begin{document}")[0]
    visible = [preamble, before, intro, summary[1] if summary else "", tail]
    if re.search(spoiler, "\n".join(visible), re.I):
        errors.append("keep the answers behind the page break and the README fold")
    if not re.search(target, answers) or not re.search(target, after):
        errors.append("state the sharp bound in both answers")

    def opening(text: str) -> str:
        body = text.partition("*Formalization note:*")[0].strip().replace("---", "\u2014")
        return "\n\n".join(" ".join(p.split()) for p in re.split(r"\n\s*\n", body) if p.strip())

    problem = opening(question)
    if not problem.endswith("?") or problem != opening(intro.partition("## Informal Problem")[2]):
        errors.append("the paper and README need the same opening question")
    for phrase in ("dog", "flat plane", "home", "list of", "positive distance",
                   "uniformly random order", "straight line", "continuous path", "treat"):
        if not re.search(rf"\b{phrase}\b", problem, re.I):
            errors.append(f"missing from the opening problem: {phrase}")


def inventory_counts(
    tex: str, readme: str, errors: list[str], origins: dict[str, str] | None = None,
) -> list[str]:
    body = tex_body(tex)
    tags = extract_lean_tags(tex)
    if not body.strip():
        errors.append("paper/rwd.tex: missing document body")

    # 4. The original audited statement and the new checked theorem are distinct.
    statements: dict[str, list[str]] = {}
    dependencies: dict[str, list[str]] = {}
    headlines = {"thm:main": MAIN_THEOREM, "thm:classification": CLASSIFICATION}
    block_tags: list[str] = []
    definition_block = 0
    theorem_block = 0
    for block in STATEMENT.finditer(body):
        text = block[2]
        lean = macro_args(text, "lean")
        names = split_items(lean)
        uses = macro_args(text, "uses")
        # A numbered equation inside a statement may have a separate label.
        outer = re.sub(r"\\begin\{equation\}.*?\\end\{equation\}", "", text, flags=re.S)
        labels = macro_args(outer, "label")
        prefix = r"\s*(?:\[[^\n]*\]\s*)?\\label\{[^{}]+\}\s*\\lean\{[^{}]+\}"
        if block[1] != "conjecture":
            prefix += r"\s*\\leanok\b"
        if uses:
            prefix += r"\s*\\uses\{[^{}]*\}"
        if (not names or len(lean) != 1 or not re.match(prefix, text)
                or not re.fullmatch(rf"\s*{IDENT}(?:\s*,\s*{IDENT})*\s*", lean[0])
                or len(LEANOK.findall(text)) != int(block[1] != "conjecture")
                or len(uses) > 1
                or (not uses and labels not in (["def:steplist"], ["def:positive-word"]))):
            errors.append(f"paper/rwd.tex: missing or misplaced blueprint tags in {labels}")
        if block[1] == "conjecture" and names != [MAIN_DEFINITION]:
            errors.append("paper/rwd.tex: only the original target is a conjecture")
        if len(labels) != 1:
            errors.append(f"paper/rwd.tex: tagged {block[1]} must have exactly one label: {names}")
        else:
            label = labels[0].strip()
            if label in statements:
                errors.append(f"paper/rwd.tex: duplicate tagged statement label {label}")
            statements[label] = names
            deps = split_items(uses)
            dependencies[label] = deps
            if label in deps or len(set(deps)) != len(deps):
                errors.append(f"paper/rwd.tex: self-reference or repeated dependency in {label}")
            if label in headlines and (block[1] != "theorem" or headlines[label] not in names):
                errors.append(f"{label} must be a theorem tagged with {headlines[label]}")
        block_tags.extend(names)
        if MAIN_DEFINITION in names:
            definition_block += 1
            if (block[1] != "conjecture" or names != [MAIN_DEFINITION] or LEANOK.search(block[2])
                    or sha256(block[0].encode("utf-8")).hexdigest() != AUDITED_CONJECTURE_SHA256):
                errors.append("paper/rwd.tex: the audited Rwd.MainConjecture block is not a proof")
        elif not LEANOK.search(block[2]):
            errors.append(f"paper/rwd.tex: tagged {block[1]} needs \\leanok: {names}")
        if MAIN_THEOREM in names:
            theorem_block += 1
            if block[1] != "theorem" or not LEANOK.search(block[2]):
                errors.append("paper/rwd.tex: Rwd.mainConjecture needs a theorem block with \\leanok")
    raw_audit = re.findall(
        r"^\\begin\{conjecture\}.*?^\\end\{conjecture\}", tex, re.S | re.M
    )
    if definition_block != 1 or sum(
        sha256(block.encode("utf-8")).hexdigest() == AUDITED_CONJECTURE_SHA256
        for block in raw_audit
    ) != 1:
        errors.append("paper/rwd.tex: preserve the original audited conjecture block verbatim")
    if theorem_block != 1:
        errors.append("paper/rwd.tex: expected exactly one Rwd.mainConjecture theorem block")
    if Counter(tags) != Counter(block_tags):
        errors.append("paper/rwd.tex: every \\lean tag must be in a recognized statement block")

    for label in ("conj:main", "thm:main", "thm:classification"):
        if label not in statements:
            errors.append(f"paper/rwd.tex: missing tagged statement {label}")
    rest = STATEMENT.sub("", body)
    proofs = re.findall(r"\\begin\{proof\}(.*?)\\end\{proof\}", rest, re.S)
    for proof in proofs:
        if not re.match(r"\s*(?:\[[^\n]*\]\s*)?\\leanok\b", proof):
            errors.append(f"paper/rwd.tex: missing \\leanok at start of proof: {proof[:60]}")
    if (len(LEANOK.findall(rest)) != len(proofs) or re.search(r"(?<!\\)\\(?:lean|uses)\b", rest)
            or re.search(r"\\(?:begin|end)\{(?:" + ENVIRONMENTS + r")\}", rest)):
        errors.append("paper/rwd.tex: unmatched statement or misplaced blueprint tag")

    # 5. Match both the declaration inventories and the statement-specific Table 1 rows.
    table_names, table_rows = table_inventory(body, errors, origins)
    readme_names = readme_inventory(readme, errors, origins)
    counts = {}
    for desc, names in (("paper", tags), ("Table 1", table_names), ("README", readme_names)):
        counts[desc] = Counter(names)
        for name, count in counts[desc].items():
            if not name.startswith("Rwd.") or not re.fullmatch(IDENT, name):
                errors.append(f"{desc}: invalid Lean declaration name {name!r}")
            if count != 1:
                errors.append(f"{desc}: duplicate declaration {name} ({count} occurrences)")
    for desc in ("Table 1", "README"):
        missing = counts["paper"] - counts[desc]
        extra = counts[desc] - counts["paper"]
        if missing:
            errors.append(f"{desc}: missing paper declarations {dict(sorted(missing.items()))}")
        if extra:
            errors.append(f"{desc}: extra declarations {dict(sorted(extra.items()))}")
    for label in sorted(statements.keys() | table_rows.keys()):
        if Counter(statements.get(label, [])) != Counter(table_rows.get(label, [])):
            errors.append(f"Table 1: declarations for {label} do not match the tagged statement")
    labels = Counter(label.strip() for label in macro_args(body, "label"))
    for label, count in labels.items():
        if count > 1:
            errors.append(f"paper/rwd.tex: duplicate label {label}")
    for command in ("ref", "eqref", "cref", "Cref"):
        missing = set(split_items(macro_args(body, command))) - labels.keys()
        if missing:
            errors.append(f"paper/rwd.tex: unknown \\{command} labels {sorted(missing)}")
    unknown = set(split_items(macro_args(body, "uses"))) - statements.keys()
    if unknown:
        errors.append(f"paper/rwd.tex: unknown \\uses labels {sorted(unknown)}")
    try:
        TopologicalSorter(dependencies).prepare()
    except CycleError as exc:
        errors.append(f"paper/rwd.tex: dependency cycle: {exc.args[1]}")
    return tags


def check_sync() -> list[str]:
    errors: list[str] = []
    lean_files = [RWD_LEAN, *sorted(RWD_DIR.rglob("*.lean"))]
    declarations: dict[str, str] = {}
    origins: dict[str, str] = {}
    root_code = ""
    for path in [*lean_files, REFERENCE]:
        raw = path.read_text(encoding="utf-8")
        code = scrub_lean(raw)
        rel = path.relative_to(ROOT)
        for lineno, line in enumerate(raw.splitlines(), 1):
            if len(line) > 100:
                errors.append(f"{rel}:{lineno}: line length {len(line)} > 100")
        for lineno, line in enumerate(code.splitlines(), 1):
            decl = DECL.match(line)
            if re.search(r"\b(sorry|admit|native_decide)\b", line) or (
                decl and decl["kind"] in {"axiom", "constant"}
            ):
                errors.append(f"{rel}:{lineno}: forbidden keyword in `{line.strip()}`")
        if re.search(r"\bset_option\s+(?:weak\.)?linter\.", code):
            errors.append(f"{rel}: linter override")
        if re.search(r"\bset_option\s+(?:weak\.)?maxHeartbeats\b", code):
            errors.append(f"{rel}: keep the default heartbeat budget")
        if re.search(r"\bdecide\s*\+kernel|\bfin_cases\b[^\n]*\bfin_cases\b", code):
            errors.append(f"{rel}: replace exhaustive case checks with a proof")
        if path == REFERENCE:
            continue
        names = source_names(code)
        declarations.update(names)
        module = ".".join(rel.with_suffix("").parts)
        origins.update((name, module) for name in names)
        if path == RWD_LEAN:
            root_code = code
    expected = {
        ".".join(path.relative_to(ROOT).with_suffix("").parts)
        for path in lean_files[1:]
    }
    imports = Counter(re.findall(r"(?m)^\s*public\s+import\s+(Rwd\.[\w.]+)", root_code))
    for name in sorted(expected - imports.keys()):
        errors.append(f"Rwd.lean: missing `public import {name}`")
    for name in sorted(imports.keys() - expected):
        errors.append(f"Rwd.lean: unknown `public import {name}`")
    for name, count in sorted(imports.items()):
        if count > 1:
            errors.append(f"Rwd.lean: duplicate `public import {name}`")

    tex = PAPER_TEX.read_bytes().decode("utf-8")
    for lineno, line in enumerate(tex.splitlines(), 1):
        if not line.isascii():
            errors.append(f"paper/rwd.tex:{lineno}: non-ASCII character(s)")
    readme = README_MD.read_text(encoding="utf-8")
    check_opening(tex, readme, errors)
    tree = readme.partition("## Repository Structure")[2].partition("## Formalization Status")[0]
    files = re.findall(r"(?m)^[^#\n]*?\b([\w]+\.lean)\b", tree)
    if Counter(files) != Counter(f.name for f in [*lean_files, REFERENCE]):
        errors.append("README.md: repository tree must list each Lean source once")
    for link in re.findall(r"\]\(((?:Rwd/[\w/]+|Rwd)\.lean)\)", readme):
        if ROOT / link not in lean_files:
            errors.append(f"README.md: unknown Lean source link {link}")
    tags = inventory_counts(tex, readme, errors, origins)
    for name in macro_args(tex_body(tex), "leancode"):
        if name.startswith("Rwd.") and name not in declarations and name not in expected:
            errors.append(f"unknown Lean reference in paper: {name}")
    uncovered = expected - {origins[name] for name in tags if name in origins}
    if uncovered:
        errors.append(f"source modules without a paper declaration: {sorted(uncovered)}")
    missing = sorted(set(tags) - declarations.keys())
    if missing:
        errors.append(f"declarations missing in Lean source: {missing}")
    guide = (ROOT / "AGENTS.md").read_text(encoding="utf-8")
    for name in (MAIN_THEOREM, CLASSIFICATION):
        if (declarations.get(name) != "theorem" or name not in tags
                or name not in guide or name not in readme):
            errors.append(f"headline theorem not synchronized: {name}")
    for shape in SHAPES:
        if "Rwd.StepList." + shape not in tags:
            errors.append(f"missing shape test: {shape}")
    for rel in ("notes/FRONTIER.md", "notes/README.md", "audits/README.md"):
        if not (ROOT / rel).is_file():
            errors.append(f"missing live index: {rel}")
    if not errors:
        print(f"[OK] sync ({len(tags)} declarations, {len(lean_files)} Lean files, pure ASCII TeX)")
    return errors


def check_lean() -> list[str]:
    try:
        lake = find_lake()
    except FileNotFoundError as exc:
        return [str(exc)]
    proc = subprocess.run(
        [lake, "-q", "--wfail", "build"], cwd=ROOT, capture_output=True, text=True
    )
    if proc.returncode != 0:
        combined = (proc.stdout + "\n" + proc.stderr).splitlines()
        diag = [line for line in combined if re.search(r"error:|warning:", line)]
        return ["`lake -q --wfail build` failed:"] + (diag[:25] or combined[-25:])
    print("[OK] lean (`lake -q --wfail build`)")
    return []


def parse_axiom_audit(output: str, expected: list[str]) -> list[str]:
    errors: list[str] = []
    seen: Counter[str] = Counter()
    for match in AXIOM_REPORT.finditer(output):
        decl, body = match.groups()
        seen[decl] += 1
        axioms = set(split_items([body])) if body is not None else set()
        bad = axioms - ALLOWED_AXIOMS
        if bad:
            errors.append(f"{decl}: disallowed axioms {sorted(bad)}")
    names = set(expected)
    if names - seen.keys():
        errors.append(f"axiom audit missing declarations: {sorted(names - seen.keys())}")
    if seen.keys() - names:
        errors.append(f"axiom audit unexpected declarations: {sorted(seen.keys() - names)}")
    duplicates = sorted(name for name, count in seen.items() if count != 1)
    if duplicates:
        errors.append(f"axiom audit duplicate declarations: {duplicates}")
    leftover = AXIOM_REPORT.sub("", output).strip()
    if leftover:
        errors.append(f"axiom audit unrecognized output: {leftover[:300]}")
    return errors


AUDIT = r"""open Lean Elab Command

elab "audit_rwd_constants" : command => do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if !((`Rwd).isPrefixOf owner) then continue
    match info with
    | .axiomInfo _ => throwError m!"Unexpected axiom {name} (in {owner})"
    | _ => pure ()
    let deps ← collectAxioms name
    let bad := deps.filter fun ax => !allowed.contains ax
    unless bad.isEmpty do throwError m!"{name} depends on nonstandard axioms {bad.toList}"
    count := count + 1
  if count == 0 then throwError "No Rwd constants audited"
  logInfo m!"[OK] {count} Rwd constants have standard axioms only"

example : Rwd.MainConjecture := Rwd.mainConjecture
example {n : ℕ} (s : Rwd.StepList n) (hn : 3 ≤ n) :
    s.treatProb = 2 / ((n : ℝ) - 1) ↔ s.HasMaximizingGeometry :=
  s.treatProb_eq_maximum_iff_hasMaximizingGeometry hn
audit_rwd_constants
"""


def check_axioms() -> list[str]:
    """Import private bodies too, and separately recover both pre-refactor statements."""
    try:
        lake = find_lake()
    except FileNotFoundError as exc:
        return [str(exc)]
    tex = PAPER_TEX.read_bytes().decode("utf-8")
    decls = list(dict.fromkeys([*extract_lean_tags(tex), MAIN_THEOREM, CLASSIFICATION]))
    if any(not d.startswith("Rwd.") or not re.fullmatch(IDENT, d) for d in decls):
        return ["axiom audit refused invalid Lean declaration names in the paper"]
    targets = [".".join(f.relative_to(ROOT).with_suffix("").parts)
               for f in [*sorted(RWD_DIR.rglob("*.lean")), RWD_LEAN]]
    if len(targets) < 2 or any(not re.fullmatch(IDENT, m) for m in targets):
        return ["invalid module inventory"]
    header = "module\n" + "".join(f"import all {name}\n" for name in targets)
    header += "public meta import Lean\npublic import Lean\n\n"
    with tempfile.TemporaryDirectory() as temp:
        audit = pathlib.Path(temp) / "All.lean"
        script = header + AUDIT + "\n".join(f"#print axioms {d}" for d in decls) + "\n"
        audit.write_text(script, encoding="utf-8")
        for file in (REFERENCE, audit):
            proc = subprocess.run(
                [lake, "env", "lean", "-DwarningAsError=true", str(file)],
                cwd=ROOT, capture_output=True, text=True,
            )
            output = (proc.stdout + "\n" + proc.stderr).strip()
            if proc.returncode:
                return [f"{file.name} failed to elaborate:", *output.splitlines()[:25]]
            if file == REFERENCE:
                errors = parse_axiom_audit(output, REFERENCE_REPORTS)
                if errors:
                    return errors
                print("[OK] reference (same probability, shapes and both original statements)")
            else:
                report = re.compile(r"(?m)^\[OK\] [1-9]\d* Rwd constants have standard axioms only$")
                matches = report.findall(output)
                if len(matches) != 1:
                    return ["missing or unexpected whole-library audit result:", output[:300]]
                errors = parse_axiom_audit(report.sub("", output), decls)
                if errors:
                    return errors
                print(matches[0])
                print(f"[OK] axioms ({len(decls)} complete kernel reports; standard axioms only)")
    return []


# The rerunfilecheck package banner mentions "Rerun checks" on every pass.
# Require an actionable TeX instruction, not that routine version banner.
TEX_RERUN = re.compile(r"\brerun\s+(?:to\s+get|(?:pdf)?latex|for\s+valid|to\s+resolve)\b", re.I)
TEX_DIAGNOSTIC = re.compile(
    r"^\s*(?:!|(?:LaTeX(?: Font)?|Package [^:]+|Class [^:]+|pdfTeX) warning\b|"
    r"Overfull\b|Missing character:)", re.I
)

def check_paper(output: pathlib.Path | None = None) -> list[str]:
    if not shutil.which("pdflatex"):
        return ["pdflatex not found on PATH"]
    with tempfile.TemporaryDirectory() as tmpdir:
        temporary = pathlib.Path(tmpdir)
        # TeX runs in the fresh directory, so existing paper/*.aux cannot seed pass 1.
        log_path = temporary / "rwd.log"
        pdf_path = temporary / "rwd.pdf"
        for passes in range(1, 5):
            proc = subprocess.run(
                ["pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
                 "-halt-on-error", str(PAPER_TEX)],
                cwd=temporary, capture_output=True, text=True,
            )
            if not log_path.is_file():
                tail = (proc.stdout + "\n" + proc.stderr).splitlines()[-15:]
                return [f"pdflatex pass {passes} produced no log (exit {proc.returncode})", *tail]
            log = log_path.read_text(encoding="latin-1")
            lines = log.splitlines()
            if proc.returncode != 0:
                errors = [line for line in lines if line.startswith("!") or "Error:" in line]
                return [f"pdflatex pass {passes} failed:", *(errors[:20] or lines[-20:])]
            if passes >= 2 and not TEX_RERUN.search(log):
                break
        errors = [
            f"rwd.log:{i}: {line.strip()}"
            for i, line in enumerate(lines, 1)
            if TEX_DIAGNOSTIC.search(line)
        ]
        if TEX_RERUN.search(log):
            errors.append("pdflatex references did not stabilize after four passes")
        if not pdf_path.is_file() or pdf_path.stat().st_size == 0:
            errors.append("pdflatex did not produce a nonempty PDF")
        if not errors and output is not None:
            try:
                shutil.copyfile(pdf_path, output)
            except OSError as exc:
                errors.append(f"cannot save PDF to {output}: {exc}")
    if not errors:
        print(f"[OK] paper (cold pdflatex x{passes} clean, zero warnings/overfull boxes)")
    return errors


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify rwd Lean/LaTeX/README integrity.")
    parser.add_argument("--sync", action="store_true", help="Run static sync and hygiene checks")
    parser.add_argument("--lean", action="store_true", help="Run `lake -q --wfail build`")
    parser.add_argument("--axioms", action="store_true",
                        help="Audit paper declarations, both statements and all Rwd constants")
    parser.add_argument("--paper", action="store_true", help="Cold compile and check the TeX log")
    parser.add_argument("--paper-output", type=pathlib.Path, help="Save the PDF if its checks pass")
    args = parser.parse_args()
    run_all = not (args.sync or args.lean or args.axioms or args.paper)
    if args.paper_output is not None and not (run_all or args.paper):
        parser.error("--paper-output requires the paper check")
    errors = []
    for enabled, check in (
        (args.sync, check_sync), (args.lean, check_lean), (args.axioms, check_axioms),
        (args.paper, lambda: check_paper(args.paper_output)),
    ):
        if run_all or enabled:
            errors.extend(check())
    if errors:
        print("\nFAILED:", file=sys.stderr)
        for message in errors:
            print(f"  - {message}", file=sys.stderr)
    return bool(errors)


if __name__ == "__main__":
    raise SystemExit(main())
