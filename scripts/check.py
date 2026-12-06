#!/usr/bin/env python3
"""Automated verification gate for the Randomly Walked Dog (rwd) repository.

Usage:
    python3 scripts/check.py              # Run all checks (sync, lean, axioms, paper)
    python3 scripts/check.py --sync       # Static Lean/LaTeX/README sync & hygiene checks
    python3 scripts/check.py --lean       # Run `lake -q --wfail build`
    python3 scripts/check.py --axioms     # Kernel `#print axioms` audit on all paper declarations
    python3 scripts/check.py --paper      # Compile paper/rwd.tex (2x) and verify clean log
"""

from __future__ import annotations

import argparse
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
RWD_LEAN = ROOT / "Rwd.lean"
RWD_DIR = ROOT / "Rwd"
PAPER_DIR = ROOT / "paper"
PAPER_TEX = PAPER_DIR / "rwd.tex"
README_MD = ROOT / "README.md"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def find_lake() -> str:
    found = shutil.which("lake")
    if found:
        return found
    elan_lake = pathlib.Path.home() / ".elan" / "bin" / "lake"
    if elan_lake.exists():
        return str(elan_lake)
    raise FileNotFoundError("lake not found on PATH or at ~/.elan/bin/lake")


def extract_lean_tags(tex: str) -> list[str]:
    decls: list[str] = []
    for m in re.finditer(r"\\lean\{([^}]+)\}", tex):
        for item in m.group(1).split(","):
            name = item.strip()
            if name:
                decls.append(name)
    return decls


def check_sync() -> list[str]:
    errors: list[str] = []
    lean_files = [RWD_LEAN] + sorted(RWD_DIR.rglob("*.lean"))

    # 1. Line length <= 100 and no `sorry` / `axiom` keywords in Lean files
    for path in lean_files:
        rel = path.relative_to(ROOT)
        for lineno, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            if len(line) > 100:
                errors.append(f"{rel}:{lineno}: line length {len(line)} > 100")
            code = line.split("--", 1)[0]
            if re.search(r"\b(sorry|axiom)\b", code):
                errors.append(f"{rel}:{lineno}: forbidden keyword in `{code.strip()}`")

    # 2. Every Rwd/**/*.lean module is publicly imported in Rwd.lean
    root_src = RWD_LEAN.read_text(encoding="utf-8")
    for mod_path in sorted(RWD_DIR.rglob("*.lean")):
        rel_parts = mod_path.relative_to(RWD_DIR).with_suffix("").parts
        mod_name = "Rwd." + ".".join(rel_parts)
        if not re.search(rf"^\s*public\s+import\s+{re.escape(mod_name)}\b", root_src, re.M):
            errors.append(f"Rwd.lean: missing `public import {mod_name}`")

    # 3. paper/rwd.tex must be pure ASCII
    tex = PAPER_TEX.read_text(encoding="utf-8")
    for lineno, line in enumerate(tex.splitlines(), 1):
        bad = [ch for ch in line if ord(ch) > 127]
        if bad:
            errors.append(f"paper/rwd.tex:{lineno}: non-ASCII character(s): {bad[:5]!r}")
            if len(errors) > 25:
                break

    # 4. MainConjecture must NOT carry \leanok
    conj_m = re.search(r"\\begin\{conjecture\}(.*?)\\end\{conjecture\}", tex, re.S)
    if conj_m and r"\leanok" in conj_m.group(1):
        errors.append("paper/rwd.tex: open Conjecture 4.1 must not carry \\leanok")

    # 5. 1-to-1 sync across \lean{...}, Table 1, README.md, and Rwd/*.lean
    lean_tags = extract_lean_tags(tex)
    tab_match = re.search(r"\\label\{tab:leanmap\}(.*?)\\end\{xltabular\}", tex, re.S)
    tab_decls: list[str] = []
    if not tab_match:
        errors.append("paper/rwd.tex: missing Table 1 (\\label{tab:leanmap})")
    else:
        for line in tab_match.group(1).splitlines():
            if "&" not in line or line.strip().startswith(r"\multicolumn") or "Paper Item" in line:
                continue
            cols = line.split("&")
            if len(cols) >= 3:
                for m in re.finditer(r"\\leancode\{([^}]+)\}", cols[2]):
                    tab_decls.append("Rwd." + m.group(1).strip())

    readme = README_MD.read_text(encoding="utf-8")
    readme_decls: list[str] = []
    for line in readme.splitlines():
        if line.startswith("| `Rwd."):
            cols = [c.strip() for c in line.split("|")[1:-1]]
            if len(cols) >= 2:
                for m in re.finditer(r"`([^`]+)`", cols[1]):
                    readme_decls.append("Rwd." + m.group(1).strip())

    s_tags, s_tab, s_readme = set(lean_tags), set(tab_decls), set(readme_decls)
    for label, diff in [
        ("\\lean - Table 1", s_tags - s_tab),
        ("Table 1 - \\lean", s_tab - s_tags),
        ("\\lean - README", s_tags - s_readme),
        ("README - \\lean", s_readme - s_tags),
    ]:
        if diff:
            errors.append(f"sync mismatch ({label}): {sorted(diff)}")

    lean_src = "\n".join(p.read_text(encoding="utf-8") for p in sorted(RWD_DIR.rglob("*.lean")))
    missing_src = [
        d for d in sorted(s_tags)
        if not re.search(
            rf"\b(?:def|theorem|lemma|structure|abbrev)\s+(?:[A-Za-z0-9_]+\.)*{re.escape(d.split('.')[-1])}\b",
            lean_src,
        )
    ]
    if missing_src:
        errors.append(f"declarations missing in Rwd/*.lean: {missing_src}")

    if not errors:
        print(f"[OK] sync ({len(s_tags)} declarations, {len(lean_files)} Lean files, pure ASCII TeX)")
    return errors


def check_lean() -> list[str]:
    try:
        lake = find_lake()
    except FileNotFoundError as exc:
        return [str(exc)]
    proc = subprocess.run(
        [lake, "-q", "--wfail", "build"],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        combined = (proc.stdout + "\n" + proc.stderr).splitlines()
        diag = [l for l in combined if re.search(r"error:|warning:", l)]
        sample = diag[:25] if diag else combined[-25:]
        return ["`lake -q --wfail build` failed:"] + sample
    print("[OK] lean (`lake -q --wfail build`)")
    return []


def check_axioms() -> list[str]:
    try:
        lake = find_lake()
    except FileNotFoundError as exc:
        return [str(exc)]
    tex = PAPER_TEX.read_text(encoding="utf-8")
    decls = list(dict.fromkeys(extract_lean_tags(tex)))
    script = "import Rwd\n" + "\n".join(f"#print axioms {d}" for d in decls) + "\n"
    with tempfile.TemporaryDirectory() as tmpdir:
        tmp_file = pathlib.Path(tmpdir) / "audit_axioms.lean"
        tmp_file.write_text(script, encoding="utf-8")
        proc = subprocess.run(
            [lake, "env", "lean", str(tmp_file)],
            cwd=ROOT,
            capture_output=True,
            text=True,
        )
    errors: list[str] = []
    if proc.returncode != 0:
        combined = (proc.stdout + "\n" + proc.stderr).splitlines()
        return ["axiom audit failed to elaborate:"] + combined[:25]
    for line in proc.stdout.splitlines():
        m = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line.strip())
        if m:
            decl = m.group(1)
            axioms = {a.strip() for a in m.group(2).split(",") if a.strip()}
            bad = axioms - ALLOWED_AXIOMS
            if bad:
                errors.append(f"{decl}: disallowed axioms {sorted(bad)}")
    if not errors:
        print(f"[OK] axioms ({len(decls)} declarations verified against standard axioms)")
    return errors


def check_paper(output: pathlib.Path | None = None) -> list[str]:
    if not shutil.which("pdflatex"):
        return ["pdflatex not found on PATH"]
    errors: list[str] = []
    with tempfile.TemporaryDirectory() as tmpdir:
        log_path = pathlib.Path(tmpdir) / "rwd.log"
        passes = 0
        for run in range(1, 5):
            passes = run
            proc = subprocess.run(
                [
                    "pdflatex",
                    "-interaction=nonstopmode",
                    "-halt-on-error",
                    f"-output-directory={tmpdir}",
                    "rwd.tex",
                ],
                cwd=PAPER_DIR,
                capture_output=True,
                text=True,
            )
            if proc.returncode != 0:
                if log_path.exists():
                    lines = log_path.read_text(encoding="latin-1", errors="replace").splitlines()
                    errs = [l for l in lines if l.startswith("!") or "Error:" in l]
                    return [f"pdflatex pass {run} failed:"] + (errs[:20] or lines[-20:])
                return [f"pdflatex pass {run} failed (exit {proc.returncode})"]
            log_text = log_path.read_text(encoding="latin-1", errors="replace")
            if "Rerun" not in log_text and run >= 2:
                break
        if log_path.exists():
            for lineno, line in enumerate(
                log_path.read_text(encoding="latin-1", errors="replace").splitlines(), 1
            ):
                if re.search(r"Warning|Overfull|Missing character|^!", line):
                    errors.append(f"rwd.log:{lineno}: {line.strip()}")
        if not errors and output is not None:
            shutil.copyfile(pathlib.Path(tmpdir) / "rwd.pdf", output)
    if not errors:
        print(f"[OK] paper (cold pdflatex x{passes} clean, zero warnings/overfull boxes)")
    return errors


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify rwd Lean/LaTeX/README integrity.")
    parser.add_argument("--sync", action="store_true", help="Run static sync and hygiene checks")
    parser.add_argument("--lean", action="store_true", help="Run `lake -q --wfail build`")
    parser.add_argument("--axioms", action="store_true", help="Audit axioms of all paper decls")
    parser.add_argument("--paper", action="store_true", help="Compile paper/rwd.tex and check log")
    parser.add_argument("--paper-output", type=pathlib.Path, help="Save the PDF if its checks pass")
    args = parser.parse_args()

    run_all = not (args.sync or args.lean or args.axioms or args.paper)
    if args.paper_output is not None and not (run_all or args.paper):
        parser.error("--paper-output requires the paper check")
    all_errors: list[str] = []

    if run_all or args.sync:
        all_errors.extend(check_sync())
    if run_all or args.lean:
        all_errors.extend(check_lean())
    if run_all or args.axioms:
        all_errors.extend(check_axioms())
    if run_all or args.paper:
        all_errors.extend(check_paper(args.paper_output))

    if all_errors:
        print("\nFAILED:", file=sys.stderr)
        for err in all_errors:
            print(f"  - {err}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
