## Contribution Track

- [ ] **Verified Trunk** (`Rwd/`, `paper/`): sorry-free Lean 4 proofs synchronized 1-to-1 with `paper/rwd.tex`
- [ ] **Exploration / Review Only** (`notes/`): informal proofs, independent reviews, dead-end post-mortems, or small exploratory scripts

## Summary

<!-- Briefly describe what this PR proves, investigates, or fixes, and how it advances Rwd.MainConjecture. -->

## Verification Checklist

- [ ] **Trunk PRs**: `python3 scripts/check.py` passes (zero `sorry`, zero custom axioms, zero Lean/LaTeX warnings, 1-to-1 Lean/LaTeX/README sync)
- [ ] **Trunk PRs**: Every formal claim added to `paper/rwd.tex` is verified in Lean (no Python-only proofs or unproved obligations in the manuscript), and superseded bounds/detours are trimmed
- [ ] **Notes PRs**: Notes live strictly under `notes/` with a `Status:` header, no large data/JSON dumps, and no edits to `Rwd.lean` or `paper/rwd.tex`
- [ ] Updated `notes/FRONTIER.md` if the frontier, dead ends, or active research notes changed
- [ ] AI assistance credited via `Assisted-by: <Model Name>` commit trailer(s) (and `README.md` Credits if a new model contributed to the trunk)
