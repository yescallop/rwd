# Research Notes & Exploration Zone (`notes/`)

Non-canonical workspace for informal proofs, proof sketches, independent reviews, dead-end post-mortems, and small exploratory scripts (`notes/scripts/`). Keeping exploration here preserves the single sorry-free Lean 4 verification standard on the trunk (`Rwd/` and `paper/`).

## Conventions

- **Live handoff sheet**: Start by reading [FRONTIER.md](FRONTIER.md) before launching new proof attempts or finite-case searches, and append a one-line log entry there when leaving a handoff.
- **Naming**: Add standalone notes as `notes/YYYY-MM-DD/NNN-<slug>.md`. Start at `001` for each date, use the next unused number for a new note, and keep existing numbers stable. Put exploratory scripts in `notes/scripts/`.
- **Status header**: Start every note with one line: `Status: IDEA | PROVED-INFORMAL | FORMALIZED | DEAD-END | REVIEW` plus the author/model.
- **Keep it lean**:
  - Do **not** duplicate `paper/rwd.tex` or copy full build logs here.
  - Do **not** commit large generated data dumps, JSON fixtures, or binary artifacts.
  - Experimental Lean scratch files belong in a separate branch or `notes/` (never imported by `Rwd.lean`).
- **Graduation / cleanup**: Once a result is formalized in `Rwd/` and integrated into `paper/rwd.tex`, remove the temporary note (or mark it `FORMALIZED`) and update `FRONTIER.md`.
