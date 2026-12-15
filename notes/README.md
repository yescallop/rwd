# Research Notes & Exploration Zone (`notes/`)

Non-canonical workspace for informal proofs, proof sketches, independent reviews, dead-end post-mortems, and small exploratory scripts (`notes/scripts/`). Keeping exploration here preserves the single sorry-free Lean 4 verification standard on the trunk (`Rwd/` and `paper/`).

## Conventions

- **Live frontier**. Start with [FRONTIER.md](FRONTIER.md) before launching a proof attempt or finite-case search. Revise the relevant entry in place when a result changes the proved bounds, the priorities, or a barrier to an active approach.
- **Research log**. Record each substantive handoff as a one-line entry with its status and a link to the note or Lean declaration in `notes/YYYY-MM-DD/LOG.md`, newest first. Add a link to the index below when creating a day's log.
- **Naming**: Add standalone notes as `notes/YYYY-MM-DD/NNN-<slug>.md`. Start at `001` for each date, use the next unused number for a new note, and keep existing numbers stable. Put exploratory scripts in `notes/scripts/`.
- **Status header**. Start each standalone note with its status and author or model. Use `IDEA`, `UNVERIFIED-DRAFT`, `PARTIAL`, `PROVED-INFORMAL`, `FORMALIZED`, `DEAD-END`, or `REVIEW`.
- **Keep it lean**:
  - Do **not** duplicate `paper/rwd.tex` or copy full build logs here.
  - Do **not** commit large generated data dumps, JSON fixtures, or binary artifacts.
  - Experimental Lean scratch files belong in a separate branch or `notes/` (never imported by `Rwd.lean`).
- **Formalized results**. Record the verified scope in the dated log and update the relevant frontier entry. Mark the linked note `FORMALIZED` when its claims are covered.

## Research Logs

- [2026-12-15](2026-12-15/LOG.md)
- [2026-12-11](2026-12-11/LOG.md)
- [2026-12-10](2026-12-10/LOG.md)
- [2026-12-08](2026-12-08/LOG.md)
- [2026-12-07](2026-12-07/LOG.md)
- [2026-12-06](2026-12-06/LOG.md)
- [2026-12-05](2026-12-05/LOG.md)
- [2026-12-04](2026-12-04/LOG.md)
- [2026-12-03](2026-12-03/LOG.md)
- [2026-12-02](2026-12-02/LOG.md)
- [2026-12-01](2026-12-01/LOG.md)
