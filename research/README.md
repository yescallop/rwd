# Research archive and formalization queue

The manuscript uses Lean kernel verification for every proved formal statement. The archived arguments and Python checks here support ongoing work. See [the exact remaining proof obligations](FORMALIZATION.md) for the improved low-depth bound, uniform vanishing, seven- and eight-step maxima, and bounded-window limitation.

The verified foundations now include marked-end supporting chords in `Rwd.LowDepth`, strict cyclic-maximum spacing in `Rwd.CyclicMaxima` and `Rwd.PermutationMaxima`, inverse-multiplicity pruning in `Rwd.CountingCertificates`, and the nine-step determinant implications in `Rwd.Certificates`.

The [chronological log](PROGRESS.md) preserves the research history. The archived [finite-case argument](proofs/finite-cases.md), [uniform-bound argument](proofs/uniform-bound.md), [obstructions](proofs/obstructions.md), and [auxiliary arguments](proofs/auxiliary.md) contain proposed proofs whose complete formalization is tracked in the queue. Their former proof-status descriptions are historical.

## Reproduce the verification

From the repository root, with Bash, ripgrep, [elan](../README.md#lean-4-formalization) and uv on PATH, run

```sh
uv run --isolated --no-project --python 3.12 --with-requirements research/requirements-verification.txt -- bash research/verify.sh
```

The first run needs access to the pinned Lean toolchain, Lake dependencies, Mathlib binary cache and Python wheels. The [runner](verify.sh) cleans the project’s own Lean build products, runs `lake build`, checks the build log for warnings, and scans the project’s Lean sources for `sorry` and custom axioms. It then runs every Python check, including the full seven-step enumeration and the second eight-step pruning proof. Its final success line is `All milestone checks passed.`

With the [Python requirements](requirements-verification.txt) already installed, `bash research/verify.sh` runs the same suite. To reproduce just the project’s Lean build, use

```sh
lake exe cache get
lake clean rwd
lake build
```

| Python check | What to look for |
|---|---|
| [angular_count.py](angular_count.py) with `--full-seven --disjoint-eight` | Complete coverage of retained ray systems, independent winding and incidence counts, the 106 and 700 ceilings, and both 5,130 counts. |
| [explore.py](explore.py) and [check_chords.py](check_chords.py) | 63,972 spacing cases and a count of all 720 oriented cycles on the [seven-vector fixture](fixtures/fiber_results.json). Computed results are compared with committed data, including the [spacing maxima](fixtures/argmax_results.json). |
| [check_uniform.py](check_uniform.py) | Exact maximum distributions on 461 multisets, pivot-cycle and seam checks, determinant signs and a bounded-window subevent of frequency $4/91$. |
| [probe_nine_closure.py](probe_nine_closure.py) | Solver diagnostics at 21 deterministic slope lists. The arbitrary-slope witness refutation is proved in the note. |
