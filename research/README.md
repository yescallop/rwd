# Research milestone

For a list of $n$ labeled nonzero planar vectors of sum zero, let $p(s)$ be the fraction of permutations whose continuous closed polygon is simple, and $p^*(n)$ the maximum over lists. The exact maximum is known through eight steps. At arbitrary length the audited bound proves $p^*(n)\to0$. The conjectured upper bound $2/(n-1)$ remains open.

## Results and proof status

| Result | Evidence |
|---|---|
| A construction attaining $2/(n-1)$ for every $n\ge3$, the exact maxima for $3\le n\le6$, the sharp ceiling at depth at most two and at depth $d\ge30\sqrt{n\log n}$ for $n\ge6$, and the earlier low-depth bound | Lean 4 and Mathlib. The [declaration index](../README.md#formalization-status) maps the [base paper](../paper/rwd.tex) to the existing modules. |
| $p^*(7)=1/3$ and $p^*(8)=2/7$ | [Written reduction and exact Python certificate](proofs/finite-cases.md). Outside depth two, the generic angular systems have at most 106 survivors out of 360 orders at seven steps, and 700 out of 2,520 at eight steps. Openness extends the sharp universal ceilings to degenerate inputs. |
| The two-arc supporting-chord estimate, the permutation-cycle barrier $C/(1+r)$, and $p^*(n)=O((1+\log n)^{5/2}/\sqrt n)$ | [Written proof with explicit constants](proofs/uniform-bound.md). Exact finite checks exercise the distribution identity, cycle exposure and endpoint-pair conditioning. The all-length estimates follow analytically. |
| Cyclic-maximum spacing, two earlier depth bounds, and the limitation of the single marked-seam count | [Written proofs and finite diagnostics](proofs/auxiliary.md). The contraction counts in this note describe one integer fixture. |
| Both nine-step assignments with 5,130 survivors are infeasible. Their determinant implications, including the angular-sign computations, are verified in [Rwd.Certificates](../Rwd/Certificates.lean). The module also proves deterministic cycle-sum confinement. Turning and all fixed-length-window simplicity tests together admit a positive limiting lower bound on their pass fraction. | [Written determinant and counting proofs](proofs/obstructions.md), with exact checks of the witnesses and a bounded-window example. The fixed-slope SciPy feasibility check is a numerical diagnostic. |

The [paper](../paper/rwd.tex) includes the full audited proofs in Section 7 and the compiled [PDF](../paper/rwd.pdf) records their proof statuses. The [chronological log](PROGRESS.md) records the investigations and the final corrections. All new results above the scope of the base paper are documented here as written or computer-assisted proofs.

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

## Open targets

1. **Nine steps.** Certify at most 5,040 successful unoriented orders out of 20,160 across all remaining angular systems and assignments. The two refutations suggest testing whether a subset and its complement acquire incompatible determinant signs.
2. **General intermediate depth.** For $n\ge9$ and $3\le d<30\sqrt{n\log n}$ the sharp ceiling remains to be proved. The single-seam example retains a factor proportional to the number of marks. A joint count of several supporting chords, or of a chord together with constraints on its complementary arc, would need to control that factor.
