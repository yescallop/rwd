# Archived formalization of the full (3,3,b) three-ray family

**Status:** PARTIAL local verification. Archived outside the verified trunk.
**Attribution:** Gemini 4 Neon. The local audit corrected the exporter and manuscript.
**Upstream handoff base:** `9667756f509378d6c5c994a8f4e32ec4319b70c7`.
**Archived patch base:** `b8f35cf6c161b258b98d1c9a6191d0d78abb0990`.

[Download the archived patch and handoff](archives/three-three-ray-formalization.zip).
The patch contains all 45 Lean modules, public imports, README and manuscript
updates, and the corrected certificate exporter. The archive was replayed against
its base in a temporary Git index and matched all 49 archived paths.

The handoff reports a proof of $p(s)\le2/(n-1)$ for zero-sum three-ray
lists with populations $(3,3,b)$ and $b\ge3$, including ties. On
normalized lists it also reports $q_3(s)\le2(m-3)/(m(m-1))$, where
$m=b+3$ and $n=b+6$. The patch contains `Rwd.pooledCount335`, which uses
the 542-leaf certificate, the geometry bridge, and traversal reversal
to discharge the finite premise of the five-word collapse. The
[all-length result remains an audited informal theorem in the project record](../2026-12-04/012-eleven-step-pooled-count.md).

## Local checks and build time

- The draft passed sync for 321 declarations and the local PDF gate
  with zero warnings or overfull boxes. The new theorem pages and
  Table 1 were inspected.
- The corrected exporter regenerated all 20 generated Lean files byte
  for byte. The eight BSP/Farkas shards, all three leaf-mask modules,
  and the evaluator base compiled. There were 25 cached module outputs
  when the build was stopped.
- The initial parallel build caused memory contention and the VM became
  unresponsive. The serialized build spent about 28 minutes on the
  three leaf-mask modules. One attempt at `ThreeThreeCertEval0` ran for
  about 34 minutes without finishing the module. The final attempt was
  stopped at the user's request.
- The local full Lean build and axiom audit are incomplete. The
  upstream handoff reports successful Lean and axiom checks in its
  environment. That report is included in the archive.

The draft adds about 102,000 Lean lines, roughly 87,000 of them
generated certificate data and BSP checks. The costly part of local
verification was kernel computation, including mask evaluation and the
remaining score checks. For a future replay, first benchmark one
evaluation shard and one score shard and record cold-build time and peak
memory before attempting all shards or porting the four-run certificate.
