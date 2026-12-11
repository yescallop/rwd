# The Randomly Walked Dog conjecture, verified in Lean

**Theorem.** For every integer n ≥ 3, among all lists of n nonzero planar step
vectors with total zero, the maximum probability that a uniform permutation
is a simple closed walk is 2/(n−1). Repeated vectors are allowed: list entries
are distinct labels. See `Rwd.mainConjecture : Rwd.MainConjecture`, exported
by `import Rwd`. The original definition of the conjecture is unchanged.

## Proof in four steps

1. **Triangulate a simple walk.** Fix a closing edge label. For a
   counterclockwise polygon, root a triangulation at that edge. Reading the
   remaining labels in order gives a binary tree: a triangle with successive
   arc endpoints a, b, c joins two blocks of total vectors b−a and c−b. Each
   triangle has strictly positive determinant. The Lean proof uses the
   previously verified interior-diagonal and ear constructions, maintaining
   a positive certificate at every choice of root. It works directly for
   simple polygons with straight boundary subdivisions, without a limiting
   or general-position argument.

2. **Order all child-flip outputs by score.** For any word w on m labels
   define A(w)=Σ_{i<j} det(v_{wᵢ},v_{wⱼ}). At a binary join, A is the sum of
   the two child scores and the determinant of their total vectors. A child
   flip negates just that node's determinant and does not change the block
   sums seen elsewhere. Thus the original word is the unique highest-score
   word among the child flips of a positive tree. Over the two-element
   field, choose one tree per positive word and take the 0/1 row of its flip
   support. These rows are independent: the coefficient at a largest-score
   head among nonzero rows in any relation cannot cancel. Equal scores for
   different heads are harmless.

3. **There are at most (m−1)! independent rows.** Color the labels red and
   blue. On the shuffles of any prescribed nonempty red and blue words, each
   row sums to zero in characteristic two: flip an innermost mixed node, whose
   children have opposite pure colors, pairing all terms without changing
   either color subsequence. The formal proof computes the same cancellation
   recursively. For a fixed label p, restriction to words beginning with p
   is injective on the row span. Otherwise choose a nonzero coordinate
   u p v with the shortest prefix u before p. In the shuffles of u and p v
   the only word placing p as late as in u p v is u p v itself; all other
   coefficients vanish, contradicting the shuffle identity. There are
   (m−1)! coordinates beginning with p. This algebraic counting theorem
   applies even to words not describing simple polygons.

4. **Normalize the labeled permutations.** There are (n−1)! cyclic orders
   rooted at the chosen label, with n linear rotations apiece. Take m=n−1.
   One orientation contributes at most (n−2)!; reversal preserves simplicity
   and accounts for the other. The upper bound is therefore
   2(n−2)!/(n−1)!=2/(n−1). The previously verified extremal list
   `Rwd.conjecturedList` attains it.

## Where it is verified

| Module | Main role |
|---|---|
| `Rwd.MainLie.Tree` | Positive trees, flip support and label transport. |
| `Rwd.MainLie.Cycle` | Triangular base, arbitrary-root gluing and cyclic rotation. |
| `Rwd.MainLie.Geometry` | `Rwd.SimplePoly.cyclicGood_edges_of_turningSum`: positive cyclic dissection. |
| `Rwd.MainLie.Score` | Unique strict highest score and independent support rows. |
| `Rwd.MainLie.Shuffle` | Complementary shuffle cancellation and fixed-first coordinate rank. |
| `Rwd.MainLie.Rooted` | Both orientations, rooted factorial normalization and probability transfer. |
| `Rwd.MainLie.Main` | `Rwd.MainLie.card_goodPerms_le_factorial` and `Rwd.mainConjecture`. |

The separate historical proof via multilinear free-Lie commutators motivated
the row bound; the integrated proof uses characteristic-two cancellation
instead. No existing manuscript theorem was altered to obtain the result.
