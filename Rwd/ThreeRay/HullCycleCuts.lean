/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Randomly Walked Dog contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Rwd.ThreeRay.HullSpitzer

/-!
# Cutting a normalized labeled word into oriented cycles

A composition gives the designated cuts of a word: slot zero is the first outgoing label of
the designated first block. Block order and the cut within each block are data, not inferred
from a bare permutation. Closing each block produces a permutation of the labels. Its orbits
include the singleton blocks. Conversely, the successor and the ordered list of initial labels
suffice to recover the entire word by iteration. Under the scalar Raney hypotheses, each
ordered family of block cycles has a unique positive display and exactly `n` global rootings.

No angular ordering, hull identification, strict containment or simplicity assertion is made.
-/

@[expose] public section

namespace Rwd.HullCycleCuts

open Fin.NatCast

variable {n : ℕ}

/-- A local offset in one of the ordered, nonempty blocks. -/
abbrev Slot (c : Composition n) := (i : Fin c.length) × Fin (c.blocksFun i)

local instance blockNeZero (c : Composition n) (i : Fin c.length) : NeZero (c.blocksFun i) :=
  ⟨Nat.ne_zero_of_lt (c.one_le_blocksFun i)⟩

/-- Read a block slot in the word rooted at the designated first cut. -/
def label (c : Composition n) (w : Equiv.Perm (Fin n)) : Slot c ≃ Fin n :=
  c.blocksFinEquiv.trans w

/-- The label permutation following each block cyclically, not crossing its final cut. -/
def successor (c : Composition n) (w : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  ((label c w).symm.trans (Equiv.sigmaCongrRight fun i => finRotate (c.blocksFun i))).trans
    (label c w)

/-- The following offset is taken modulo the size of this block. -/
theorem successor_label (c : Composition n) (w : Equiv.Perm (Fin n))
    (i : Fin c.length) (j : Fin (c.blocksFun i)) :
    successor c w (label c w ⟨i, j⟩) = label c w ⟨i, j + 1⟩ := by
  simp [successor, Equiv.sigmaCongrRight_apply, finRotate_apply]

/-- Iteration stays inside the designated block and enumerates it in word order. -/
theorem successor_pow_label (c : Composition n) (w : Equiv.Perm (Fin n))
    (i : Fin c.length) (j : Fin (c.blocksFun i)) (k : ℕ) :
    (successor c w ^ k) (label c w ⟨i, j⟩) = label c w ⟨i, j + k⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, successor_label, Nat.cast_succ, add_assoc]

/-- The orbit partition, including the fixed points, is exactly the designated partition. -/
theorem sameCycle_label_iff (c : Composition n) (w : Equiv.Perm (Fin n))
    (x y : Slot c) : (successor c w).SameCycle (label c w x) (label c w y) ↔ x.1 = y.1 := by
  obtain ⟨i, a⟩ := x
  obtain ⟨j, b⟩ := y
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    rw [successor_pow_label] at hk
    have hxy := (label c w).injective hk
    have hij := congrArg (fun x : Slot c => x.1) hxy
    exact hij
  · rintro rfl
    let d := b - a
    refine ⟨(d.val : ℤ), ?_⟩
    rw [zpow_natCast, successor_pow_label, Fin.cast_val_eq_self]
    simp [d]

/-- A one-letter block closes into a fixed point, rather than disappearing. -/
theorem successor_singleton (c : Composition n) (w : Equiv.Perm (Fin n))
    (i : Fin c.length) (h : c.blocksFun i = 1) (j : Fin (c.blocksFun i)) :
    successor c w (label c w ⟨i, j⟩) = label c w ⟨i, j⟩ := by
  rw [successor_label]
  have : Subsingleton (Fin (c.blocksFun i)) := by rw [h]; infer_instance
  rw [Subsingleton.elim (j + 1) j]

/-- Read the successive powers from the designated initial label of each block. -/
def orbitLabel (c : Composition n) (s : Equiv.Perm (Fin n)) (r : Fin c.length → Fin n)
    (x : Slot c) : Fin n := (s ^ x.2.val) (r x.1)

/-- Ordered, rooted cycles of prescribed lengths. The only data are a successor map and
one initial label per block. Closure and bijectivity assert precisely return and coverage. -/
@[ext]
structure RootedCycles (c : Composition n) where
  /-- Successor on the common set of labels. -/
  next : Equiv.Perm (Fin n)
  /-- Initial label of each block in the prescribed block order. -/
  root : Fin c.length → Fin n
  /-- The prescribed number of steps returns to the initial label. -/
  closed : ∀ i, (next ^ c.blocksFun i) (root i) = root i
  /-- Every label occurs at exactly one prescribed offset of one block. -/
  covers : Function.Bijective (orbitLabel c next root)

private theorem orbitLabel_cut (c : Composition n) (w : Equiv.Perm (Fin n))
    (x : Slot c) :
    orbitLabel c (successor c w) (fun i => label c w ⟨i, 0⟩) x = label c w x := by
  obtain ⟨i, j⟩ := x
  simp [orbitLabel, successor_pow_label]

/-- Cut a normalized word and retain only its closed successor and designated roots. -/
def cut (c : Composition n) (w : Equiv.Perm (Fin n)) : RootedCycles c where
  next := successor c w
  root i := label c w ⟨i, 0⟩
  closed i := by simp [successor_pow_label]
  covers := by
    simpa only [funext (orbitLabel_cut c w)] using (label c w).bijective

/-- Concatenate the orbits from their roots in block order. -/
noncomputable def concat (c : Composition n) (D : RootedCycles c) : Equiv.Perm (Fin n) :=
  c.blocksFinEquiv.symm.trans (Equiv.ofBijective _ D.covers)

/-- A position in the concatenation is the corresponding power of the successor at the root. -/
theorem label_concat (c : Composition n) (D : RootedCycles c) (x : Slot c) :
    label c (concat c D) x = orbitLabel c D.next D.root x := by
  simp [label, concat]

/-- Reconstructing the cut word recovers its chosen global representative exactly. -/
theorem concat_cut (c : Composition n) (w : Equiv.Perm (Fin n)) : concat c (cut c w) = w := by
  apply Equiv.ext
  intro x
  obtain ⟨y, rfl⟩ := c.blocksFinEquiv.surjective x
  change label c (concat c (cut c w)) y = label c w y
  rw [label_concat]
  exact orbitLabel_cut c w y

private theorem next_orbitLabel (c : Composition n) (D : RootedCycles c)
    (i : Fin c.length) (j : Fin (c.blocksFun i)) :
    D.next (orbitLabel c D.next D.root ⟨i, j⟩) =
      orbitLabel c D.next D.root ⟨i, j + 1⟩ := by
  change D.next ((D.next ^ j.val) (D.root i)) =
    (D.next ^ (j + 1).val) (D.root i)
  rw [← Equiv.Perm.mul_apply, ← pow_succ']
  by_cases h : j.val + 1 < c.blocksFun i
  · rw [Fin.val_add_one_of_lt' h]
  · have he : j.val + 1 = c.blocksFun i := by have := j.isLt; omega
    have hzero : j + 1 = 0 := by
      calc
        j + 1 = ((j.val + 1 : ℕ) : Fin (c.blocksFun i)) := by simp
        _ = 0 := by rw [he, Fin.natCast_self]
    rw [he, D.closed, hzero]
    simp

/-- Cutting a concatenation reconstructs the whole map, including singleton cycles,
and each designated root. -/
theorem cut_concat (c : Composition n) (D : RootedCycles c) : cut c (concat c D) = D := by
  apply RootedCycles.ext
  · apply Equiv.ext
    intro x
    obtain ⟨⟨i, j⟩, rfl⟩ := (label c (concat c D)).surjective x
    change successor c (concat c D) _ = _
    rw [successor_label, label_concat, label_concat, next_orbitLabel]
  · funext i
    change label c (concat c D) ⟨i, 0⟩ = D.root i
    simp [label_concat, orbitLabel]

/-- Exact inverse for the combinatorial cut/concatenate operations at designated cuts. -/
noncomputable def cutEquiv (c : Composition n) : Equiv.Perm (Fin n) ≃ RootedCycles c where
  toFun := cut c
  invFun := concat c
  left_inv := concat_cut c
  right_inv := cut_concat c

/-- Independently change the designated root in each block, retaining the order of blocks. -/
def shiftBlocks (c : Composition n) (w : Equiv.Perm (Fin n))
    (r : ∀ i, Fin (c.blocksFun i)) : Equiv.Perm (Fin n) :=
  c.blocksFinEquiv.symm.trans ((Equiv.sigmaCongrRight fun i => finCycle (r i)).trans (label c w))

theorem label_shiftBlocks (c : Composition n) (w : Equiv.Perm (Fin n))
    (r : ∀ i, Fin (c.blocksFun i)) (i : Fin c.length) (j : Fin (c.blocksFun i)) :
    label c (shiftBlocks c w r) ⟨i, j⟩ = label c w ⟨i, j + r i⟩ := by
  simp [label, shiftBlocks, Equiv.sigmaCongrRight_apply]

/-- Changing local roots is invisible to the successor permutation. -/
theorem successor_shiftBlocks (c : Composition n) (w : Equiv.Perm (Fin n))
    (r : ∀ i, Fin (c.blocksFun i)) : successor c (shiftBlocks c w r) = successor c w := by
  apply Equiv.ext
  intro x
  obtain ⟨⟨i, j⟩, rfl⟩ := (label c (shiftBlocks c w r)).surjective x
  rw [successor_label, label_shiftBlocks, label_shiftBlocks, successor_label, add_right_comm]

/-- Record both the successor and *which* cycle occupies each ordered block, but not its root.
The designated first face fixes the cyclic ambiguity in the order of the faces. -/
def SameOrderedCycles (c : Composition n) (v w : Equiv.Perm (Fin n)) : Prop :=
  successor c v = successor c w ∧
    ∀ i, ∃ j, label c v ⟨i, 0⟩ = label c w ⟨i, j⟩

/-- Once the order of the cycle supports is fixed, independent rotations are exactly all
remaining choices of a normalized word. -/
theorem sameOrderedCycles_iff (c : Composition n) (v w : Equiv.Perm (Fin n)) :
    SameOrderedCycles c v w ↔ ∃ r, v = shiftBlocks c w r := by
  constructor
  · rintro ⟨hnext, hr⟩
    choose r hroot using hr
    refine ⟨r, ?_⟩
    apply Equiv.ext
    intro x
    obtain ⟨⟨i, j⟩, rfl⟩ := c.blocksFinEquiv.surjective x
    change label c v ⟨i, j⟩ = label c (shiftBlocks c w r) ⟨i, j⟩
    have h := successor_pow_label c v i 0 j.val
    rw [hnext, hroot, successor_pow_label] at h
    simpa [label_shiftBlocks, add_comm] using h.symm
  · rintro ⟨r, rfl⟩
    exact ⟨successor_shiftBlocks c w r, fun i => ⟨r i, by simp [label_shiftBlocks]⟩⟩

/-- Weights assigned to the successive labels of a block; the scoring direction may differ
between blocks. -/
def scores (c : Composition n) (z : Fin c.length → Fin n → ℝ) (w : Equiv.Perm (Fin n))
    (i : Fin c.length) (j : Fin (c.blocksFun i)) : ℝ := z i (label c w ⟨i, j⟩)

/-- Every internal prefix of every rooted block has positive score. Endpoints are not tested. -/
def PositiveBlocks (c : Composition n) (z : Fin c.length → Fin n → ℝ)
    (w : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j, 0 < j → j < c.blocksFun i → 0 < prefixSum (scores c z w i) 1 j

/-- The existing one-block Raney theorem selects a unique simultaneous positive display among
all words with the prescribed, ordered cycles. The hypotheses are on scores only; no hull
or containment event is implicit. -/
theorem existsUnique_positive_display (c : Composition n) (w : Equiv.Perm (Fin n))
    (z : Fin c.length → Fin n → ℝ)
    (hz : ∀ i, ∑ j, scores c z w i j = 0)
    (hno : ∀ i (S : Finset (Fin (c.blocksFun i))), S.Nonempty → S ≠ Finset.univ →
      ∑ j ∈ S, scores c z w i j ≠ 0) :
    ∃! v, SameOrderedCycles c v w ∧ PositiveBlocks c z v := by
  classical
  let P (i : Fin c.length) (r : Fin (c.blocksFun i)) :=
    ∀ j : ℕ, 0 < j → j < c.blocksFun i → 0 < prefixSum (scores c z w i) (Equiv.addRight r) j
  have hroot (i : Fin c.length) : ∃! r, P i r := by
    have h := card_positive_cyclic_roots_eq_one (scores c z w i) (hz i) (hno i) 1
    simpa [P, Finset.card_eq_one_iff_existsUnique] using h
  have hshift (r : ∀ i, Fin (c.blocksFun i)) :
      PositiveBlocks c z (shiftBlocks c w r) ↔ ∀ i, P i (r i) := by
    simp [PositiveBlocks, P, prefixSum, scores, label_shiftBlocks]
  choose a ha hu using hroot
  refine ⟨shiftBlocks c w a, ⟨(sameOrderedCycles_iff _ _ _).2 ⟨a, rfl⟩, (hshift a).2 ha⟩, ?_⟩
  rintro v ⟨hv, hp⟩
  obtain ⟨r, rfl⟩ := (sameOrderedCycles_iff _ _ _).1 hv
  have he : r = a := funext fun i => hu i _ ((hshift r).1 hp i)
  rw [he]

/-- Free choice of a global starting position, not just a block boundary, gives exactly
`n` distinct linear readings of one normalized labeled word. -/
theorem card_global_roots [NeZero n] (w : Equiv.Perm (Fin n)) :
    (Finset.univ.image fun r : Fin n => w * Equiv.addRight r).card = n := by
  have hinj : Function.Injective (fun r : Fin n => w * Equiv.addRight r) := by
    intro a b hab
    have h := Equiv.congr_fun hab (0 : Fin n)
    simpa [Equiv.Perm.mul_apply] using h
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

open Classical in
/-- With the first face and cyclic order of faces designated, the successful local Raney
rooting gives exactly `n` linear readings. The global root need not be a corner. Distinct geometric
families are not claimed disjoint by this theorem. -/
theorem card_rooted_positive_displays [NeZero n] (c : Composition n) (w : Equiv.Perm (Fin n))
    (z : Fin c.length → Fin n → ℝ)
    (hz : ∀ i, ∑ j, scores c z w i j = 0)
    (hno : ∀ i (S : Finset (Fin (c.blocksFun i))), S.Nonempty → S ≠ Finset.univ →
      ∑ j ∈ S, scores c z w i j ≠ 0) :
    ((Finset.univ.filter fun v => SameOrderedCycles c v w ∧ PositiveBlocks c z v).biUnion
      fun v => Finset.univ.image fun r : Fin n => v * Equiv.addRight r).card = n := by
  obtain ⟨v, hv, hu⟩ := existsUnique_positive_display c w z hz hno
  have he : (Finset.univ.filter fun u => SameOrderedCycles c u w ∧ PositiveBlocks c z u) =
      {v} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨hu u, fun h => h ▸ hv⟩
  simp [he, card_global_roots]

end Rwd.HullCycleCuts
