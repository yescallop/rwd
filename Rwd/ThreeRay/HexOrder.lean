/-
Copyright (c) 2026 Randomly Walked Dog contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini 4 Neon
-/
module

public import Rwd.ThreeRay.TheoremA

/-!
# Three-Ray Hexagonal Six-Extrema Corner Theorem

For any simple polygon `P : SimplePoly K` (`K ≥ 3`) whose edges lie on the three normalized rays
`A = (1, 0)`, `B = (0, 1)`, `C = (-1, -1)`, this module proves via the `SL₂(ℝ)` 3-fold rotational
symmetry `M (x, y) = (-y, x - y)` and `Rwd.threeRay_theoremA`:

* **`threeRay_hex_six_extrema`**: The signed cyclic winding `(nBC : ℤ) - nCB` is `±1`, and:
  - In the **CCW (`+1`)** orientation:
    - there is an `x`-min vertex with `C → A` turn,
    - there is a `y`-min vertex with `A → B` turn,
    - there is a `z`-max (`x - y` max) vertex with `A → B` turn,
    - there is an `x`-max vertex with `B → C` turn,
    - there is a `y`-max vertex with `B → C` turn,
    - there is a `z`-min (`x - y` min) vertex with `C → A` turn.
  - In the **CW (`-1`)** orientation: the exact reversed turn types hold at all 6 extrema.
-/

@[expose] public section

namespace Rwd

namespace ThreeRayHex

open scoped BigOperators

/-- Normalized three-ray types: `A = (1, 0)`, `B = (0, 1)`, `C = (-1, -1)`. -/
inductive NormRay where
  | A
  | B
  | C
  deriving DecidableEq, Repr

/-- Predicate that a nonzero plane vector `v` lies strictly on normalized ray `t`. -/
def OnNormRay (t : NormRay) (v : Plane) : Prop :=
  match t with
  | .A => 0 < v.1 ∧ v.2 = 0
  | .B => v.1 = 0 ∧ 0 < v.2
  | .C => v.1 < 0 ∧ v.2 = v.1

/-- Orientation-preserving `GL₂(ℝ)` map sending `(1, 0) ↦ (-2, 0)`, `(0, 1) ↦ (1, -1)`,
`(-1, -1) ↦ (1, 1)` (determinant `+2`). -/
noncomputable def normToThmA : Plane ≃ₗ[ℝ] Plane :=
  let f : Plane →ₗ[ℝ] Plane :=
    { toFun := fun p => (-2 * p.1 + p.2, -p.2)
      map_add' := fun p q => by ext <;> simp <;> ring
      map_smul' := fun r p => by
        ext
        · simp; ring
        · simp }
  let g : Plane →ₗ[ℝ] Plane :=
    { toFun := fun q => (-(q.1 + q.2) / 2, -q.2)
      map_add' := fun p q => by ext <;> simp <;> ring
      map_smul' := fun r p => by
        ext
        · simp; ring
        · simp }
  LinearEquiv.ofLinearMap f g
    (by ext <;> simp [f, g] <;> ring)
    (by ext <;> simp [f, g])

/-- Orientation-preserving `SL₂(ℝ)` 3-fold cyclic ray rotation `M (x, y) = (-y, x - y)`
sending `(1, 0) ↦ (0, 1) ↦ (-1, -1) ↦ (1, 0)` (determinant `+1`). -/
def rot3 : Plane ≃ₗ[ℝ] Plane :=
  let f : Plane →ₗ[ℝ] Plane :=
    { toFun := fun p => (-p.2, p.1 - p.2)
      map_add' := fun p q => by ext <;> simp <;> ring
      map_smul' := fun r p => by
        ext
        · simp
        · simp; ring }
  let g : Plane →ₗ[ℝ] Plane :=
    { toFun := fun q => (q.2 - q.1, -q.1)
      map_add' := fun p q => by ext <;> simp <;> ring
      map_smul' := fun r p => by
        ext
        · simp; ring
        · simp }
  LinearEquiv.ofLinearMap f g
    (by ext <;> simp [f, g])
    (by ext <;> simp [f, g])

/-- Ray label map induced by `normToThmA`: `A ↦ A`, `B ↦ C`, `C ↦ B`. -/
def normToThmARay : NormRay → ThreeRayType
  | .A => .A
  | .B => .C
  | .C => .B

/-- Cyclic ray shift induced by `rot3`: `A ↦ B ↦ C ↦ A`. -/
def rot3Ray : NormRay → NormRay
  | .A => .B
  | .B => .C
  | .C => .A

lemma normToThmA_onThreeRay {t : NormRay} {v : Plane} (h : OnNormRay t v) :
    OnThreeRay (normToThmARay t) (normToThmA v) := by
  cases t with
  | A =>
    rcases h with ⟨h1, h2⟩
    exact ⟨by simp [normToThmA, h2]; linarith, by simp [normToThmA, h2]⟩
  | B =>
    rcases h with ⟨h1, h2⟩
    exact ⟨by simp [normToThmA, h1]; linarith, by simp [normToThmA, h1]⟩
  | C =>
    rcases h with ⟨h1, h2⟩
    exact ⟨by simp [normToThmA, h2]; linarith, by simp [normToThmA, h2]; linarith⟩

lemma rot3_onNormRay {t : NormRay} {v : Plane} (h : OnNormRay t v) :
    OnNormRay (rot3Ray t) (rot3 v) := by
  cases t with
  | A =>
    rcases h with ⟨h1, h2⟩
    exact ⟨by simp [rot3, h2], by simp [rot3, h2]; linarith⟩
  | B =>
    rcases h with ⟨h1, h2⟩
    exact ⟨by simp [rot3, h1]; linarith, by simp [rot3, h1]⟩
  | C =>
    rcases h with ⟨h1, h2⟩
    exact ⟨by simp [rot3, h2]; linarith, by simp [rot3, h2]⟩

/-- Transition count between two normalized ray types along a cyclic sequence `τ`. -/
def normTransCount {K : ℕ} [NeZero K] (τ : Fin K → NormRay) (t₁ t₂ : NormRay) : ℕ :=
  (Finset.univ.filter fun i : Fin K => τ i = t₁ ∧ τ (i + 1) = t₂).card

private lemma transCount_comp_normToThmARay {K : ℕ} [NeZero K]
    (τ : Fin K → NormRay) (t₁ t₂ : NormRay) :
    transCount (fun i => normToThmARay (τ i)) (normToThmARay t₁) (normToThmARay t₂) =
      normTransCount τ t₁ t₂ := by
  unfold transCount normTransCount
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hinj : Function.Injective normToThmARay := by
    intro x y h; cases x <;> cases y <;> simp_all [normToThmARay]
  exact ⟨fun ⟨h1, h2⟩ => ⟨hinj h1, hinj h2⟩, fun ⟨h1, h2⟩ => ⟨congrArg _ h1, congrArg _ h2⟩⟩

private lemma transCount_rot3_flow {K : ℕ} [NeZero K] (τ : Fin K → NormRay) :
    (normTransCount τ .B .C : ℤ) - normTransCount τ .C .B =
      (normTransCount τ .A .B : ℤ) - normTransCount τ .B .A ∧
    (normTransCount τ .B .C : ℤ) - normTransCount τ .C .B =
      (normTransCount τ .C .A : ℤ) - normTransCount τ .A .C := by
  have hf := transCount_flow (fun i => normToThmARay (τ i))
  have hBC : transCount (fun i => normToThmARay (τ i)) .C .B = normTransCount τ .B .C :=
    transCount_comp_normToThmARay τ .B .C
  have hCB : transCount (fun i => normToThmARay (τ i)) .B .C = normTransCount τ .C .B :=
    transCount_comp_normToThmARay τ .C .B
  have hAB : transCount (fun i => normToThmARay (τ i)) .A .C = normTransCount τ .A .B :=
    transCount_comp_normToThmARay τ .A .B
  have hBA : transCount (fun i => normToThmARay (τ i)) .C .A = normTransCount τ .B .A :=
    transCount_comp_normToThmARay τ .B .A
  have hCA : transCount (fun i => normToThmARay (τ i)) .B .A = normTransCount τ .C .A :=
    transCount_comp_normToThmARay τ .C .A
  have hAC : transCount (fun i => normToThmARay (τ i)) .A .B = normTransCount τ .A .C :=
    transCount_comp_normToThmARay τ .A .C
  omega

/-- **Three-Ray Hexagonal Six-Extrema Corner Theorem**:
For any simple polygon `P : SimplePoly K` (`K ≥ 3`) with edges on the normalized three rays
`A = (1, 0)`, `B = (0, 1)`, `C = (-1, -1)`, the cyclic winding `(nBC : ℤ) - nCB` is `±1` and
determines the exact incoming/outgoing ray types at all 6 coordinate extrema
`(x_min, x_max, y_min, y_max, z_min, z_max)` where `z(p) = p.1 - p.2`. -/
theorem threeRay_hex_six_extrema {K : ℕ} [NeZero K] (P : SimplePoly K)
    (τ : Fin K → NormRay) (hτ : ∀ i : Fin K, OnNormRay (τ i) (P.edge i)) :
    ∃ i_xmin i_xmax i_ymin i_ymax i_zmin i_zmax : Fin K,
      (∀ j : Fin K, (P.v i_xmin).1 ≤ (P.v j).1) ∧
      (∀ j : Fin K, (P.v j).1 ≤ (P.v i_xmax).1) ∧
      (∀ j : Fin K, (P.v i_ymin).2 ≤ (P.v j).2) ∧
      (∀ j : Fin K, (P.v j).2 ≤ (P.v i_ymax).2) ∧
      (∀ j : Fin K, (P.v i_zmin).1 - (P.v i_zmin).2 ≤ (P.v j).1 - (P.v j).2) ∧
      (∀ j : Fin K, (P.v j).1 - (P.v j).2 ≤ (P.v i_zmax).1 - (P.v i_zmax).2) ∧
      (((normTransCount τ .B .C : ℤ) - normTransCount τ .C .B = 1 ∧
        (τ (i_xmin - 1) = .C ∧ τ i_xmin = .A) ∧
        (τ (i_ymin - 1) = .A ∧ τ i_ymin = .B) ∧
        (τ (i_zmax - 1) = .A ∧ τ i_zmax = .B) ∧
        (τ (i_xmax - 1) = .B ∧ τ i_xmax = .C) ∧
        (τ (i_ymax - 1) = .B ∧ τ i_ymax = .C) ∧
        (τ (i_zmin - 1) = .C ∧ τ i_zmin = .A)) ∨
       ((normTransCount τ .B .C : ℤ) - normTransCount τ .C .B = -1 ∧
        (τ (i_xmin - 1) = .C ∧ τ i_xmin = .B) ∧
        (τ (i_ymin - 1) = .C ∧ τ i_ymin = .B) ∧
        (τ (i_zmax - 1) = .A ∧ τ i_zmax = .C) ∧
        (τ (i_xmax - 1) = .A ∧ τ i_xmax = .C) ∧
        (τ (i_ymax - 1) = .B ∧ τ i_ymax = .A) ∧
        (τ (i_zmin - 1) = .B ∧ τ i_zmin = .A))) := by
  have hflow := transCount_rot3_flow τ
  -- Map 1: `P1 = P.mapLinear normToThmA`, second coordinate `-y`.
  let P1 := P.mapLinear normToThmA
  let τ1 : Fin K → ThreeRayType := fun i => normToThmARay (τ i)
  have hτ1 : ∀ i, OnThreeRay (τ1 i) (P1.edge i) := fun i => by
    have he : P1.edge i = normToThmA (P.edge i) := by
      simp [P1, SimplePoly.edge, SimplePoly.mapLinear, map_sub]
    rw [he]; exact normToThmA_onThreeRay (hτ i)
  obtain ⟨i_ymin, i_ymax, hymin_v, hymax_v, hout_ymin, hin_ymax, hor1⟩ :=
    threeRay_theoremA P1 τ1 hτ1
  -- Map 2: `P2 = (P.mapLinear rot3).mapLinear normToThmA`, second coordinate `-(x - y)`.
  let P_r1 := P.mapLinear rot3
  let τ_r1 : Fin K → NormRay := fun i => rot3Ray (τ i)
  have hτ_r1 : ∀ i, OnNormRay (τ_r1 i) (P_r1.edge i) := fun i => by
    have he : P_r1.edge i = rot3 (P.edge i) := by
      simp [P_r1, SimplePoly.edge, SimplePoly.mapLinear, map_sub]
    rw [he]; exact rot3_onNormRay (hτ i)
  let P2 := P_r1.mapLinear normToThmA
  let τ2 : Fin K → ThreeRayType := fun i => normToThmARay (τ_r1 i)
  have hτ2 : ∀ i, OnThreeRay (τ2 i) (P2.edge i) := fun i => by
    have he : P2.edge i = normToThmA (P_r1.edge i) := by
      simp [P2, SimplePoly.edge, SimplePoly.mapLinear, map_sub]
    rw [he]; exact normToThmA_onThreeRay (hτ_r1 i)
  obtain ⟨i_zmin, i_zmax, hzmin_v, hzmax_v, hout_zmin, hin_zmax, hor2⟩ :=
    threeRay_theoremA P2 τ2 hτ2
  -- Map 3: `P3 = (P_r1.mapLinear rot3).mapLinear normToThmA`, second coordinate `x`.
  let P_r2 := P_r1.mapLinear rot3
  let τ_r2 : Fin K → NormRay := fun i => rot3Ray (τ_r1 i)
  have hτ_r2 : ∀ i, OnNormRay (τ_r2 i) (P_r2.edge i) := fun i => by
    have he : P_r2.edge i = rot3 (P_r1.edge i) := by
      simp [P_r2, SimplePoly.edge, SimplePoly.mapLinear, map_sub]
    rw [he]; exact rot3_onNormRay (hτ_r1 i)
  let P3 := P_r2.mapLinear normToThmA
  let τ3 : Fin K → ThreeRayType := fun i => normToThmARay (τ_r2 i)
  have hτ3 : ∀ i, OnThreeRay (τ3 i) (P3.edge i) := fun i => by
    have he : P3.edge i = normToThmA (P_r2.edge i) := by
      simp [P3, SimplePoly.edge, SimplePoly.mapLinear, map_sub]
    rw [he]; exact normToThmA_onThreeRay (hτ_r2 i)
  obtain ⟨i_xmax, i_xmin, hxmax_v, hxmin_v, hout_xmax, hin_xmin, hor3⟩ :=
    threeRay_theoremA P3 τ3 hτ3
  -- Relate the three winding numbers to `(normTransCount τ .B .C : ℤ) - normTransCount τ .C .B`:
  have hw1 : (transCount τ1 .C .B : ℤ) - transCount τ1 .B .C =
      (normTransCount τ .B .C : ℤ) - normTransCount τ .C .B := by
    rw [show transCount τ1 .C .B = normTransCount τ .B .C from
      transCount_comp_normToThmARay τ .B .C,
      show transCount τ1 .B .C = normTransCount τ .C .B from
      transCount_comp_normToThmARay τ .C .B]
  have hw2 : (transCount τ2 .C .B : ℤ) - transCount τ2 .B .C =
      (normTransCount τ .B .C : ℤ) - normTransCount τ .C .B := by
    have h1 : transCount τ2 .C .B = normTransCount τ .A .B := by
      unfold transCount normTransCount; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, τ2, τ_r1]
      cases τ i <;> cases τ (i + 1) <;> simp [rot3Ray, normToThmARay]
    have h2 : transCount τ2 .B .C = normTransCount τ .B .A := by
      unfold transCount normTransCount; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, τ2, τ_r1]
      cases τ i <;> cases τ (i + 1) <;> simp [rot3Ray, normToThmARay]
    rw [h1, h2, hflow.1]
  have hw3 : (transCount τ3 .C .B : ℤ) - transCount τ3 .B .C =
      (normTransCount τ .B .C : ℤ) - normTransCount τ .C .B := by
    have h1 : transCount τ3 .C .B = normTransCount τ .C .A := by
      unfold transCount normTransCount; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, τ3, τ_r2, τ_r1]
      cases τ i <;> cases τ (i + 1) <;> simp [rot3Ray, normToThmARay]
    have h2 : transCount τ3 .B .C = normTransCount τ .A .C := by
      unfold transCount normTransCount; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, τ3, τ_r2, τ_r1]
      cases τ i <;> cases τ (i + 1) <;> simp [rot3Ray, normToThmARay]
    rw [h1, h2, hflow.2]
  -- Coordinate identities for `P1`, `P2`, `P3`:
  have hP1_y : ∀ j : Fin K, (P1.v j).2 = -(P.v j).2 := fun j => by
    simp [P1, SimplePoly.mapLinear, normToThmA]
  have hP2_y : ∀ j : Fin K, (P2.v j).2 = -((P.v j).1 - (P.v j).2) := fun j => by
    simp [P2, P_r1, SimplePoly.mapLinear, normToThmA, rot3]
  have hP3_y : ∀ j : Fin K, (P3.v j).2 = (P.v j).1 := fun j => by
    simp [P3, P_r2, P_r1, SimplePoly.mapLinear, normToThmA, rot3]
  -- Helper lemmas to decode `τ1, τ2, τ3` back to `τ`:
  have dec1 : ∀ i, (τ1 i = .A → τ i = .A) ∧ (τ1 i = .B → τ i = .C) ∧ (τ1 i = .C → τ i = .B) := by
    intro i; dsimp only [τ1]; cases τ i <;> simp [normToThmARay]
  have dec2 : ∀ i, (τ2 i = .A → τ i = .C) ∧ (τ2 i = .B → τ i = .B) ∧ (τ2 i = .C → τ i = .A) := by
    intro i; dsimp only [τ2, τ_r1]; cases τ i <;> simp [rot3Ray, normToThmARay]
  have dec3 : ∀ i, (τ3 i = .A → τ i = .B) ∧ (τ3 i = .B → τ i = .A) ∧ (τ3 i = .C → τ i = .C) := by
    intro i; dsimp only [τ3, τ_r2, τ_r1]; cases τ i <;> simp [rot3Ray, normToThmARay]
  refine ⟨i_xmin, i_xmax, i_ymin, i_ymax, i_zmin, i_zmax,
    fun j => by simpa [hP3_y] using hxmin_v j,
    fun j => by simpa [hP3_y] using hxmax_v j,
    fun j => by have := hymin_v j; rw [hP1_y, hP1_y] at this; linarith,
    fun j => by have := hymax_v j; rw [hP1_y, hP1_y] at this; linarith,
    fun j => by have := hzmin_v j; rw [hP2_y, hP2_y] at this; linarith,
    fun j => by have := hzmax_v j; rw [hP2_y, hP2_y] at this; linarith, ?_⟩
  rw [hw1] at hor1; rw [hw2] at hor2; rw [hw3] at hor3
  rcases hor1 with ⟨hw, h1a, h1b⟩ | ⟨hw, h1a, h1b⟩
  · left
    rcases hor2 with ⟨_, h2a, h2b⟩ | ⟨hbad, _, _⟩
    · rcases hor3 with ⟨_, h3a, h3b⟩ | ⟨hbad, _, _⟩
      · exact ⟨hw,
          ⟨(dec3 _).2.2 hin_xmin, (dec3 _).2.1 h3b⟩,
          ⟨(dec1 _).1 h1a, (dec1 _).2.2 hout_ymin⟩,
          ⟨(dec2 _).2.2 hin_zmax, (dec2 _).2.1 h2b⟩,
          ⟨(dec3 _).1 h3a, (dec3 _).2.2 hout_xmax⟩,
          ⟨(dec1 _).2.2 hin_ymax, (dec1 _).2.1 h1b⟩,
          ⟨(dec2 _).1 h2a, (dec2 _).2.2 hout_zmin⟩⟩
      · omega
    · omega
  · right
    rcases hor2 with ⟨hbad, _, _⟩ | ⟨_, h2a, h2b⟩
    · omega
    · rcases hor3 with ⟨hbad, _, _⟩ | ⟨_, h3a, h3b⟩
      · omega
      · exact ⟨hw,
          ⟨(dec3 _).2.2 hin_xmin, (dec3 _).1 h3b⟩,
          ⟨(dec1 _).2.1 h1a, (dec1 _).2.2 hout_ymin⟩,
          ⟨(dec2 _).2.2 hin_zmax, (dec2 _).1 h2b⟩,
          ⟨(dec3 _).2.1 h3a, (dec3 _).2.2 hout_xmax⟩,
          ⟨(dec1 _).2.2 hin_ymax, (dec1 _).1 h1b⟩,
          ⟨(dec2 _).2.1 h2a, (dec2 _).2.2 hout_zmin⟩⟩

end ThreeRayHex

end Rwd
