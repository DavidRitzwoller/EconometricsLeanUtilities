/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Comparison.GaussianRowEvents
public import ELU.Probability.Gaussian.GramMatrices.GramBlockMarginals
import Mathlib.Tactic.Linarith

/-!
# Cross-block contraction of two weighted Gram selections
-/

@[expose] public section
open MeasureTheory Matrix Real Finset
open scoped MatrixOrder
namespace ELU

variable {I J K D : Type*} [Fintype D]

theorem weightedGramEvent_even (w : D → ℝ) (δ : ℝ) (i j : I) (x : D → I → ℝ) :
    -x ∈ weightedGramEvent w δ i j ↔ x ∈ weightedGramEvent w δ i j := by
  simp [weightedGramEvent]

variable [Fintype I] [DecidableEq I] {A : Matrix I I ℝ} {c : ℝ}

theorem weightedGramCov_cross [Fintype J] [Fintype K] (ha : A.PosDef) (hc : 0 < c)
    (hl : ∀ x : I → ℝ, c * (∑ i, x i ^ 2) ≤ ∑ i, ∑ j, x i * A i j * x j)
    {f : J → I} {g : K → I} (hf : Function.Injective f) (hg : Function.Injective g)
    (w : D → ℝ) (δ : ℝ) (i j : J) (k l : K) :
    |weightedGramCov w δ A (f i) (f j) (g k) (g l)| ≤
      ((∑ a, ∑ b, A (f a) (g b) ^ 2) / c ^ 2) *
        √((centeredArrayLaw D A).real (weightedGramEvent w δ (f i) (f j))) *
        √((centeredArrayLaw D A).real (weightedGramEvent w δ (g k) (g l))) := by
  classical
  have h := gaussianArray_sample D ha.posSemidef
  have hm := measurable_arrayFactor D (CFC.sqrt A)
  have hp : MeasurePreserving (arraySample D A) (diagonalNormal 1) (centeredArrayLaw D A) :=
    ⟨hm,rfl⟩
  rw [h.weightedGramCov_eq ha.posSemidef,
    ← hp.measureReal_preimage (measurableSet_weightedGramEvent w δ (f i) (f j)).nullMeasurableSet,
    ← hp.measureReal_preimage (measurableSet_weightedGramEvent w δ (g k) (g l)).nullMeasurableSet]
  exact h.even_rows hm ha hc hl hf hg (measurableSet_weightedGramEvent w δ i j)
    (measurableSet_weightedGramEvent w δ k l) (weightedGramEvent_even _ _ _ _)

omit [Fintype I] in
theorem sum_pair_sq_le (x : I → ℝ) (k l : I) :
    (∑ u : ({k,l} : Finset I), x u ^ 2) ≤ x k ^ 2 + x l ^ 2 := by
  rw [Finset.sum_coe_sort (s := {k,l}) (f := fun i ↦ x i ^ 2)]
  by_cases h : k = l
  · subst k
    simp [sq_nonneg]
  simp [h]

omit [Fintype D] in
/-- A repeated first row costs only its two squared cross entries.
The second group is a singleton if the two labels coincide. -/
theorem weightedGramCov_diagonal {d : ℕ} (ha : A.PosDef) (hc : 0 < c)
    (hl : ∀ x : I → ℝ, c * (∑ i, x i ^ 2) ≤ ∑ i, ∑ j, x i * A i j * x j)
    (w : Fin d → ℝ) (δ : ℝ) (i k l : I) :
    |weightedGramCov w δ A i i k l| ≤ ((A i k ^ 2 + A i l ^ 2) / c ^ 2) *
      √(gaussianGramTail w δ √(A k k * A l l) (A k l / √(A k k * A l l))) := by
  have := centeredArrayLaw_probability (Fin d) A
  let g : ({k,l} : Finset I) → I := Subtype.val
  have ht := weightedGramCov_cross ha hc hl
    (show Function.Injective (fun _ : Unit ↦ i) from Function.injective_of_subsingleton _)
    (show Function.Injective g from Subtype.val_injective) w δ () ()
    ⟨k,by simp⟩ ⟨l,by simp⟩
  rw [← weightedGramEvent_probability ha.posSemidef]
  rw [Fintype.sum_unique] at ht
  refine ht.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have h1 : √((centeredArrayLaw (Fin d) A).real (weightedGramEvent w δ i i)) ≤ 1 :=
    sqrt_le_one.mpr measureReal_le_one
  refine (mul_le_of_le_one_right ?_ h1).trans (div_le_div_of_nonneg_right
    (sum_pair_sq_le (A i) k l) (sq_nonneg _))
  exact div_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)

end ELU
