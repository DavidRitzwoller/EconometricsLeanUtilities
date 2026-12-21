import ELU.Algebra.FiniteSums.SparseLargeEntries
import ELU.Algebra.FiniteSums.WeightedAffineBound
import Mathlib.Tactic.NormNum

open ELU Finset MeasureTheory

-- A row of errors proportional to squared entries. On weak
-- entries the error is at most 1/16.
example {I : Type*} [Fintype I] [DecidableEq I] (i : I) (a : I → ℝ)
    (h : ∀ j, |a j| ≤ 1) (ht : ∑ j, |a j| ≤ 3)
    (hs : #{j | j ≠ i ∧ a j ≠ 0} ≤ 25) :
    (∑ j, |a j ^ 2|) ≤ 26 * (1 / 16) + 12 := by
  have he := sparse_large_row i a (fun j ↦ a j ^ 2) (by norm_num : (0 : ℝ) < 1 / 4)
    ht hs (fun j hj ↦ by simp [hj]) (by norm_num : (0 : ℝ) ≤ 1 / 16)
    (by norm_num : (0 : ℝ) ≤ 1)
    (fun j hj ↦ by rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hj 2).trans (by norm_num))
    (fun j _ ↦ by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (h j))
  norm_num at he ⊢
  exact he

-- A random response with both a fixed and a proportional error.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W R : Ω → ℝ}
    (hw : AllMoments μ W) (hr : AllMoments μ R) :
    (∫ ω, |W ω| * |1 - R ω| ∂μ) ≤
      (∫ ω, |W ω| ∂μ) + ∫ ω, |W ω| * |R ω| ∂μ := by
  simpa only [one_mul] using weighted_affine_le hw hr.abs (a := 1) (b := 1)
    (X := fun ω ↦ 1 - R ω) (fun ω ↦ by simpa using abs_sub (1 : ℝ) (R ω))
