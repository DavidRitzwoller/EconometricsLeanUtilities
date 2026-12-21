/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.Regression.ResidualProjection
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp

/-!
# Sample covariance and the unexplained variance fraction

The centered covariance uses the sample size as divisor. As in the
underlying field, the quotient is total at a zero denominator.
-/

@[expose] public section
open Real
namespace ELU
variable {n : ℕ}

/-- Empirical covariance with divisor `n`. -/
noncomputable def sampleCov (x y : Fin n → ℝ) : ℝ :=
  sampleMean fun i ↦ center x i * center y i

/-- Pearson correlation of two finite vectors. -/
noncomputable def sampleCorrelation (x y : Fin n → ℝ) : ℝ :=
  sampleCov x y / √(sampleCov x x * sampleCov y y)

theorem sampleCov_comm (x y : Fin n → ℝ) : sampleCov x y = sampleCov y x := by
  simp only [sampleCov, mul_comm]

theorem sampleCov_self (x : Fin n → ℝ) :
    sampleCov x x = (∑ i, (center x i) ^ 2) / n := by
  simp only [sampleCov, sampleMean, sq]

/-- For a nonconstant regressor and a nonzero residual, the unexplained
variance fraction equals one minus squared correlation. -/
theorem one_sub_sampleCorrelation_sq (hn : 0 < n) (x y : Fin n → ℝ)
    (hx : 0 < ∑ i, (center x i) ^ 2) (hr : 0 < ∑ i, (residualize y x i) ^ 2) :
    1 - sampleCorrelation x y ^ 2 =
      (∑ i, (residualize y x i) ^ 2) / (∑ i, (center y i) ^ 2) ∧
    0 < 1 - sampleCorrelation x y ^ 2 := by
  have hy : 0 < ∑ i, (center y i) ^ 2 := by
    rw [sum_sq_residualize y x hx] at hr
    exact lt_of_lt_of_le hr (sub_le_self _ (div_nonneg (sq_nonneg _) hx.le))
  suffices he : 1 - sampleCorrelation x y ^ 2 =
      (∑ i, (residualize y x i) ^ 2) / (∑ i, (center y i) ^ 2) from
    ⟨he, he.symm ▸ div_pos hr hy⟩
  rw [sampleCorrelation, sampleCov_comm x y, sampleCov_self, sampleCov_self,
    sum_sq_residualize y x hx, div_pow, sq_sqrt (by positivity)]
  unfold sampleCov sampleMean
  field_simp

end ELU
