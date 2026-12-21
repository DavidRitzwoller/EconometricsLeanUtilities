/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Literature.MuirheadDirection.Reflection
import ELU.Analysis.Differentiation.QuadraticDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recursion for projected direction moments

Differentiate the reflection identity in each coordinate and sum.
The two sums over coordinate products reduce by unit length and support.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped Matrix
namespace ELU

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {U : Ω → I → ℝ} {P : Matrix I I ℝ}

/-- One coordinate derivative of the mixed moment relation. -/
theorem ProjectionDirection.coordinate (h : ProjectionDirection μ U P)
    (v : I → ℝ) (i : I) (q : ℕ) :
    (v ⬝ᵥ (P *ᵥ v)) * (2 * (q : ℝ) + 1) *
        (∫ ω, U ω i * U ω i * (v ⬝ᵥ U ω) ^ (2 * q) ∂μ) =
      P i i * (∫ ω, (v ⬝ᵥ U ω) ^ (2 * q + 2) ∂μ) +
        2 * (q : ℝ) * ((P *ᵥ v) i * ∫ ω, U ω i * (v ⬝ᵥ U ω) ^ (2 * q + 1) ∂μ) := by
  have hu := allMoments_of_unit h.meas h.unit
  have hl := (hasDerivAt_quadratic_coordinate h.symm v i).mul
    (hasDerivAt_dot_moment hu (hu i) v i (2 * q))
  have hr := (hasDerivAt_mulVec_coordinate P v i i).mul
    (hasDerivAt_dot_moment hu (allMoments_const 1) v i (2 * q + 1))
  simp only [one_mul] at hr
  have he := hl.unique (by
    convert hr using 1
    funext t
    exact h.mixed _ i q)
  simp only [zero_smul, add_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at he
  linarith only [he]

/-- The direction moments have the exact beta moment recursion, with
the trace in place of the dimension. -/
theorem ProjectionDirection.recursion (h : ProjectionDirection μ U P)
    (v : I → ℝ) (q : ℕ) :
    ((∑ i, P i i) + 2 * (q : ℝ)) * (∫ ω, (v ⬝ᵥ U ω) ^ (2 * q + 2) ∂μ) =
      (v ⬝ᵥ (P *ᵥ v)) * (2 * (q : ℝ) + 1) * ∫ ω, (v ⬝ᵥ U ω) ^ (2 * q) ∂μ := by
  have hu := allMoments_of_unit h.meas h.unit
  have hv := allMoments_dotProduct hu v
  have ha : (∑ i, ∫ ω, U ω i * U ω i * (v ⬝ᵥ U ω) ^ (2 * q) ∂μ) =
      ∫ ω, (v ⬝ᵥ U ω) ^ (2 * q) ∂μ := by
    rw [← integral_finsetSum _ fun i _ ↦ (((hu i).mul (hu i)).mul (hv.pow _)).integrable]
    apply integral_congr_ae
    filter_upwards [h.unit] with ω hω
    simp only [← sum_mul]
    exact congrArg (· * (v ⬝ᵥ U ω) ^ (2 * q)) hω |>.trans (one_mul _)
  have hb : (∑ i, (P *ᵥ v) i * ∫ ω, U ω i * (v ⬝ᵥ U ω) ^ (2 * q + 1) ∂μ) =
      ∫ ω, (v ⬝ᵥ U ω) ^ (2 * q + 2) ∂μ := by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ ↦
      (((hu i).mul (hv.pow _)).const_mul ((P *ᵥ v) i)).integrable]
    apply integral_congr_ae
    filter_upwards [h.support] with ω hω
    simp only [← mul_assoc, ← sum_mul]
    change ((P *ᵥ v) ⬝ᵥ U ω) * _ = _
    rw [projected_dot_eq h.symm hω, ← pow_succ']
  have he := sum_congr (s₁ := univ) rfl fun i _ ↦ h.coordinate v i q
  rw [← mul_sum, ha, sum_add_distrib, ← sum_mul, ← mul_sum, hb, ← add_mul] at he
  exact he.symm

end ELU
