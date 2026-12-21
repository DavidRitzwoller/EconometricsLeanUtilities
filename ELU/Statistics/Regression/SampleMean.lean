/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.Centering
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Ring

/-!
# Moments after empirical centering

Finite averages preserve finite moments. All ordered covariance terms are
retained. Neither independence nor equality of marginal laws is required.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
namespace ELU

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {X Y : Fin n → Ω → ℝ} {p : ℝ≥0∞}

/-- Moment bound for the arithmetic mean of a dependent sample. -/
theorem memLp_sampleMean (hX : ∀ i, MemLp (X i) p μ) :
    MemLp (fun ω ↦ sampleMean (fun i ↦ X i ω)) p μ := by
  simp only [sampleMean, div_eq_mul_inv]
  exact (memLp_finsetSum univ (fun i _ ↦ hX i)).mul_const _

/-- Subtracting the sample average preserves membership in the same space. -/
theorem memLp_center (hX : ∀ i, MemLp (X i) p μ) (i : Fin n) :
    MemLp (fun ω ↦ center (fun k ↦ X k ω) i) p μ :=
  (hX i).sub (memLp_sampleMean hX)

variable [IsProbabilityMeasure μ]

/-- Covariance of the means uses every ordered pair from the two columns. -/
theorem covariance_sampleMean (hX : ∀ i, MemLp (X i) 2 μ) (hY : ∀ i, MemLp (Y i) 2 μ) :
    cov[fun ω ↦ sampleMean (fun i ↦ X i ω), fun ω ↦ sampleMean (fun i ↦ Y i ω); μ] =
      (∑ i, ∑ j, cov[X i, Y j; μ]) / (n : ℝ) ^ 2 := by
  simp only [sampleMean, covariance_fun_div_left, covariance_fun_div_right,
    covariance_fun_sum_fun_sum hX hY]
  ring

/-- Variance of an empirical mean with arbitrary dependence. -/
theorem variance_sampleMean (hX : ∀ i, MemLp (X i) 2 μ) :
    Var[fun ω ↦ sampleMean (fun i ↦ X i ω); μ] =
      (∑ i, ∑ j, cov[X i, X j; μ]) / (n : ℝ) ^ 2 := by
  rw [← covariance_self (memLp_sampleMean hX).aemeasurable, covariance_sampleMean hX hX]

/-- Exact entrywise covariance after empirical centering of both columns. -/
theorem covariance_center (hX : ∀ i, MemLp (X i) 2 μ) (hY : ∀ i, MemLp (Y i) 2 μ)
    (i j : Fin n) :
    cov[fun ω ↦ center (fun k ↦ X k ω) i, fun ω ↦ center (fun k ↦ Y k ω) j; μ] =
      cov[X i, Y j; μ] - (∑ k, (cov[X i, Y k; μ] + cov[X k, Y j; μ])) / (n : ℝ) +
        (∑ k, ∑ l, cov[X k, Y l; μ]) / (n : ℝ) ^ 2 := by
  unfold center
  rw [covariance_fun_sub_fun_sub (hX i) (memLp_sampleMean hX) (hY j) (memLp_sampleMean hY),
    covariance_sampleMean hX hY]
  simp only [sampleMean, covariance_fun_div_right, covariance_fun_div_left,
    covariance_fun_sum_right hY (hX i), covariance_fun_sum_left hX (hY j), sum_add_distrib]
  ring

end ELU
