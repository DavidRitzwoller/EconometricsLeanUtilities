/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Conditional.PairAverage
public import ELU.Probability.Conditional.PairVariance
public import ELU.Probability.Conditional.VarianceComponents
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Expected conditional variance for sums of ordered pairs
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset
namespace ELU

variable {Ω I : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X Y W : Ω → ℝ}

/-- A version of a conditional covariance is integrable, with mean
given by the covariance difference. -/
theorem conditional_covariance_integral (hm : m ≤ m₀)
    (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ)
    (he : μ[X * Y | m] - μ[X | m] * μ[Y | m] =ᵐ[μ] W) :
    Integrable W μ ∧ cov[X, Y; μ] - cov[μ[X | m], μ[Y | m]; μ] = μ[W] := by
  have hx' := hx.condExp (m := m) one_le_two
  have hy' := hy.condExp (m := m) one_le_two
  have hi : Integrable (μ[X | m] * μ[Y | m]) μ := hx'.integrable_mul hy'
  refine ⟨(integrable_condExp.sub hi).congr he, ?_⟩
  rw [covariance_eq_sub hx hy, covariance_eq_sub hx' hy', ← integral_congr_ae he,
    integral_sub' integrable_condExp hi, integral_condExp hm, integral_condExp hm,
    integral_condExp hm, sub_sub_sub_cancel_right]

variable [Fintype I] {F : I → I → Ω → ℝ}

/-- Expand both variances from total variance in the same pair coordinates. -/
theorem mean_condVar_pairAverage (hm : m ≤ m₀) (h : ∀ i j, MemLp (F i j) 2 μ) :
    μ[Var[pairAverage F; μ | m]] =
      (∑ i, ∑ j, ∑ k, ∑ l, (cov[F i j, F k l; μ] -
        cov[μ[F i j | m], μ[F k l | m]; μ])) / (Fintype.card I : ℝ) ^ 4 := by
  have ht := integral_condVar_add_variance_condExp hm (memLp_pairAverage h)
  have he := condExp_pairAverage (m := m) (fun i j ↦ (h i j).integrable one_le_two)
    (Y := fun i j ↦ μ[F i j | m]) (fun _ _ ↦ .refl _ _)
  rw [variance_congr he] at ht
  rw [eq_sub_iff_add_eq.mpr ht]
  unfold pairAverage
  rw [variance_pair_average h,
    variance_pair_average (fun i j ↦ (h i j).condExp (m := m) one_le_two)]
  simp only [sum_sub_distrib, sub_div]

end ELU
