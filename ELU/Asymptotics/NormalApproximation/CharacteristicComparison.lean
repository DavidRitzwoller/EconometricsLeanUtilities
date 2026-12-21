/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Asymptotics.NormalApproximation.CharacteristicEnvelope
public import ELU.Analysis.Inequalities.ProductComparison
public import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Tactic.Ring

/-!
# Characteristic function comparison for independent sums

Use a separate envelope and a separate third moment for each factor.
The exponential bound becomes useful on the interval where its negative
quadratic term dominates the positive cubic term.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real Finset
namespace ELU

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : I → Ω → ℝ}

/-- Product estimate with no identical-distribution assumption. -/
theorem charFun_sum_gaussian_error (hi : iIndepFun X μ) (h : ∀ i, MemLp (X i) 3 μ)
    (hm : ∀ i, (∫ ω, X i ω ∂μ) = 0) {t : ℝ} (ht : 0 ≤ t) :
    let v := ∑ i, ∫ ω, X i ω ^ 2 ∂μ
    let r := ∑ i, ∫ ω, |X i ω| ^ 3 ∂μ
    ‖charFun (μ.map (fun ω ↦ ∑ i, X i ω)) t - (exp (-v * t ^ 2 / 2) : ℂ)‖ ≤
      exp (-v * t ^ 2 / 2 + r * t ^ 3) * (4 * (r * t ^ 3)) := by
  let q := fun i ↦ -(∫ ω, X i ω ^ 2 ∂μ) * t ^ 2 / 2
  let p := fun i ↦ (∫ ω, |X i ω| ^ 3 ∂μ) * t ^ 3
  have hp (i : I) : 0 ≤ p i := mul_nonneg
    (integral_nonneg fun _ ↦ by positivity) (by positivity)
  have hh (i : I) := charFun_gaussian_envelope (h i) (hm i) ht
  have he := norm_prod_sub_prod_le (fun i ↦ charFun (μ.map (X i)) t)
    (fun i ↦ (exp (q i) : ℂ)) (fun i ↦ exp (q i + p i)) (fun i ↦ 4 * p i)
    (fun i ↦ (hh i).1) (fun i ↦ (hh i).2.1) (fun i ↦ by have := hp i; positivity)
    (fun i ↦ (hh i).2.2) univ
  rw [hi.charFun_map_fun_sum_eq_prod fun i ↦ (h i).aestronglyMeasurable.aemeasurable,
    Finset.prod_apply]
  rw [← Complex.ofReal_prod, ← Real.exp_sum, ← Real.exp_sum, sum_add_distrib,
    ← Finset.mul_sum] at he
  simpa only [q, p, ← sum_div, ← Finset.sum_mul, sum_neg_distrib] using he

end ELU
