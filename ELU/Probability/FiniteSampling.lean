/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monte Carlo averaging on a finite probability space

The law of a tuple is a product, so samples are drawn with replacement.
The bound uses the uncentered second moment of the statistic.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
namespace ELU

/-- Chebyshev bound for a sample mean under independent draws with replacement. -/
theorem finite_draws_tail {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite α] (ν : Measure α) [IsProbabilityMeasure ν] (f : α → ℝ)
    {r : ℕ} (hr : 0 < r) {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun _ : Fin r ↦ ν) {P | t < |(∑ q, f (P q)) / r - ∫ x, f x ∂ν|} ≤
      ENNReal.ofReal ((∫ x, f x ^ 2 ∂ν) / (r * t ^ 2)) := by
  let m := Measure.pi fun _ : Fin r ↦ ν
  let X := fun q (P : Fin r → α) ↦ f (P q)
  have hm : Measurable f := measurable_of_countable f
  have hi : iIndepFun X m :=
    iIndepFun_pi (μ := fun _ : Fin r ↦ ν) (X := fun _ ↦ f) fun _ ↦ hm.aemeasurable
  have hx (q) : MemLp (X q) 2 m :=
    (memLp_two_iff_integrable_sq (hm.comp (measurable_pi_apply q)).aestronglyMeasurable).2
      Integrable.of_finite
  have he (q : Fin r) (g : α → ℝ) : (∫ P, g (P q) ∂m) = ∫ x, g x ∂ν := by
    have hp := measurePreserving_eval (fun _ : Fin r ↦ ν) q
    rw [← integral_map hp.measurable.aemeasurable (measurable_of_countable g).aestronglyMeasurable,
      hp.map_eq]
  let Y := ∑ q, X q
  have hy : MemLp Y 2 m := memLp_finsetSum' _ fun q _ ↦ hx q
  have hv : variance Y m ≤ r * ∫ x, f x ^ 2 ∂ν := by
    unfold Y
    rw [IndepFun.variance_sum (fun q _ ↦ hx q) (fun i _ j _ h ↦ hi.indepFun h)]
    refine (sum_le_sum fun q _ ↦ (variance_le_expectation_sq (hx q).aestronglyMeasurable).trans_eq
      (he q (fun x ↦ f x ^ 2))).trans_eq ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hμ : (∫ P, Y P ∂m) = r * ∫ x, f x ∂ν := by
    unfold Y
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun q _ ↦ (hx q).integrable one_le_two)]
    simp only [X,he _ f,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  refine (measure_mono ?_).trans ((meas_ge_le_variance_div_sq hy (mul_pos ht hr')).trans
    (ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right hv (sq_nonneg _)).trans_eq ?_)))
  · intro P h
    change t * r ≤ |Y P - ∫ P, Y P ∂m|
    rw [hμ]
    change t < |(∑ q, f (P q)) / r - ∫ x, f x ∂ν| at h
    simp only [Y,Finset.sum_apply,X]
    rw [mul_comm (r : ℝ),← div_mul_cancel₀ (∑ q, f (P q)) hr'.ne',
      ← sub_mul,abs_mul,abs_of_pos hr']
    exact mul_le_mul_of_nonneg_right h.le hr'.le
  field_simp

end ELU
