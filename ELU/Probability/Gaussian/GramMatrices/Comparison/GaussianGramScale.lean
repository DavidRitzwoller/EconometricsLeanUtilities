/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.GramMatrices.Comparison.GaussianGramRotation
public import ELU.Probability.Gaussian.Likelihood.VariancePath
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The first-order term for a two-sided product tail at independence
-/

@[expose] public section
open MeasureTheory Real Filter
open scoped Topology
namespace ELU

variable {d : ℕ} (w : Fin d → ℝ) (δ : ℝ) {a c : ℝ}

theorem gaussianGramTail_covariance (hp : 0 < a + c) (hm : 0 < a - c) :
    gaussianGramTail w δ a (c / a) = varianceProb (gramEvent w δ) (a + c) (a - c) := by
  have ha : 0 < a := by linarith
  have hc : |c / a| ≤ 1 := by
    rw [abs_div, abs_of_pos ha, div_le_iff₀ ha, abs_le]
    constructor <;> linarith
  rw [gaussianGramTail_eq_varianceProb w δ ha hc, mul_add, mul_sub, mul_one,
    mul_div_cancel₀ _ ha.ne']

theorem gaussianGramTail_independent (ha : 0 < a) :
    gaussianGramTail w δ a 0 = varianceProb (gramEvent w δ) a a := by
  simpa only [add_zero, sub_zero, mul_one] using
    gaussianGramTail_eq_varianceProb w δ ha (show |(0 : ℝ)| ≤ 1 by simp)

theorem gaussianGramTail_scale_deriv :
    deriv (fun x ↦ gaussianGramTail w δ x 0) 1 = scoreMean (gramEvent w δ) 1 1 1 1 := by
  have hh := hasDerivAt_varianceProb (U := fun x ↦ x) (V := fun x ↦ x) (x := 1)
    one_pos one_pos hasDerivAt_id' hasDerivAt_id' (measurableSet_gramEvent w δ)
  have he : (fun x ↦ gaussianGramTail w δ x 0) =ᶠ[𝓝 1]
      fun x ↦ varianceProb (gramEvent w δ) x x := by
    filter_upwards [lt_mem_nhds (one_pos : (0 : ℝ) < 1)] with x hx
    exact gaussianGramTail_independent w δ hx
  exact (hh.congr_of_eventuallyEq he).deriv

theorem gramEvent_score_symm (p q : ℝ) :
    scoreMean (gramEvent w δ) 1 1 p q = scoreMean (gramEvent w δ) 1 1 q p := by
  have hh := variancePath_deriv one_pos one_pos (measurableSet_gramEvent w δ) p q
  have he : (fun t ↦ varianceProb (gramEvent w δ) (variancePath 1 p t) (variancePath 1 q t)) =
      fun t ↦ varianceProb (gramEvent w δ) (variancePath 1 q t) (variancePath 1 p t) :=
    funext fun _ ↦ gramEvent_symm _ _ _ _
  rw [he] at hh
  exact hh.unique (variancePath_deriv one_pos one_pos (measurableSet_gramEvent w δ) q p)

/-- Adding the score with coordinates exchanged cancels the antisymmetric part. -/
theorem gramEvent_score_scale (p q : ℝ) :
    scoreMean (gramEvent w δ) 1 1 p q =
      (p + q) / 2 * deriv (fun x ↦ gaussianGramTail w δ x 0) 1 := by
  rw [gaussianGramTail_scale_deriv]
  have he (z : PairSample d) : varianceScore 1 1 p q z + varianceScore 1 1 q p z =
      (p + q) * varianceScore 1 1 1 1 z := by unfold varianceScore; ring
  have hi : scoreMean (gramEvent w δ) 1 1 p q + scoreMean (gramEvent w δ) 1 1 q p =
      (p + q) * scoreMean (gramEvent w δ) 1 1 1 1 := by
    unfold scoreMean
    rw [← integral_add (varianceScore_allMoments d one_pos one_pos p q).integrable.integrableOn
      (varianceScore_allMoments d one_pos one_pos q p).integrable.integrableOn,
      ← integral_const_mul]
    exact integral_congr_ae (.of_forall he)
  rw [← gramEvent_score_symm w δ p q] at hi
  linarith

theorem gaussianGramTail_scale_bound (hd : 1 ≤ d) :
    |deriv (fun x ↦ gaussianGramTail w δ x 0) 1| ≤ 32 * √d := by
  rw [gaussianGramTail_scale_deriv]
  simpa only [mul_one] using scoreMean_uniform (gramEvent w δ) hd one_pos one_pos
    (by norm_num : |(1 : ℝ) / 1| ≤ 1) (by norm_num : |(1 : ℝ) / 1| ≤ 1)

theorem gaussianGramTail_scale_rare {L : ℝ} (hL : 1 ≤ L) :
    |deriv (fun x ↦ gaussianGramTail w δ x 0) 1| ≤
      8 * quadraticLevel d L * (gaussianGramTail w δ 1 0 + exp (-L)) := by
  rw [gaussianGramTail_scale_deriv, gaussianGramTail_independent w δ one_pos]
  simpa only [mul_one] using scoreMean_bound (gramEvent w δ) one_pos one_pos
    (by norm_num : |(1 : ℝ) / 1| ≤ 1) (by norm_num : |(1 : ℝ) / 1| ≤ 1) hL

end ELU
