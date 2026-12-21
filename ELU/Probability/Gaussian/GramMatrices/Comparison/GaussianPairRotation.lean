/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.GramMatrices.GaussianGramLaw
public import ELU.Probability.Gaussian.Likelihood.GaussianVarianceSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sum and difference coordinates for a Gaussian product
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real
namespace ELU

variable {u v a r k : ℝ}

theorem normalPair_gaussianPair (hu : 0 ≤ u) (hv : 0 ≤ v) :
    GaussianPair (normalPair u v) Prod.fst Prod.snd u v 0 := by
  have hg : HasGaussianLaw (fun z : ℝ × ℝ ↦ (z.1, z.2)) (normalPair u v) :=
    IsGaussian.hasGaussianLaw_id
  have h₁ : IdentDistrib Prod.fst id (normalPair u v) (zeroNormal u) :=
    measurePreserving_fst.hasLaw.identDistrib HasLaw.id
  have h₂ : IdentDistrib Prod.snd id (normalPair u v) (zeroNormal v) :=
    measurePreserving_snd.hasLaw.identDistrib HasLaw.id
  have hi : IndepFun Prod.fst Prod.snd (normalPair u v) :=
    indepFun_prod measurable_id measurable_id
  exact ⟨hg, h₁.integral_eq.trans integral_id_gaussianReal,
    h₂.integral_eq.trans integral_id_gaussianReal,
    h₁.variance_eq.trans (by simp [zeroNormal, variance_id_gaussianReal, hu]),
    h₂.variance_eq.trans (by simp [zeroNormal, variance_id_gaussianReal, hv]),
    hi.covariance_eq_zero hg.fst.memLp_two hg.snd.memLp_two⟩

/-- The same orthogonal rotation applies at every pair of variances. -/
theorem normalPair_rotate (hu : 0 ≤ u) (hv : 0 ≤ v) (hk : k ^ 2 = 1 / 2) :
    GaussianPair (normalPair u v) (fun z ↦ k * z.1 + k * z.2)
      (fun z ↦ k * z.1 + -k * z.2) ((u + v) / 2) ((u + v) / 2) ((u - v) / 2) := by
  have h := normalPair_gaussianPair hu hv
  have hx := h.gaussian.fst.memLp_two
  have hy := h.gaussian.snd.memLp_two
  let X (z : ℝ × ℝ) := k * z.1 + k * z.2
  let Y (z : ℝ × ℝ) := k * z.1 + -k * z.2
  have hm (b : ℝ) : (∫ z, k * z.1 + b * z.2 ∂normalPair u v) = 0 := by
    rw [integral_add ((hx.const_mul k).integrable one_le_two)
      ((hy.const_mul b).integrable one_le_two), integral_const_mul, integral_const_mul,
      h.mean_left, h.mean_right, mul_zero, mul_zero, add_zero]
  have hvx : Var[X; normalPair u v] = (u + v) / 2 := by
    unfold X
    rw [variance_linear_pair hx hy, h.var_left, h.var_right, h.cov, hk]
    ring
  have hvy : Var[Y; normalPair u v] = (u + v) / 2 := by
    unfold Y
    rw [variance_linear_pair hx hy, h.var_left, h.var_right, h.cov, neg_sq, hk]
    ring
  refine ⟨?_, hm k, hm (-k), hvx, hvy, ?_⟩
  · let A := ContinuousLinearMap.fst ℝ ℝ ℝ
    let B := ContinuousLinearMap.snd ℝ ℝ ℝ
    exact h.gaussian.map ((k • A + k • B).prod (k • A + -k • B))
  have ix : MemLp X 2 (normalPair u v) := (hx.const_mul k).add (hy.const_mul k)
  have iy : MemLp Y 2 (normalPair u v) := (hx.const_mul k).add (hy.const_mul (-k))
  have he := variance_fun_add ix iy
  have heq : (fun z ↦ X z + Y z) = fun z ↦ 2 * k * z.1 := by
    funext z; unfold X Y; ring
  rw [heq, variance_const_mul, h.var_left, hvx, hvy, mul_pow, hk] at he
  change cov[X,Y; normalPair u v] = _
  linarith

theorem normalPair_difference_law (ha : 0 < a) (hr : |r| ≤ 1) :
    IdentDistrib (fun z : ℝ × ℝ ↦ (z.1 ^ 2 - z.2 ^ 2) / 2)
      (fun z ↦ a * gaussianProduct r z) (normalPair (a * (1+r)) (a * (1-r))) standardPair := by
  let k := √(1/2 : ℝ)
  have hk : k ^ 2 = 1/2 := Real.sq_sqrt (by norm_num)
  have hu := mul_nonneg ha.le (show 0 ≤ 1 + r by linarith [(abs_le.mp hr).1])
  have hv := mul_nonneg ha.le (sub_nonneg.mpr (abs_le.mp hr).2)
  have h := normalPair_rotate hu hv hk
  rw [show (a * (1 + r) + a * (1 - r)) / 2 = a by ring,
    show (a * (1 + r) - a * (1 - r)) / 2 = a * r by ring] at h
  have he := h.raw_product
  have hh : (fun z : ℝ × ℝ ↦ (k * z.1 + k * z.2) * (k * z.1 + -k * z.2)) =
      fun z ↦ (z.1 ^ 2 - z.2 ^ 2) / 2 := by
    funext z
    calc
      _ = k ^ 2 * (z.1 ^ 2 - z.2 ^ 2) := by ring
      _ = _ := by rw [hk]; ring
  simpa only [hh, Real.sqrt_mul_self ha.le, mul_div_cancel_left₀ _ ha.ne'] using he

end ELU
