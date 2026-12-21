/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Moments.AllMoments
public import Mathlib.Probability.Moments.Variance
import ELU.Probability.Gaussian.Perturbation.Derivatives.DiagonalScore
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Fourth moments of sums of independent centered variables
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset
namespace ELU
variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y : Ω → ℝ} {K : ℝ}

theorem fourth_add_independent (hx : AllMoments μ X) (hy : AllMoments μ Y)
    (hi : IndepFun X Y μ) (hm : μ[X] = 0) (hn : μ[Y] = 0) :
    (∫ ω, (X ω + Y ω) ^ 4 ∂μ) =
      (∫ ω, X ω ^ 4 ∂μ) + 6 * (Var[X; μ] * Var[Y; μ]) + ∫ ω, Y ω ^ 4 ∂μ := by
  have hxy (a b : ℕ) : (∫ ω, X ω ^ a * Y ω ^ b ∂μ) =
      (∫ ω, X ω ^ a ∂μ) * (∫ ω, Y ω ^ b ∂μ) :=
    hi.integral_fun_comp_mul_comp (f := fun x ↦ x ^ a) (g := fun y ↦ y ^ b)
      hx.integrable.aemeasurable hy.integrable.aemeasurable (by fun_prop) (by fun_prop)
  have hp (a b : ℕ) (c : ℝ) := ((hx.pow a).mul (hy.pow b)).const_mul c
  have he (x y : ℝ) : (x + y) ^ 4 =
      x ^ 4 + (4 * (x ^ 3 * y ^ 1) + (6 * (x ^ 2 * y ^ 2) +
        (4 * (x ^ 1 * y ^ 3) + y ^ 4))) := by ring
  simp_rw [he]
  rw [integral_add (hx.pow 4).integrable
      ((hp 3 1 4).add ((hp 2 2 6).add ((hp 1 3 4).add (hy.pow 4)))).integrable,
    integral_add (hp 3 1 4).integrable ((hp 2 2 6).add ((hp 1 3 4).add (hy.pow 4))).integrable,
    integral_add (hp 2 2 6).integrable ((hp 1 3 4).add (hy.pow 4)).integrable,
    integral_add (hp 1 3 4).integrable (hy.pow 4).integrable, integral_const_mul,
    integral_const_mul, integral_const_mul, hxy, hxy, hxy,
    variance_eq_sub (hx 2 (by simp)), variance_eq_sub (hy 2 (by simp))]
  simp only [pow_one, hm, hn, Pi.pow_apply]
  ring

/-- A common upper bound of at least three on standardized fourth moments
passes to a finite independent sum. There is no division by a variance. -/
theorem independent_sum_fourth {Z : I → Ω → ℝ} (hi : iIndepFun Z μ)
    (hz : ∀ i, AllMoments μ (Z i)) (hm : ∀ i, μ[Z i] = 0) (hk : 3 ≤ K)
    (hb : ∀ i, (∫ ω, Z i ω ^ 4 ∂μ) ≤ K * Var[Z i; μ] ^ 2) (s : Finset I) :
    (∫ ω, (∑ i ∈ s, Z i ω) ^ 4 ∂μ) ≤ K * Var[fun ω ↦ ∑ i ∈ s, Z i ω; μ] ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      integral_zero]
    exact mul_nonneg (by linarith) (sq_nonneg _)
  | @insert i s hn ih =>
    let W := fun ω ↦ ∑ j ∈ s, Z j ω
    have hw : AllMoments μ W := allMoments_sum s fun j _ ↦ hz j
    have he : μ[W] = 0 := by
      unfold W
      rw [integral_finsetSum _ (fun j _ ↦ (hz j).integrable)]
      simp [hm]
    have hh : IndepFun (Z i) W μ := by
      have ht := hi.indepFun_finsetSum_of_notMem₀ (fun j ↦ (hz j).integrable.aemeasurable) hn
      simpa only [W, ← Finset.sum_apply] using ht.symm
    simp only [sum_insert hn]
    rw [fourth_add_independent (hz i) hw hh (hm i) he,
      hh.variance_fun_add (hz i 2 (by simp)) (hw 2 (by simp))]
    have hpos := mul_nonneg (variance_nonneg (Z i) μ) (variance_nonneg W μ)
    change (∫ ω, W ω ^ 4 ∂μ) ≤ K * Var[W; μ] ^ 2 at ih
    nlinarith only [hb i, ih, mul_le_mul_of_nonneg_right hk hpos]

end ELU
