/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.QuadraticForms.DispersionShortfall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing block means and empirical dispersions

The loss combines a squared mean error with a one-sided shortfall
of the empirical variance. Both allow a change of the reference value.
-/

@[expose] public section
open Finset
namespace ELU
variable {m : ℕ}

theorem sampleMean_mono {x y : Fin m → ℝ} (h : ∀ i, x i ≤ y i) :
    sampleMean x ≤ sampleMean y :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ ↦ h i) (by positivity)

theorem sampleMean_sub (x y : Fin m → ℝ) :
    sampleMean (fun i ↦ x i - y i) = sampleMean x - sampleMean y := by
  simp only [sampleMean, sum_sub_distrib, sub_div]

theorem sampleMean_const_mul (c : ℝ) (x : Fin m → ℝ) :
    sampleMean (fun i ↦ c * x i) = c * sampleMean x := by
  simp only [sampleMean, ← mul_sum, mul_div_assoc]

theorem sampleMean_sq_le (hm : 0 < m) (x : Fin m → ℝ) :
    sampleMean x ^ 2 ≤ sampleMean fun i ↦ x i ^ 2 := by
  have he := sampleMean_sq_sub hm x 0
  simp only [sub_zero, zero_sub, neg_sq] at he
  exact (le_add_of_nonneg_right (sampleSpread_nonneg x)).trans_eq he.symm

/-- Stability of the optimal constant fit under squared error. -/
theorem sampleSpread_change (hm : 0 < m) (x y : Fin m → ℝ) :
    sampleSpread y ≤ 2 * sampleSpread x + 2 * sampleMean (fun i ↦ (x i - y i) ^ 2) := by
  have he := sampleMean_sq_sub hm y (sampleMean x)
  have ht : sampleMean (fun i ↦ (y i - sampleMean x) ^ 2) ≤
      sampleMean (fun i ↦ 2 * center x i ^ 2 + 2 * (x i - y i) ^ 2) := by
    apply sampleMean_mono
    intro i
    unfold center
    nlinarith only [sq_nonneg (x i - sampleMean x + (x i - y i))]
  rw [sampleMean_add, sampleMean_const_mul, sampleMean_const_mul, he] at ht
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans ht

noncomputable def blockLoss (x : Fin m → ℝ) (t v : ℝ) : ℝ :=
  (sampleMean x - t) ^ 2 + max 0 (v / 8 - sampleSpread x)

theorem blockLoss_nonneg (x : Fin m → ℝ) (t v : ℝ) : 0 ≤ blockLoss x t v :=
  add_nonneg (sq_nonneg _) (le_max_left _ _)

/-- Transfer a block variance lower bound, a block mean bound, and
squared errors for the observations, mean and variance. -/
theorem blockLoss_compare (hm : 0 < m) (x y : Fin m → ℝ) (t u : ℝ) {v w e : ℝ}
    (he : 0 ≤ e) (hv : v ≤ 2 * w + 2 * e) :
    blockLoss x t v ≤
      4 * (sampleMean (fun i ↦ (x i - y i) ^ 2) + (t - u) ^ 2 + e +
        (sampleMean y - u) ^ 2 + max 0 (w / 2 - sampleSpread y)) := by
  let r := sampleMean (fun i ↦ (x i - y i) ^ 2)
  have hr : (sampleMean x - sampleMean y) ^ 2 ≤ r := by
    rw [← sampleMean_sub]
    exact sampleMean_sq_le hm _
  have hr0 := (sq_nonneg _).trans hr
  have ha : (sampleMean x - t) ^ 2 ≤
      3 * (r + (t - u) ^ 2 + (sampleMean y - u) ^ 2) := by
    nlinarith only [hr, sq_nonneg (sampleMean x - sampleMean y - (sampleMean y - u)),
      sq_nonneg (sampleMean x - sampleMean y - (u - t)),
      sq_nonneg (sampleMean y - u - (u - t))]
  have hb : max 0 (v / 8 - sampleSpread x) ≤ r + e / 4 +
      max 0 (w / 2 - sampleSpread y) / 2 := by
    refine max_le (by positivity) ?_
    have hc : sampleSpread y ≤ 2 * sampleSpread x + 2 * r := sampleSpread_change hm x y
    linarith only [hc, hv, le_max_right 0 (w / 2 - sampleSpread y)]
  unfold blockLoss
  change _ ≤ 4 * (r + (t - u) ^ 2 + e + (sampleMean y - u) ^ 2 + _)
  linarith only [hr0, he, ha, hb, sq_nonneg (t - u), sq_nonneg (sampleMean y - u),
    le_max_left 0 (w / 2 - sampleSpread y)]

end ELU
