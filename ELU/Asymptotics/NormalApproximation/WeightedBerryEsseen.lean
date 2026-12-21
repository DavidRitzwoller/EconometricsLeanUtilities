/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Literature.BerryEsseen.Theorem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Berry–Esseen for weighted independent variables

A common bound on standardized absolute third moments leaves a ratio of
the cubic and quadratic weight sums. Bound this ratio by the largest
absolute weight divided by the Euclidean length of the weight vector.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real Finset
namespace ELU

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    {X : Fin d → Ω → ℝ} {w : Fin d → ℝ} {v C R K : ℝ}

/-- Absolute third moments of weighted variables, summed before
normalizing by the cube of the total standard deviation. -/
theorem weighted_third_sum_le (hr : 0 ≤ R)
    (hw : 0 < ∑ j, w j ^ 2) (hk : ∀ j, |w j / √(∑ k, w k ^ 2)| ≤ K)
    (h3 : ∀ j, (∫ ω, |X j ω| ^ 3 ∂μ) ≤ R * (√v) ^ 3) :
    (∑ j, ∫ ω, |w j * X j ω| ^ 3 ∂μ) ≤
      R * K * (√((∑ j, w j ^ 2) * v)) ^ 3 := by
  let W := ∑ j, w j ^ 2
  have hs : 0 < √W := sqrt_pos.mpr hw
  calc
    _ ≤ ∑ j, w j ^ 2 * (K * √W * (R * (√v) ^ 3)) := by
      refine sum_le_sum fun j _ ↦ ?_
      simp only [abs_mul, mul_pow, integral_const_mul]
      refine (mul_le_mul_of_nonneg_left (h3 j) (by positivity : 0 ≤ |w j| ^ 3)).trans ?_
      have hj := hk j
      rw [abs_div, abs_of_pos hs, div_le_iff₀ hs] at hj
      rw [pow_succ |w j| 2, sq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hj (by positivity)) (sq_nonneg _)
    _ = _ := by
      rw [← sum_mul, Real.sqrt_mul hw.le]
      change W * _ = R * K * (√W * √v) ^ 3
      rw [mul_pow, pow_succ (√W) 2, sq_sqrt hw.le]
      ring

/-- No identical-distribution premise is needed. The second moments
are common before multiplication by the deterministic weights. -/
theorem BerryEsseen.weighted (hB : BerryEsseen.{u} C) (hc : 0 ≤ C)
    (hi : iIndepFun X μ) (h : ∀ j, MemLp (X j) 3 μ)
    (hm : ∀ j, (∫ ω, X j ω ∂μ) = 0)
    (hv : 0 < v) (h2 : ∀ j, (∫ ω, X j ω ^ 2 ∂μ) = v)
    (hr : 0 ≤ R) (h3 : ∀ j, (∫ ω, |X j ω| ^ 3 ∂μ) ≤ R * (√v) ^ 3)
    (hw : 0 < ∑ j, w j ^ 2) (hk : ∀ j, |w j / √(∑ k, w k ^ 2)| ≤ K)
    (x : ℝ) :
    |cdf (μ.map (fun ω ↦ (∑ j, w j * X j ω) / √((∑ j, w j ^ 2) * v))) x -
      cdf (gaussianReal 0 1) x| ≤ C * (R * K) := by
  have := hi.isProbabilityMeasure
  let Y (j : Fin d) (ω : Ω) := w j * X j ω
  have hy : iIndepFun Y μ := hi.comp (fun j z ↦ w j * z) (by fun_prop)
  have h0 (j : Fin d) : (∫ ω, Y j ω ∂μ) = 0 := by
    simp only [Y, integral_const_mul, hm, mul_zero]
  have he : (∑ j, ∫ ω, Y j ω ^ 2 ∂μ) = (∑ j, w j ^ 2) * v := by
    simp only [Y, mul_pow, integral_const_mul, h2, ← sum_mul]
  have hp := mul_pos hw hv
  have ht := hB μ Y hy (fun j ↦ (h j).const_mul _) h0 (he.symm ▸ hp) x
  rw [he] at ht
  refine ht.trans ((div_le_iff₀ (by positivity)).mpr ?_)
  rw [mul_assoc C]
  exact mul_le_mul_of_nonneg_left (weighted_third_sum_le hr hw hk h3) hc

end ELU
