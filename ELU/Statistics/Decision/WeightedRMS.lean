/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.Centering
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted root mean squares of a finite vector

The weights in the definition are denominators. A common lower
bound gives stability in the ordinary root mean square norm.
-/

@[expose] public section
open Real Finset
namespace ELU

variable {m : ℕ} {q : Fin m → ℝ} {c : ℝ}

noncomputable def weightedRMS (q x : Fin m → ℝ) :=
  √(sampleMean fun i ↦ x i ^ 2 / q i)

theorem weightedRMS_norm (hq : ∀ i, 0 ≤ q i) (x : Fin m → ℝ) :
    weightedRMS q x =
      ‖(WithLp.toLp 2 (fun i ↦ x i / √(q i)) : EuclideanSpace ℝ (Fin m))‖ / √m := by
  rw [weightedRMS, sampleMean, Real.sqrt_div' _ (by positivity), EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (hq _)]

theorem weightedRMS_reverse (hq : ∀ i, 0 ≤ q i) (x y : Fin m → ℝ) :
    |weightedRMS q x - weightedRMS q y| ≤ weightedRMS q (fun i ↦ x i - y i) := by
  let f (z : Fin m → ℝ) : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦ z i / √(q i)
  have he : f (fun i ↦ x i - y i) = f x - f y := by
    ext i
    simp [f, sub_div]
  simp only [weightedRMS_norm hq, ← sub_div, abs_div, abs_of_nonneg (sqrt_nonneg m)]
  change |‖f x‖ - ‖f y‖| / √m ≤ ‖f (fun i ↦ x i - y i)‖ / √m
  rw [he]
  exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le _ _) (sqrt_nonneg _)

theorem weightedRMS_upper (hc : 0 < c) (hq : ∀ i, c ≤ q i) (x : Fin m → ℝ) :
    weightedRMS q x ≤ √((sampleMean fun i ↦ x i ^ 2) / c) := by
  unfold weightedRMS sampleMean
  apply sqrt_le_sqrt
  conv_rhs => rw [div_right_comm, sum_div]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun i _ ↦ div_le_div_of_nonneg_left (sq_nonneg _) hc (hq i)) (by positivity)

theorem weightedRMS_stable (hc : 0 < c) (hq : ∀ i, c ≤ q i) (x y : Fin m → ℝ) :
    |weightedRMS q x - weightedRMS q y| ≤ √((sampleMean fun i ↦ (x i - y i) ^ 2) / c) :=
  (weightedRMS_reverse (fun i ↦ hc.le.trans (hq i)) x y).trans (weightedRMS_upper hc hq _)

/-- Mean and centered spread relative to an arbitrary anchor. -/
theorem sampleMean_sq_sub (hm : 0 < m) (x : Fin m → ℝ) (a : ℝ) :
    (sampleMean fun i ↦ (x i - a) ^ 2) =
      (a - sampleMean x) ^ 2 + sampleMean (fun i ↦ center x i ^ 2) := by
  have he (i) : (x i - a) ^ 2 =
      (a - sampleMean x) ^ 2 + (center x i ^ 2 - 2 * (a - sampleMean x) * center x i) := by
    unfold center
    ring
  simp_rw [he]
  rw [sampleMean_add, sampleMean_const hm]
  congr 1
  simp only [sampleMean, sum_sub_distrib, ← mul_sum, sum_center, mul_zero, sub_zero]

theorem weightedRMS_lower (hm : 0 < m) (hq : ∀ i, 0 < q i ∧ q i ≤ 1)
    (x : Fin m → ℝ) (a : ℝ) :
    √((a - sampleMean x) ^ 2 + sampleMean (fun i ↦ center x i ^ 2)) ≤
      weightedRMS q (fun i ↦ x i - a) := by
  rw [← sampleMean_sq_sub hm, weightedRMS]
  apply sqrt_le_sqrt
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ ↦
    le_div_self (sq_nonneg _) (hq i).1 (hq i).2) (by positivity)

theorem sqrt_sq_add_transfer (x y a b : ℝ) (hb : 0 ≤ b) :
    √(x ^ 2 + a) ≤ √(y ^ 2 + b) + |x - y| + √(max 0 (a - b)) := by
  have hy : |y| ≤ √(y ^ 2 + b) := le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
  have h : x ^ 2 ≤ (|y| + |x - y|) ^ 2 := by
    rw [← sq_abs x]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [add_comm]
    simpa only [sub_zero] using abs_sub_le x y 0
  have he := sq_sqrt (by positivity : 0 ≤ y ^ 2 + b)
  have hf := sq_sqrt (le_max_left 0 (a - b))
  refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith only [h, he, hf, sq_abs y, le_max_right 0 (a - b),
    mul_le_mul_of_nonneg_right hy (abs_nonneg (x - y)),
    mul_nonneg (show 0 ≤ √(y ^ 2 + b) + |x - y| by positivity) (sqrt_nonneg (max 0 (a - b)))]

end ELU
