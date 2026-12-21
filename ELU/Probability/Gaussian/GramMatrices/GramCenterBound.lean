/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.GramMatrices.WeightedGram
public import ELU.Algebra.Matrices.WeightBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Comparing the mean of a weighted Gram average to a reference scale

Cauchy–Schwarz bounds the ratio of the sum of the weights to their
Euclidean length. A correlation of order vL then gives a squared
relative shift of order d v² L at level √L.
-/

@[expose] public section
open Real
namespace ELU

variable {d : ℕ} (w : Fin d → ℝ) {ψ ρ v L K σ : ℝ}

/-- Cauchy–Schwarz bound before imposing a correlation rate. -/
theorem abs_gramCenter_le (ψ ρ : ℝ) :
    |gramCenter w ψ ρ| ≤
      |ψ| * |ρ| * (√(d : ℝ) * √(∑ j, w j ^ 2)) / d := by
  unfold gramCenter
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg d : 0 ≤ (d : ℝ)), abs_mul, abs_mul]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (abs_sum_le_sqrt_dim w) (by positivity)) (by positivity)

/-- Center divided by a reference scale times the square root of a
positive speed, retaining the relative weight length explicitly. -/
theorem gramCenter_relative_le (hv : 0 ≤ v) (hL : 0 < L) (hσ : 0 < σ)
    (hρ : |ρ| ≤ K * (v * L)) (ψ : ℝ) :
    |gramCenter w ψ ρ / (σ * √L)| ≤
      |ψ| * K * √((d : ℝ) * v ^ 2 * L) * ((√(∑ j, w j ^ 2) / d) / σ) := by
  rw [abs_div, abs_of_pos (by positivity : 0 < σ * √L)]
  refine (div_le_div_of_nonneg_right (abs_gramCenter_le w ψ ρ) (by positivity)).trans ?_
  calc
    _ ≤ |ψ| * (K * (v * L)) * (√(d : ℝ) * √(∑ j, w j ^ 2)) / d / (σ * √L) := by
      gcongr
    _ = _ := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ (d : ℝ) * v ^ 2),
        Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hv]
      have hs := Real.sqrt_pos.mpr hL
      rw [← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]
      ring_nf
      rw [Real.sq_sqrt hL.le]
      ring

end ELU
