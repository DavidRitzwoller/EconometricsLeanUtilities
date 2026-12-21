/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.Projections.ProjectedCovariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projected covariance entries and the resulting pair parameters
-/

@[expose] public section
open Finset Matrix Real
open scoped Matrix
namespace ELU

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    {N L C r R a b u v Q : ℝ}

/-- Deterministic estimate for the two linear and one quadratic corrections.
N is the squared regressor length and Q its covariance quadratic form. -/
theorem projection_terms_le (hL : 0 < L) (hN : L ≤ N) (hC : 0 ≤ C)
    (hQ : |Q| ≤ C * N) (ha : |a| ≤ r) (hb : |b| ≤ r) (hu : |u| ≤ R) (hv : |v| ≤ R) :
    |-(a * v + u * b) / N + Q / N ^ 2 * a * b| ≤ (2 * r * R + C * r ^ 2) / L := by
  have hp := hL.trans_le hN
  have hr := (abs_nonneg _).trans ha
  have hR := (abs_nonneg _).trans hu
  have hc : |a * v + u * b| ≤ 2 * r * R := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, show 2 * r * R = r * R + R * r by ring]
    gcongr
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_neg, abs_of_pos hp, abs_mul, abs_mul, abs_div,
    abs_of_pos (sq_pos_of_pos hp)]
  calc
    _ ≤ 2 * r * R / N + C * N / N ^ 2 * r * r := by gcongr
    _ = (2 * r * R + C * r ^ 2) / N := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hL hN

/-- A common coordinate bound for the regressor and its covariance image
controls each affected entry of the covariance. -/
theorem residual_congruence_bound (ha : A.IsHermitian) (hz : ∀ i, ∑ j, A i j = 0)
    (hL : 0 < L) (hN : L ≤ ∑ i, x i ^ 2) (hC : 0 ≤ C)
    (hQ : |x ⬝ᵥ (A *ᵥ x)| ≤ C * (∑ i, x i ^ 2)) {i k : Fin n}
    (hi : |x i| ≤ r) (hk : |x k| ≤ r) (hui : |(A *ᵥ x) i| ≤ R)
    (huk : |(A *ᵥ x) k| ≤ R) :
    let P := Matrix.of (residualWeight x)
    |(P * A * Pᵀ) i k - A i k| ≤ (2 * r * R + C * r ^ 2) / L := by
  dsimp only
  rw [residual_congruence_sub ha hz]
  exact projection_terms_le hL hN hC hQ hi hk hui huk

/-- Two near-unit diagonal entries have geometric mean in the same interval. -/
theorem geometric_mean_close {δ : ℝ} (hd : δ ≤ 1 / 2) (ha : |a - 1| ≤ δ) (hb : |b - 1| ≤ δ) :
    |√(a * b) - 1| ≤ δ := by
  obtain ⟨hal, hau⟩ := abs_le.mp ha
  obtain ⟨hbl, hbu⟩ := abs_le.mp hb
  have hp : 0 ≤ 1 - δ := by linarith
  have hl : 1 - δ ≤ √(a * b) := Real.le_sqrt_of_sq_le (by
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) hp (by linarith))
  have hu : √(a * b) ≤ 1 + δ := Real.sqrt_le_iff.mpr ⟨by linarith, by
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Simultaneous scale and correlation bound for a near-identity pair. -/
theorem pair_parameters_close {δ : ℝ} (hd : δ ≤ 1 / 2) (ha : |a - 1| ≤ δ)
    (hb : |b - 1| ≤ δ) (hu : |u| ≤ δ) :
    |√(a * b) - 1| + |u / √(a * b)| ≤ 3 * δ := by
  have hs := geometric_mean_close hd ha hb
  have hl : 1 / 2 ≤ √(a * b) := by linarith [(abs_le.mp hs).1]
  rw [abs_div, abs_of_nonneg (sqrt_nonneg _)]
  have he := div_le_div₀ ((abs_nonneg _).trans hu) hu (by norm_num : (0 : ℝ) < 1 / 2) hl
  linarith

end ELU
