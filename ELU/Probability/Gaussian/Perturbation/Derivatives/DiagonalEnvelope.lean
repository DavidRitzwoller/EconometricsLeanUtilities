/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.Derivatives.DiagonalScore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local domination for the derivative of a diagonal Gaussian density
-/

@[expose] public section
open MeasureTheory Real Finset
namespace ELU

/-- A neighborhood on which the log density ratio is bounded by a
constant and one eighth of the reference standardized square. -/
theorem varianceLogRatio_envelope {u v : ℝ} (hu : 0 < u) (hl : u / 2 ≤ v) (hr : v ≤ 4 * u / 3)
    (x : ℝ) : varianceLogRatio 1 u v (x ^ 2) ≤ 1 + (x ^ 2 / u - 1) / 8 := by
  have hv : 0 < v := by linarith
  have h1 : log u - log v ≤ 1 := by
    rw [← log_div hu.ne' hv.ne']
    refine (log_le_sub_one_of_pos (div_pos hu hv)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hv]
    linarith
  have h2 : u⁻¹ - v⁻¹ ≤ (1 / 4) / u := by
    field_simp
    linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg x)
  rw [show 1 / 4 / u * x ^ 2 = x ^ 2 / u / 4 by ring] at h3
  rw [varianceLogRatio, Nat.cast_one]
  linarith only [h1,h3]

theorem diagonalScore_term_envelope {u v : ℝ} (hu : 0 < u) (hl : u / 2 ≤ v) (p x : ℝ) :
    |p / (2 * v) * (x ^ 2 / v - 1)| ≤ (2 * |p| / u) * (x ^ 2 / u + 1) := by
  have hv : 0 < v := by linarith
  have h1 : |p / (2 * v)| ≤ |p| / u := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * v)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hu (by linarith)
  have h2 : x ^ 2 / v ≤ 2 * (x ^ 2 / u) := by
    have ht := div_le_div_of_nonneg_left (sq_nonneg x) (half_pos hu) hl
    exact ht.trans_eq (by ring)
  rw [abs_mul]
  have h3 : |x ^ 2 / v - 1| ≤ 2 * (x ^ 2 / u + 1) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / v), abs_one]
    linarith
  exact (mul_le_mul h1 h3 (abs_nonneg _) (by positivity)).trans_eq (by ring)

variable {I : Type*} [Fintype I] {u v : I → ℝ}

noncomputable def diagonalEnvelope (u p x : I → ℝ) : ℝ :=
  ∑ i, (2 * |p i| / u i) * (x i ^ 2 / u i + 1)

theorem diagonalEnvelope_moments (u p : I → ℝ) :
    AllMoments (diagonalNormal u) (diagonalEnvelope u p) := by
  unfold diagonalEnvelope
  refine allMoments_sum _ fun i _ ↦ ?_
  simp only [div_eq_inv_mul]
  exact ((((diagonal_coordinate_moments u i).pow 2).const_mul _).add
    (allMoments_const 1)).const_mul _

theorem diagonalScore_envelope (hu : ∀ i, 0 < u i) (hl : ∀ i, u i / 2 ≤ v i)
    (p x : I → ℝ) : |diagonalScore v p x| ≤ diagonalEnvelope u p x := by
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦
    diagonalScore_term_envelope (hu i) (hl i) (p i) (x i))

theorem diagonalLogRatio_envelope (hu : ∀ i, 0 < u i) (hl : ∀ i, u i / 2 ≤ v i)
    (hr : ∀ i, v i ≤ 4 * u i / 3) (x : I → ℝ) :
    exp (diagonalLogRatio u v x) ≤
      exp (Fintype.card I : ℝ) * exp ((|diagonalChi u 1 x| + |diagonalChi u 1 x|) / 16) := by
  rw [← exp_add, exp_le_exp]
  refine (sum_le_sum (s := univ) fun i _ ↦
    varianceLogRatio_envelope (hu i) (hl i) (hr i) (x i)).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← Finset.sum_div]
  have ht := le_abs_self (diagonalChi u 1 x)
  simp only [diagonalChi, Pi.one_apply, one_mul] at ht ⊢
  linarith only [ht]

end ELU
