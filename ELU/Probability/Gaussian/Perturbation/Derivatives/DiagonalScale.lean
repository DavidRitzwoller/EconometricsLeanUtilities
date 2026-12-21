/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.Derivatives.DiagonalScore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scaling the diagonal covariance score

Separating out the largest relative variance change leaves two weighted
chi-squared statistics with coefficients bounded by one.
-/

@[expose] public section
open Real Finset
namespace ELU

variable {I : Type*} {u p a : I → ℝ} {M : ℝ}

theorem exists_unit_scale (hm : 0 ≤ M) (hp : ∀ i, |p i| ≤ M) :
    ∃ a : I → ℝ, (∀ i, |a i| ≤ 1) ∧ ∀ i, p i = M * a i := by
  rcases hm.eq_or_lt with h|h
  · subst M
    exact ⟨0, by simp, fun i ↦ by simpa using hp i⟩
  refine ⟨fun i ↦ p i / M, fun i ↦ ?_, fun i ↦ (mul_div_cancel₀ _ h.ne').symm⟩
  rw [abs_div, abs_of_pos h, div_le_iff₀ h, one_mul]
  exact hp i

variable [Fintype I]

theorem diagonalScore_scale (ha : ∀ i, p i / u i = M * a i) (x : I → ℝ) :
    diagonalScore u p x = M / 2 * diagonalChi u a x := by
  unfold diagonalScore diagonalChi
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm 2, ← div_div, ha]
  ring

theorem diagonalCurvature_scale (ha : ∀ i, p i / u i = M * a i) (x : I → ℝ) :
    diagonalCurvature u p x =
      -M ^ 2 * (diagonalChi u (fun i ↦ a i ^ 2) x + (∑ i, a i ^ 2) / 2) := by
  unfold diagonalCurvature diagonalChi
  rw [Finset.sum_div, ← sum_add_distrib, Finset.mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [ha]
  ring

theorem diagonalCurvature_abs (hb : ∀ i, |a i| ≤ 1) (ha : ∀ i, p i / u i = M * a i)
    (x : I → ℝ) :
    |diagonalCurvature u p x| ≤
      M ^ 2 * (|diagonalChi u (fun i ↦ a i ^ 2) x| + Fintype.card I / 2) := by
  rw [diagonalCurvature_scale ha, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_of_nonneg (by positivity : 0 ≤ (∑ i, a i ^ 2) / 2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simpa using (Finset.sum_le_sum (s := (univ : Finset I)) (fun i _ ↦
    show a i ^ 2 ≤ (1 : ℝ) by simpa using pow_le_pow_left₀ (abs_nonneg _) (hb i) 2))

end ELU
