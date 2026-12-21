/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Likelihood.VarianceIncrease
public import ELU.Probability.Gaussian.Likelihood.DiagonalGaussian
public import ELU.Literature.Pinsker.Theorem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Small increases in independent normal variances

The reference variances need not be equal. The sharp elementary
quadratic majorant applies when each variance increases.
-/

@[expose] public section
open MeasureTheory Real Finset
namespace ELU

variable {I : Type*} [Fintype I] {u v : I → ℝ}

theorem diagonalLogRatio_mean_general (hv : ∀ i, 0 < v i) (hu : ∀ i, 0 < u i) :
    (∫ x, diagonalLogRatio v u x ∂diagonalNormal u) =
      (∑ i, (u i / v i - 1 - log (u i / v i))) / 2 := by
  classical
  have hp (i : I) := (hu i).le
  unfold diagonalLogRatio
  rw [integral_finsetSum _ (fun i _ ↦ diagonalNormal_terms_integrable v hp i), sum_div]
  refine sum_congr rfl fun i _ ↦ ?_
  have hi := (gaussianVector_diagonal hp).joint.eval i
  have hs : Integrable (fun x ↦ x i ^ 2) (diagonalNormal u) := hi.memLp_two.integrable_sq
  simp only [varianceLogRatio, Nat.cast_one, one_mul]
  rw [integral_div, integral_add (integrable_const _) (hs.const_mul _), integral_const,
    probReal_univ, one_smul, integral_const_mul, diagonalNormal_second hp,
    Real.log_div (hu i).ne' (hv i).ne']
  have hv' := hv i
  have hu' := hu i
  field_simp
  ring

theorem variance_increase_event (hv : ∀ i, 0 < v i) (hu : ∀ i, v i ≤ u i)
    {A : Set (I → ℝ)} (ha : MeasurableSet A) :
    |(diagonalNormal u).real A - (diagonalNormal v).real A| ≤
      √((∑ i, (u i / v i - 1) ^ 2) / 8) := by
  have hp (i : I) : 0 < u i := (hv i).trans_le (hu i)
  have ht := pinsker_exponential (I → ℝ) (diagonalNormal v) (diagonalNormal u) _
    (measurable_diagonalLogRatio _ _) (diagonalLogRatio_integrable _ (fun i ↦ (hp i).le))
    (diagonalNormal_change hv hp) A ha
  rw [diagonalLogRatio_mean_general hv hp] at ht
  refine ht.trans (Real.sqrt_le_sqrt ?_)
  have hd : ∑ i, (u i / v i - 1 - log (u i / v i)) ≤ ∑ i, (u i / v i - 1) ^ 2 / 2 := by
    refine sum_le_sum fun i _ ↦ ?_
    have h := log_gap_nonneg_increase (sub_nonneg.mpr ((one_le_div (hv i)).mpr (hu i)))
    rwa [add_comm (1 : ℝ), sub_add_cancel] at h
  rw [← sum_div] at hd
  linarith

theorem diffuse_variance_event [Nonempty I] {a b : ℝ} (hb : 0 < b) (ha : b ≤ a)
    (hd : a / b - 1 ≤ 2 / (Fintype.card I : ℝ) ^ 2)
    {A : Set (I → ℝ)} (hm : MeasurableSet A) :
    |(diagonalNormal (fun _ : I ↦ a)).real A - (diagonalNormal (fun _ : I ↦ b)).real A| ≤
      √(1 / (Fintype.card I : ℝ) ^ 3) := by
  refine (variance_increase_event (fun _ ↦ hb) (fun _ ↦ ha) hm).trans (sqrt_le_sqrt ?_)
  have hp : (0 : ℝ) < Fintype.card I := by positivity
  have hl := sub_nonneg.mpr ((one_le_div hb).mpr ha)
  rw [sum_const, card_univ, nsmul_eq_mul]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hl hd 2) hp.le) (by norm_num : (0 : ℝ) ≤ 8)).trans ?_
  field_simp
  norm_num

end ELU
