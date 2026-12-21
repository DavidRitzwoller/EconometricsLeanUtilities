/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Moments.QuadraticEventMoment
public import ELU.Asymptotics.ModerateDeviations.CubicCgf
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-sided exponential bound for a weighted sum
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real Finset Filter
namespace ELU

variable {Ω J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
  {d : ℕ} {L : ℝ}

theorem LocalQuadraticMGF.level_tail [IsProbabilityMeasure μ] (h : LocalQuadraticMGF μ X d)
    (hl : 0 < L) :
    μ.real {ω | 8 * quadraticLevel d L < |X ω|} ≤ 2 * exp (-L) := by
  let t := L / (4 * quadraticLevel d L)
  obtain ⟨hi,he⟩ := h.shifted_exp hl Set.univ
  rw [setIntegral_univ] at he
  have ht : 0 < t := (quadraticLevel_tilt d hl).1
  have hu := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ ↦ (exp_pos _).le) hi 1
  rw [one_mul] at hu
  refine le_trans (measureReal_mono ?_) (hu.trans he)
  intro ω hω
  change 8 * quadraticLevel d L < |X ω| at hω
  change 1 ≤ exp (t * |X ω| - 2 * L)
  apply Real.one_le_exp_iff.mpr
  have hq := quadraticLevel_pos d hl
  have h0 : t * (8 * quadraticLevel d L) = 2 * L := by
    unfold t
    field_simp
    ring
  exact sub_nonneg.mpr (h0.symm.le.trans (mul_le_mul_of_nonneg_left hω.le ht.le))

/-- Pass from coordinatewise cubic expansions to a quadratic moment
bound on a fixed interval. Weights have absolute value at most one half. -/
theorem localQuadraticMGF_weighted [Fintype J] {Z : J → Ω → ℝ}
    (hz : iIndepFun Z μ) (hm : ∀ j, AEMeasurable (Z j) μ)
    (h : ∀ j, CubicCgf μ (Z j) (1 / 4) 56)
    {w : J → ℝ} (hw : ∀ j, |w j| ≤ 1 / 2) :
    LocalQuadraticMGF μ (fun ω ↦ ∑ j, w j * Z j ω) (Fintype.card J) := by
  have := hz.isProbabilityMeasure
  let Y := fun j ω ↦ w j * Z j ω
  have hy : iIndepFun Y μ := hz.comp (fun j z ↦ w j * z) (by fun_prop)
  have hym (j : J) : AEMeasurable (Y j) μ := (hm j).const_mul _
  intro t ht
  have hu (j : J) : |w j * t| ≤ 1 / 4 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((hw j).trans (by norm_num))).trans ht
  have hi (j : J) : Integrable (fun ω ↦ exp (t * Y j ω)) μ := by
    rw [← mgf_pos_iff]
    unfold Y
    rw [mgf_const_mul]
    exact mgf_pos (h j _ (hu j)).1
  have he : (fun ω ↦ ∑ j, w j * Z j ω) = ∑ j, Y j := by
    ext ω
    simp only [Finset.sum_apply, Y]
  have hp : 0 < mgf (∑ j, Y j) μ t := by
    rw [hy.mgf_sum₀ hym]
    exact prod_pos fun j _ ↦ mgf_pos (hi j)
  rw [he]
  refine ⟨mgf_pos_iff.mp hp,(log_le_iff_le_exp hp).mp ?_⟩
  change cgf (∑ j, Y j) μ t ≤ _
  rw [hy.cgf_sum₀ hym (fun j _ ↦ hi j)]
  calc
    _ ≤ ∑ _ : J, 4 * t ^ 2 := by
      refine sum_le_sum fun j _ ↦ ?_
      unfold Y
      rw [cgf, mgf_const_mul]
      have h1 := (abs_le.mp (h j _ (hu j)).2).2
      have h2 := mul_le_mul_of_nonneg_left (hu j) (sq_nonneg |w j * t|)
      rw [← pow_succ, sq_abs] at h2
      have h3 := pow_le_pow_left₀ (abs_nonneg _) (hw j) 2
      rw [sq_abs] at h3
      have h4 : (w j * t) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 * t ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      unfold cgf at h1
      linarith [sq_nonneg t]
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

end ELU
