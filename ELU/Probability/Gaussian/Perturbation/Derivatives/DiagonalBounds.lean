/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.Derivatives.DiagonalScale
public import ELU.Probability.Gaussian.Perturbation.Derivatives.DiagonalEvent
public import ELU.Probability.Moments.QuadraticEventMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounds on diagonal Gaussian likelihood derivatives

The free level controls the contribution outside the event cutoff.
Choosing its exponential tail below the event envelope bounds each
derivative by the envelope times the indicated power of the level.
-/

@[expose] public section
open MeasureTheory Real
namespace ELU

variable {I : Type*} [Fintype I] {u p : I → ℝ} {M L : ℝ}

theorem diagonalMean_bound (A : Set (I → ℝ)) (hu : ∀ i, 0 < u i)
    (hm : 0 ≤ M) (hp : ∀ i, |p i / u i| ≤ M) (hL : 1 ≤ L) :
    |diagonalMean A u p| ≤
      4 * M * quadraticLevel (Fintype.card I) L * (diagonalProb A u + exp (-L)) := by
  obtain ⟨a,hb,ha⟩ := exists_unit_scale (p := fun i ↦ p i / u i) hm hp
  have hh := (diagonalChi_control hu hb).event_first hL A
  unfold diagonalMean diagonalProb
  simp_rw [diagonalScore_scale ha]
  rw [integral_const_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ M / 2)]
  exact (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans hh)
    (by positivity : 0 ≤ M / 2)).trans (le_of_eq (by ring))

theorem diagonalCurvature_integral (A : Set (I → ℝ)) (hu : ∀ i, 0 < u i)
    (hm : 0 ≤ M) (hp : ∀ i, |p i / u i| ≤ M) (hL : 1 ≤ L) :
    |∫ x in A, diagonalCurvature u p x ∂diagonalNormal u| ≤
      9 * M ^ 2 * quadraticLevel (Fintype.card I) L ^ 2 *
        (diagonalProb A u + exp (-L)) := by
  obtain ⟨a,hb,ha⟩ := exists_unit_scale (p := fun i ↦ p i / u i) hm hp
  have hx := diagonalChi_control hu (a := fun i ↦ a i ^ 2) (fun i ↦ by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hb i) 2)
  let d := Fintype.card I
  let r := quadraticLevel d L
  have hd : d ≤ r ^ 2 := (le_mul_of_one_le_right (Nat.cast_nonneg _) hL).trans
    (quadraticLevel_sq d (by linarith)).1
  have hl : 1 ≤ r := hL.trans (le_add_of_nonneg_left (sqrt_nonneg _))
  have hh : 8 * r ≤ 8 * r ^ 2 := by nlinarith
  have hi := hx.allMoments.integrable.abs.integrableOn (s := A)
  have hk := integrable_const (μ := (diagonalNormal u).restrict A) ((d : ℝ) / 2)
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (.of_forall fun _ ↦ abs_nonneg _) ((hi.add hk).const_mul (M ^ 2))
    (.of_forall fun x ↦ diagonalCurvature_abs hb ha x)).trans ?_)
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add hi hk, setIntegral_const, smul_eq_mul]
  have he : (diagonalNormal u).real A ≤ diagonalProb A u + exp (-L) :=
    le_add_of_nonneg_right (exp_pos _).le
  have hc := mul_le_mul he (show (d : ℝ) / 2 ≤ r ^ 2 by linarith [Nat.cast_nonneg (α := ℝ) d])
    (by positivity) (measureReal_nonneg.trans he)
  have ht := (hx.event_first hL A).trans (mul_le_mul_of_nonneg_right hh
    (measureReal_nonneg.trans he))
  exact (mul_le_mul_of_nonneg_left (add_le_add ht hc) (sq_nonneg M)).trans
    (le_of_eq (by unfold r d diagonalProb; ring))

theorem diagonalSecond_bound (A : Set (I → ℝ)) (hu : ∀ i, 0 < u i)
    (hm : 0 ≤ M) (hp : ∀ i, |p i / u i| ≤ M) (hL : 1 ≤ L) :
    |diagonalSecond A u p| ≤
      41 * M ^ 2 * quadraticLevel (Fintype.card I) L ^ 2 *
        (diagonalProb A u + exp (-L)) := by
  obtain ⟨a,hb,ha⟩ := exists_unit_scale (p := fun i ↦ p i / u i) hm hp
  have hh := (diagonalChi_control hu hb).event_second hL A
  have hi := ((diagonalScore_moments u p).pow 2).integrable.integrableOn (s := A)
  have hj := (diagonalCurvature_moments u p).integrable.integrableOn (s := A)
  unfold diagonalSecond
  rw [integral_add hi hj]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (integral_nonneg (fun x ↦ sq_nonneg (diagonalScore u p x)))]
  simp_rw [diagonalScore_scale ha, mul_pow]
  rw [integral_const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hh (sq_nonneg (M / 2)))
    (diagonalCurvature_integral A hu hm hp hL)).trans ?_
  exact le_of_eq (by unfold diagonalProb; ring)

end ELU
