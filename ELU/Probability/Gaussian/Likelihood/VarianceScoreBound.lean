/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Likelihood.VarianceEvent
public import ELU.Probability.Moments.QuadraticEventMoment
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounds on likelihood derivatives on a fixed event

A free log level permits both a uniform bound and bounds that
retain the small probability of the event.
-/

@[expose] public section
open MeasureTheory Real
namespace ELU

variable {u v p q M L : ℝ} {d : ℕ}

theorem varianceScore_abs (hp : |p / u| ≤ M) (hq : |q / v| ≤ M) (z : PairSample d) :
    |varianceScore u v p q z| ≤ M / 2 * (|leftChi u z| + |rightChi v z|) := by
  unfold varianceScore
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, mul_add, mul_comm 2 u, mul_comm 2 v, ← div_div,
    ← div_div, abs_div (p/u) 2, abs_div (q/v) 2]
  norm_num
  gcongr

theorem curvature_component_abs {r y b : ℝ} (h : |r| ≤ M) (hb : 0 ≤ b) :
    |-(r^2) * (y + b / 2)| ≤ M^2 * (y^2 + 1 + b) / 2 := by
  rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _), mul_div_assoc]
  have hr : r ^ 2 ≤ M ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg r) h 2
  refine mul_le_mul hr ?_ (abs_nonneg _) (sq_nonneg _)
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ b / 2)]
  nlinarith [sq_nonneg (|y| - 1), sq_abs y]

theorem varianceScore_second_abs (hp : |p / u| ≤ M) (hq : |q / v| ≤ M)
    (z : PairSample d) :
    |varianceScore u v p q z ^ 2 + varianceCurvature u v p q z| ≤
      M ^ 2 * (leftChi u z ^ 2 + rightChi v z ^ 2 + (1 + d)) := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) (varianceScore_abs hp hq z) 2
  rw [sq_abs, mul_pow] at hs
  have he : (|leftChi u z| + |rightChi v z|)^2 ≤
      2 * (leftChi u z ^ 2 + rightChi v z ^ 2) := by
    nlinarith [sq_nonneg (|leftChi u z| - |rightChi v z|), sq_abs (leftChi u z),
      sq_abs (rightChi v z)]
  have hl := curvature_component_abs (y := leftChi u z) hp (Nat.cast_nonneg d)
  have hr := curvature_component_abs (y := rightChi v z) hq (Nat.cast_nonneg d)
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  unfold varianceCurvature
  refine (add_le_add hs ((abs_add_le _ _).trans (add_le_add hl hr))).trans ?_
  have ht := mul_le_mul_of_nonneg_left he (sq_nonneg (M / 2))
  linarith only [ht]

theorem scoreMean_bound (A : Set (PairSample d)) (hu : 0 < u) (hv : 0 < v)
    (hp : |p / u| ≤ M) (hq : |q / v| ≤ M) (hL : 1 ≤ L) :
    |scoreMean A u v p q| ≤ 8 * M * quadraticLevel d L * (varianceProb A u v + exp (-L)) := by
  have hx := leftChi_control d hu hv
  have hy := rightChi_control d hu hv
  have hi := hx.allMoments.integrable.abs.integrableOn (s := A)
  have hj := hy.allMoments.integrable.abs.integrableOn (s := A)
  have hm := (abs_nonneg _).trans hp
  unfold scoreMean varianceProb
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (.of_forall fun _ ↦ abs_nonneg _) ((hi.add hj).const_mul (M/2))
    (.of_forall fun z ↦ varianceScore_abs hp hq z)).trans ?_)
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add hi hj]
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (hx.event_first hL A) (hy.event_first hL A)) (by positivity : 0 ≤ M / 2)).trans ?_
  exact le_of_eq (by ring)

theorem scoreSecond_bound (A : Set (PairSample d)) (hu : 0 < u) (hv : 0 < v)
    (hp : |p / u| ≤ M) (hq : |q / v| ≤ M) (hL : 1 ≤ L) :
    |scoreSecond A u v p q| ≤
      258 * M ^ 2 * quadraticLevel d L ^ 2 * (varianceProb A u v + exp (-L)) := by
  have hx := leftChi_control d hu hv
  have hy := rightChi_control d hu hv
  have hi := (hx.allMoments.pow 2).integrable.integrableOn (s := A)
  have hj := (hy.allMoments.pow 2).integrable.integrableOn (s := A)
  have hk := integrable_const (μ := (varianceSample d u v).restrict A) (1 + (d : ℝ))
  have hd : d ≤ quadraticLevel d L ^ 2 :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hL).trans (quadraticLevel_sq d (by linarith)).1
  have hl : 1 ≤ quadraticLevel d L := hL.trans (le_add_of_nonneg_left (sqrt_nonneg _))
  have ht : 1 + (d : ℝ) ≤ 2 * quadraticLevel d L ^ 2 := by nlinarith
  unfold scoreSecond varianceProb
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (.of_forall fun _ ↦ abs_nonneg _) (((hi.add hj).add hk).const_mul (M^2))
    (.of_forall fun z ↦ varianceScore_second_abs hp hq z)).trans ?_)
  have hc := mul_le_mul ht
    (le_add_of_nonneg_right (exp_pos (-L)).le :
      (varianceSample d u v).real A ≤ (varianceSample d u v).real A + exp (-L))
    measureReal_nonneg (by positivity)
  simp only [Pi.add_apply]
  have hij : IntegrableOn (fun z ↦ leftChi u z ^ 2 + rightChi v z ^ 2) A
      (varianceSample d u v) := hi.add hj
  rw [integral_const_mul, integral_add hij hk]
  rw [integral_add hi hj, setIntegral_const, smul_eq_mul, mul_comm _ (1 + (d : ℝ))]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (hx.event_second hL A) (hy.event_second hL A)) hc) (sq_nonneg M)).trans ?_
  exact le_of_eq (by ring)

end ELU
