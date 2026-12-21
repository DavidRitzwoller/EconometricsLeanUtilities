/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Likelihood.VarianceScoreBound
public import ELU.Analysis.Differentiation.SegmentChange
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Probability changes along a variance segment
-/

@[expose] public section
open MeasureTheory Real Set
namespace ELU

variable {d : ℕ} {u v p q M L x b : ℝ} {A : Set (PairSample d)}

/-- Affine path with initial value u and slope p. -/
def variancePath (u p t : ℝ) : ℝ := u + t * p

theorem variancePath_zero (u p : ℝ) : variancePath u p 0 = u := by simp [variancePath]

theorem variancePath_one (u s : ℝ) : variancePath u (s - u) 1 = s := by simp [variancePath]

theorem hasDerivAt_variancePath (u p t : ℝ) : HasDerivAt (variancePath u p) p t := by
  exact (((hasDerivAt_id' t).mul_const p).const_add u).congr_deriv (one_mul _)

theorem variancePath_deriv (hu : 0 < u) (hv : 0 < v) (hA : MeasurableSet A) (p q : ℝ) :
    HasDerivAt (fun t ↦ varianceProb A (variancePath u p t) (variancePath v q t))
      (scoreMean A u v p q) 0 := by
  have hh := hasDerivAt_varianceProb (U := variancePath u p) (V := variancePath v q) (x := 0)
    (by rwa [variancePath_zero]) (by rwa [variancePath_zero])
    (hasDerivAt_variancePath u p) (hasDerivAt_variancePath v q) hA
  rw [variancePath_zero, variancePath_zero] at hh
  exact hh

/-- A uniform bound on the relative speed between two positive variances. -/
def VarianceStep (u s M : ℝ) : Prop :=
  ∀ x ∈ Icc (0 : ℝ) 1, 0 < variancePath u (s - u) x ∧ |(s - u) / variancePath u (s - u) x| ≤ M

theorem varianceStep_of_lower {s : ℝ} (hb : 0 < b) (hu : b ≤ u) (hs : b ≤ s)
    (h : |s - u| ≤ M * b) : VarianceStep u s M := by
  have hm := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) hb
  intro x hx
  have hl : b ≤ variancePath u (s - u) x := by
    unfold variancePath
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hu),
      mul_nonneg hx.1 (sub_nonneg.mpr hs)]
  have hp := hb.trans_le hl
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  exact ⟨hp, h.trans (mul_le_mul_of_nonneg_left hl hm)⟩

theorem varianceProb_range (A : Set (PairSample d)) (u v : ℝ) :
    varianceProb A u v ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩

theorem scoreMean_uniform (A : Set (PairSample d)) (hd : 1 ≤ d)
    (hu : 0 < u) (hv : 0 < v) (hp : |p / u| ≤ M) (hq : |q / v| ≤ M) :
    |scoreMean A u v p q| ≤ 32 * M * √d := by
  have hm := (abs_nonneg _).trans hp
  have hl : quadraticLevel d 1 ≤ 2 * √d := by
    simp only [quadraticLevel, mul_one]
    linarith [Real.one_le_sqrt.mpr (show (1 : ℝ) ≤ d by exact_mod_cast hd)]
  have h1 := varianceProb_range A u v
  have ht : varianceProb A u v + exp (-1) ≤ 2 := by
    linarith [h1.2, exp_le_one_iff.mpr (show (-1 : ℝ) ≤ 0 by norm_num)]
  refine (scoreMean_bound A hu hv hp hq (le_refl 1)).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 8 * M)) ht
    (add_nonneg h1.1 (exp_pos _).le) (by positivity)).trans ?_
  exact le_of_eq (by ring)

end ELU
