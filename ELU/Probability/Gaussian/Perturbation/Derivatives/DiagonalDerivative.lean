/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.Derivatives.DiagonalEnvelope
public import ELU.Analysis.Differentiation.ScoreRule
import ELU.Probability.Moments.MomentNorm
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-!
# Differentiating expectations along a path of diagonal covariance matrices
-/

@[expose] public section
open MeasureTheory Real Filter Finset
open scoped Topology
namespace ELU

variable {I : Type*} [Fintype I] {U : ℝ → I → ℝ} {p : I → ℝ} {t : ℝ}
  {W : (I → ℝ) → ℝ}

omit [Fintype I] in
theorem diagonal_path_neighborhood [Finite I] (hu : ∀ i, 0 < U t i)
    (hp : ∀ i, HasDerivAt (fun y ↦ U y i) (p i) t) :
    ∀ᶠ y in 𝓝 t, ∀ i, U t i / 2 ≤ U y i ∧ U y i ≤ 4 * U t i / 3 := by
  refine eventually_all.mpr fun i ↦ ?_
  exact ((hp i).continuousAt.eventually (le_mem_nhds (half_lt_self (hu i)))).and
    ((hp i).continuousAt.eventually (ge_mem_nhds (show U t i < 4 * U t i / 3 by linarith [hu i])))

theorem hasDerivAt_diagonalNormal_integral (hu : ∀ i, 0 < U t i)
    (hp : ∀ y i, HasDerivAt (fun a ↦ U a i) (p i) y)
    (hw : AllMoments (diagonalNormal (U t)) W) :
    HasDerivAt (fun y ↦ ∫ x, W x ∂diagonalNormal (U y))
      (∫ x, diagonalScore (U t) p x * W x ∂diagonalNormal (U t)) t := by
  let S := {y | ∀ i, U t i / 2 ≤ U y i ∧ U y i ≤ 4 * U t i / 3}
  have hs : S ∈ 𝓝 t := diagonal_path_neighborhood hu (hp t)
  let F (y : ℝ) (x : I → ℝ) := exp (diagonalLogRatio (U t) (U y) x) * W x
  let D (y : ℝ) (x : I → ℝ) :=
    exp (diagonalLogRatio (U t) (U y) x) * diagonalScore (U y) p x * W x
  let Q := diagonalChi (U t) 1
  let H (x : I → ℝ) := exp (Fintype.card I : ℝ) * exp ((|Q x| + |Q x|) / 16) *
    (diagonalEnvelope (U t) p x * |W x|)
  have hq := diagonalChi_control hu (a := 1) (by simp)
  have hi : Integrable H (diagonalNormal (U t)) :=
    ((hq.envelope hq).const_mul _).integrable_mul
      (((diagonalEnvelope_moments (U t) p).mul hw.abs) 2 (by simp))
  have hD : ∀ᵐ x ∂diagonalNormal (U t), ∀ y ∈ S, HasDerivAt (F · x) (D y x) y := by
    filter_upwards with x y hy
    have hpos (i) := (half_pos (hu i)).trans_le (hy i).1
    exact ((hasDerivAt_diagonalLogRatio hpos (hp y) (U t) x).exp).mul_const _
  have hb : ∀ᵐ x ∂diagonalNormal (U t), ∀ y ∈ S, ‖D y x‖ ≤ H x := by
    filter_upwards with x y hy
    have h1 (i) := (hy i).1
    have h2 (i) := (hy i).2
    unfold D H
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _), mul_assoc]
    exact mul_le_mul (diagonalLogRatio_envelope hu h1 h2 x)
      (mul_le_mul_of_nonneg_right (diagonalScore_envelope hu h1 p x) (abs_nonneg _))
      (by positivity) (by positivity)
  have hm (y) : AEStronglyMeasurable (F y) (diagonalNormal (U t)) :=
    (measurable_diagonalLogRatio _ _).exp.aestronglyMeasurable.mul hw.integrable.1
  have he (x : I → ℝ) : diagonalLogRatio (U t) (U t) x = 0 := by
    simp [diagonalLogRatio, varianceLogRatio_self]
  have hf : Integrable (F t) (diagonalNormal (U t)) := by
    simpa only [F,he,exp_zero,one_mul] using hw.integrable
  have hd : AEStronglyMeasurable (D t) (diagonalNormal (U t)) := by
    simpa only [D,he,exp_zero,one_mul] using
      ((diagonalScore_moments (U t) p).mul hw).integrable.1
  have hh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D) hs
    (.of_forall hm) hf hd hb hi hD).2
  simp only [D,he,exp_zero,one_mul] at hh
  refine hh.congr_of_eventuallyEq ?_
  filter_upwards [show ∀ᶠ y in 𝓝 t, y ∈ S from hs] with y hy
  exact diagonalNormal_integral_change hu (fun i ↦ (half_pos (hu i)).trans_le (hy i).1) W

end ELU
