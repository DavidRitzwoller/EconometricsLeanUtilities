/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.Derivatives.DiagonalChi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Score and second log derivative along a diagonal Gaussian path
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real Finset
namespace ELU

theorem allMoments_sum {I Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset I) {X : I → Ω → ℝ} (h : ∀ i ∈ s, AllMoments μ (X i)) :
    AllMoments μ (fun ω ↦ ∑ i ∈ s, X i ω) :=
  fun _ hp ↦ memLp_finsetSum _ fun i hi ↦ h i hi _ hp

variable {I : Type*} [Fintype I] {u p : I → ℝ} {U : ℝ → I → ℝ} {t : ℝ}

/-- Directional derivative of the log density with variances u in direction p. -/
noncomputable def diagonalScore (u p x : I → ℝ) : ℝ :=
  ∑ i, p i / (2 * u i) * (x i ^ 2 / u i - 1)

/-- Second directional derivative of the log density. -/
noncomputable def diagonalCurvature (u p x : I → ℝ) : ℝ :=
  ∑ i, -(p i / u i) ^ 2 * (x i ^ 2 / u i - 1 + 1 / 2)

theorem diagonal_coordinate_moments (u : I → ℝ) (i : I) :
    AllMoments (diagonalNormal u) (fun x ↦ x i) := by
  classical
  have : IsGaussian (diagonalNormal u) := isGaussian_pi _
  exact allMoments_gaussian ((IsGaussian.hasGaussianLaw_id (μ := diagonalNormal u)).eval i)

theorem diagonalScore_moments (u p : I → ℝ) :
    AllMoments (diagonalNormal u) (diagonalScore u p) := by
  unfold diagonalScore
  refine allMoments_sum _ fun i _ ↦ ?_
  simp only [div_eq_inv_mul]
  exact ((((diagonal_coordinate_moments u i).pow 2).const_mul _).sub
    (allMoments_const 1)).const_mul _

theorem diagonalCurvature_moments (u p : I → ℝ) :
    AllMoments (diagonalNormal u) (diagonalCurvature u p) := by
  unfold diagonalCurvature
  refine allMoments_sum _ fun i _ ↦ ?_
  simp only [div_eq_inv_mul]
  exact (((((diagonal_coordinate_moments u i).pow 2).const_mul _).sub
    (allMoments_const 1)).add (allMoments_const _)).const_mul _

theorem hasDerivAt_varianceLogRatio {g : ℝ → ℝ} {q : ℝ}
    (hv : 0 < g t) (hg : HasDerivAt g q t) (v z : ℝ) :
    HasDerivAt (fun y ↦ varianceLogRatio 1 v (g y) z)
      (q / (2 * g t) * (z / g t - 1)) t := by
  have ht := (((hasDerivAt_const t (log v)).sub (hg.log hv.ne')).add
    (((hasDerivAt_const t v⁻¹).sub (hg.inv hv.ne')).mul_const z)).div_const 2
  simp only [varianceLogRatio, Nat.cast_one, one_mul]
  refine ht.congr_deriv ?_
  field_simp
  ring

theorem hasDerivAt_diagonalLogRatio (hu : ∀ i, 0 < U t i)
    (hp : ∀ i, HasDerivAt (fun y ↦ U y i) (p i) t) (v x : I → ℝ) :
    HasDerivAt (fun y ↦ diagonalLogRatio v (U y) x) (diagonalScore (U t) p x) t := by
  unfold diagonalLogRatio diagonalScore
  exact HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_varianceLogRatio (hu i) (hp i) (v i) _

end ELU
