/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.QuadraticForms.GaussianSquareFourth
public import ELU.Algebra.Matrices.QuadraticSpectrum

/-!
# Fourth moment bound for centered Gaussian quadratic forms
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Finset
namespace ELU
variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
  {A M : Matrix I I ℝ} {μ : Measure Ω} {X : Ω → I → ℝ}

theorem gaussian_diagonal_fourth (w : I → ℝ) :
    let ν := Measure.pi (fun _ : I ↦ gaussianReal 0 1)
    let W := fun z : I → ℝ ↦ ∑ i, w i * (z i ^ 2 - 1)
    (∫ z, W z ^ 4 ∂ν) ≤ 15 * Var[W; ν] ^ 2 := by
  classical
  intro ν W
  let Z := fun i (z : I → ℝ) ↦ w i * (z i ^ 2 - 1)
  have hi : iIndepFun Z ν := iIndepFun_pi (μ := fun _ : I ↦ gaussianReal 0 1)
    (X := fun i x ↦ w i * (x ^ 2 - 1)) (by fun_prop)
  have hg := gaussianVector_pi I
  have h (i : I) : AllMoments ν (Z i) ∧ ν[Z i] = 0 ∧
      (∫ z, Z i z ^ 4 ∂ν) = 15 * Var[Z i; ν] ^ 2 :=
    weighted_square_fourth (hg.joint.eval i) (hg.mean i)
      ((hg.variance i).trans (Matrix.one_apply_eq i)) (w i)
  exact independent_sum_fourth hi (fun i ↦ (h i).1) (fun i ↦ (h i).2.1)
    (by norm_num : (3 : ℝ) ≤ 15) (fun i ↦ (h i).2.2.le) univ

/-- Fourth centered moment at most fifteen times variance squared.
This includes a zero quadratic form, singular covariance and an
indefinite coefficient matrix. -/
theorem GaussianVector.quadratic_fourth (h : GaussianVector μ X M) (hm : M.PosSemidef)
    (ha : A.IsHermitian) :
    (∫ ω, (quadraticValue A (X ω) - (A * M).trace) ^ 4 ∂μ) ≤
      15 * (2 * (A * M * A * M).trace) ^ 2 := by
  have := h.joint.isProbabilityMeasure
  obtain ⟨w,hw⟩ := h.quadratic_spectrum hm ha
  have ht := gaussian_diagonal_fourth w
  have hv := hw.variance_eq
  rw [variance_sub_const (h.quadratic_moments A).integrable.aestronglyMeasurable,
    h.quadratic_variance A (fun i j ↦ ha.apply j i) (fun i j ↦ hm.1.apply j i)] at hv
  rw [hv]
  exact (hw.pow (n := 4)).integral_eq.le.trans ht

end ELU
