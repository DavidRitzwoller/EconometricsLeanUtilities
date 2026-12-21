/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.Matrices.ColumnContraction
public import ELU.Probability.Gaussian.QuadraticForms.GaussianQuadraticFourth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Covariance of squared deviations from the Gaussian quadratic mean
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Real
open scoped Matrix MatrixOrder
namespace ELU
variable {I J Ω : Type*} [Fintype I] [MeasurableSpace Ω]
  {μ : Measure Ω} {X : Ω → J → I → ℝ} {G : Matrix J J ℝ} {A M : Matrix I I ℝ}

/-- Centered quadratic form with fixed covariance M. -/
noncomputable def quadraticDeviation (A M : Matrix I I ℝ) (x : I → ℝ) : ℝ :=
  quadraticValue A x - (A * M).trace

/-- Twice the sandwich trace. -/
noncomputable def quadraticVariance (A M : Matrix I I ℝ) : ℝ :=
  2 * (A * M * A * M).trace

theorem measurable_quadraticDeviation : Measurable (quadraticDeviation A M) := by
  unfold quadraticDeviation quadraticValue
  fun_prop

theorem quadraticDeviation_even (x : I → ℝ) :
    quadraticDeviation A M (-x) = quadraticDeviation A M x := by
  simp only [quadraticDeviation, quadraticValue, Pi.neg_apply, neg_mul_neg]

theorem GaussianVector.deviation_moments {Z : Ω → I → ℝ} (h : GaussianVector μ Z M)
    (ha : A.IsHermitian) (hm : M.PosSemidef) :
    let W := fun ω ↦ quadraticDeviation A M (Z ω)
    AllMoments μ W ∧ μ[W] = 0 ∧ (∫ ω, W ω ^ 2 ∂μ) = quadraticVariance A M ∧
      Var[W; μ] = quadraticVariance A M := by
  have := h.joint.isProbabilityMeasure
  have he := h.quadratic_mean A (fun i j ↦ hm.1.apply j i)
  have hv := h.quadratic_variance A (fun i j ↦ ha.apply j i) (fun i j ↦ hm.1.apply j i)
  have ht := h.quadratic_moments A
  refine ⟨ht.sub (allMoments_const _), ?_, ?_, ?_⟩
  · unfold quadraticDeviation
    rw [integral_sub ht.integrable (integrable_const _), he]
    simp
  · rw [variance_eq_integral ht.integrable.aemeasurable, he] at hv
    exact hv
  · exact (variance_sub_const ht.integrable.aestronglyMeasurable _).trans hv

open scoped Classical in
theorem quadraticDeviation_secondBound (ha : A.IsHermitian) (hm : M.PosSemidef) :
    SecondBound (whiteGaussian I) (fun z ↦ quadraticDeviation A M (CFC.sqrt M *ᵥ z) ^ 2)
      (4 * quadraticVariance A M) := by
  classical
  let S := CFC.sqrt M
  have hs : S.PosSemidef := (CFC.sqrt_nonneg M).posSemidef
  have hr : Sᵀ = S := by simpa [IsHermitian] using hs.isHermitian
  have hz := (gaussianVector_pi I).mulVec S
  rw [Matrix.mul_one, hr, show S * S = M from CFC.sqrt_mul_sqrt_self M hm.nonneg] at hz
  have ht := hz.deviation_moments ha hm
  have hp := (ht.1.pow 2) 2 (by simp)
  refine ⟨(measurable_quadraticDeviation.comp (show Measurable (S.mulVec) by
    unfold mulVec dotProduct; fun_prop)).pow_const 2, hp, ?_⟩
  refine (lpNorm_two_eq_sqrt_integral hp.aestronglyMeasurable).le.trans ?_
  have hv := (variance_nonneg _ _).trans_eq ht.2.2.2
  apply (sqrt_le_left (by positivity)).mpr
  simp only [← pow_mul, Nat.reduceMul]
  refine (hz.quadratic_fourth hm ha).trans ?_
  unfold quadraticVariance
  nlinarith only [sq_nonneg (2 * (A * M * A * M).trace)]

theorem GaussianArray.quadratic_square_covariance [Finite J] (h : GaussianArray μ X M G)
    (ha : A.IsHermitian) (hm : M.PosSemidef) (hg : G.PosSemidef)
    (j k : J) (hj : G j j = 1) (hk : G k k = 1) :
    |cov[fun ω ↦ quadraticDeviation A M (X ω j) ^ 2,
      fun ω ↦ quadraticDeviation A M (X ω k) ^ 2; μ]| ≤
      G j k ^ 2 * (16 * quadraticVariance A M ^ 2) := by
  have hf := (measurable_quadraticDeviation (A := A) (M := M)).pow_const (2 : ℕ)
  have he := quadraticDeviation_secondBound ha hm
  refine (h.column_functional hm hg j k hj hk hf hf (fun x ↦ ?_) he he).trans_eq (by ring)
  simp only [quadraticDeviation_even]

end ELU
