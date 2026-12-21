/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Literature.MuirheadQuadratic.Theorem
public import ELU.Probability.Gaussian.Chaos.WickExponential
public import ELU.Probability.Gaussian.CharacteristicFunctions.QuadraticPencil
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Tactic.Linarith

/-!
# A continuous version of the Gaussian quadratic transform on the closed cone
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace ELU

variable {I : Type*} [Fintype I] [DecidableEq I] {M A : Matrix I I ℝ}

/-- Square-root realization on a standard Gaussian space. -/
noncomputable def covarianceSample (M : Matrix I I ℝ) (z : I → ℝ) := CFC.sqrt M *ᵥ z

/-- Expectation taken on a single probability space for every covariance. -/
noncomputable def quadraticPhi (M A : Matrix I I ℝ) : ℂ :=
  ∫ z, Complex.exp (Complex.I * (quadraticValue A (CFC.sqrt M *ᵥ z) : ℂ)) ∂whiteGaussian I

theorem gaussianVector_sqrt (hm : M.PosSemidef) :
    GaussianVector (whiteGaussian I) (covarianceSample M) M := by
  have hs : (CFC.sqrt M).PosSemidef := (CFC.sqrt_nonneg M).posSemidef
  have hr : (CFC.sqrt M)ᵀ = CFC.sqrt M := by simpa [IsHermitian] using hs.isHermitian
  have h := (gaussianVector_pi I).mulVec (CFC.sqrt M)
  rw [Matrix.mul_one, hr, CFC.sqrt_mul_sqrt_self M hm.nonneg] at h
  exact h

theorem GaussianVector.quadraticPhi_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → I → ℝ} (h : GaussianVector μ X M) (hm : M.PosSemidef) (A : Matrix I I ℝ) :
    (∫ ω, Complex.exp (Complex.I * (quadraticValue A (X ω) : ℂ)) ∂μ) = quadraticPhi M A :=
  ((h.identDistrib (gaussianVector_sqrt hm)).comp
    (u := fun x ↦ Complex.exp (Complex.I * (quadraticValue A x : ℂ)))
    (by unfold quadraticValue; fun_prop)).integral_eq

theorem quadraticPhi_sq (hm : M.PosSemidef) (ha : A.IsHermitian) :
    quadraticPhi M A ^ 2 * quadraticDet M A = 1 :=
  muirhead_quadraticTransform _ _ (gaussianVector_sqrt hm) hm ha

theorem quadraticDet_lower (hm : M.PosSemidef) (ha : A.IsHermitian) :
    1 + 4 * (M * A * M * A).trace ≤ ‖quadraticDet M A‖ ^ 2 ∧ 1 ≤ ‖quadraticDet M A‖ := by
  obtain ⟨L,w,hl,hd,-⟩ := covariance_diagonalization hm ha
  have ht := quadraticDet_sq_lower hl hd
  refine ⟨ht, le_of_sq_le_sq (le_trans ?_ ht) (norm_nonneg _)⟩
  rw [one_pow, quadratic_trace_sq hl hd]
  exact le_add_of_nonneg_right (by positivity)

theorem continuousOn_quadraticPhi {s : Set ℝ} {S : ℝ → Matrix I I ℝ}
    (hc : ContinuousOn S s) (hs : ∀ t ∈ s, (S t).PosSemidef) (A : Matrix I I ℝ) :
    ContinuousOn (fun t ↦ quadraticPhi (S t) A) s := by
  have hr := CFC.continuousOn_sqrt.comp hc (fun t ht ↦ (hs t ht).nonneg)
  unfold quadraticPhi
  refine continuousOn_of_dominated (bound := fun _ ↦ 1) (fun t _ ↦ ?_)
    (fun t _ ↦ .of_forall fun z ↦ ?_) (integrable_const _) (.of_forall fun z ↦ ?_)
  · unfold quadraticValue Matrix.mulVec dotProduct
    fun_prop
  · simp [Complex.norm_exp]
  · have hd (i j : I) : ContinuousOn (fun t ↦ CFC.sqrt (S t) i j) s :=
      ((continuous_id (X := Matrix I I ℝ)).matrix_elem i j).comp_continuousOn hr
    unfold quadraticValue Matrix.mulVec dotProduct
    fun_prop

end ELU
