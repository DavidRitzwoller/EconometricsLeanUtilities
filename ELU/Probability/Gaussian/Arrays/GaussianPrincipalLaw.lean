/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Arrays.GaussianArrayLaw
public import ELU.Probability.Conditional.EventCovariance
public import Mathlib.Analysis.Matrix.Order

/-!
# A common law for independent Gaussian columns and their row restrictions
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix MatrixOrder
namespace ELU

variable {Ω I J K : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → J → I → ℝ} {A : Matrix I I ℝ} {B : Matrix J J ℝ}

theorem GaussianArray.restrictRows [Finite I] [Finite J] [Finite K] (h : GaussianArray μ X A B)
    (f : K → I) : GaussianArray μ (fun ω j k ↦ X ω j (f k)) (A.submatrix f f) B := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let := Fintype.ofFinite K
  let L : (J → I → ℝ) →L[ℝ] (J → K → ℝ) :=
    ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.pi fun k ↦
      (ContinuousLinearMap.proj (f k) : (I → ℝ) →L[ℝ] ℝ).comp (ContinuousLinearMap.proj j)
  exact ⟨h.joint.map L, fun j k ↦ h.mean j (f k), fun j l i k ↦ h.cov j l (f i) (f k)⟩

theorem eventCov_map {E : Type*} [MeasurableSpace E] {Y : Ω → E} (hy : AEMeasurable Y μ)
    {U V : Set E} (hu : MeasurableSet U) (hv : MeasurableSet V) :
    eventCov (μ.map Y) U V = eventCov μ (Y ⁻¹' U) (Y ⁻¹' V) := by
  simp only [eventCov, measureReal_def, Measure.map_apply_of_aemeasurable hy (hu.inter hv),
    Measure.map_apply_of_aemeasurable hy hu, Measure.map_apply_of_aemeasurable hy hv,
    Set.preimage_inter]

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- A canonical independent-column sample, defined also for singular covariance. -/
noncomputable def arraySample (J : Type*) (A : Matrix I I ℝ) :
    (J × I → ℝ) → J → I → ℝ := arrayFactor J (CFC.sqrt A)

/-- The law uses only the supplied covariance. -/
noncomputable def centeredArrayLaw (J : Type*) [Fintype J] (A : Matrix I I ℝ) :
    Measure (J → I → ℝ) := (diagonalNormal 1).map (arraySample J A)

theorem centeredArrayLaw_probability (J : Type*) [Fintype J] (A : Matrix I I ℝ) :
    IsProbabilityMeasure (centeredArrayLaw J A) :=
  (Measure.isProbabilityMeasure_map_iff (μ := diagonalNormal (1 : J × I → ℝ))
    (measurable_arrayFactor J (CFC.sqrt A)).aemeasurable).mpr inferInstance

theorem gaussianArray_sample (J : Type*) [Fintype J] [DecidableEq J] (ha : A.PosSemidef) :
    GaussianArray (diagonalNormal 1) (arraySample J A) A 1 := by
  have hs : (CFC.sqrt A).PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have hr : (CFC.sqrt A)ᵀ = CFC.sqrt A := by simpa [IsHermitian] using hs.isHermitian
  have h := (gaussianArray_independent J (u := 1) (fun _ ↦ zero_le_one)).rows (CFC.sqrt A)
  rw [diagonal_one', Matrix.mul_one, hr, CFC.sqrt_mul_sqrt_self A ha.nonneg] at h
  exact h

theorem GaussianArray.law (h : GaussianArray μ X A 1) (ha : A.PosSemidef) :
    μ.map X = centeredArrayLaw J A :=
  (h.identDistrib (gaussianArray_sample J ha)).map_eq

end ELU
