/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.TensorProducts.ExponentialTensor
public import ELU.Probability.Gaussian.Chaos.GramIsometry
public import ELU.Probability.Gaussian.Chaos.WickExponential

/-!
# Hilbert coefficients of square-integrable Gaussian functions
-/

@[expose] public section
open MeasureTheory Real Matrix
open scoped RealInnerProductSpace
namespace ELU

variable {I : Type*} [Fintype I]

/-- Gaussian L² on the coordinate space. -/
noncomputable abbrev WhiteL2 (I : Type*) [Fintype I] := Lp ℝ 2 (whiteGaussian I)

theorem exists_gaussianTransform (I : Type*) [Fintype I] :
    ∃ U : WhiteL2 I →ₗᵢ[ℝ] TensorSeries I, ∀ t, U (wickVector t) = exponentialTensor t := by
  apply isometry_of_total_gram (wickVector_total I)
  intro s t
  rw [wickVector_inner, exponentialTensor_inner]

/-- Isometric Hermite coefficients in the full tensor coordinates. -/
noncomputable def gaussianTransform (I : Type*) [Fintype I] :
    WhiteL2 I →ₗᵢ[ℝ] TensorSeries I :=
  (exists_gaussianTransform I).choose

theorem gaussianTransform_wick (t : I → ℝ) :
    gaussianTransform I (wickVector t) = exponentialTensor t :=
  (exists_gaussianTransform I).choose_spec t

/-- Coefficient of homogeneous degree m. -/
noncomputable def gaussianCoeff (I : Type*) [Fintype I] (m : ℕ) :
    WhiteL2 I →L[ℝ] WordSpace I m :=
  (lp.evalCLM ℝ (WordSpace I) 2 m).comp (gaussianTransform I).toContinuousLinearMap

theorem gaussianCoeff_wick (t : I → ℝ) (m : ℕ) :
    gaussianCoeff I m (wickVector t) = purePower t m := by
  change gaussianTransform I (wickVector t) m = _
  rw [gaussianTransform_wick, exponentialTensor_apply]

theorem gaussianCoeff_parseval (f : WhiteL2 I) :
    HasSum (fun m ↦ ‖gaussianCoeff I m f‖ ^ 2) (‖f‖ ^ 2) := by
  have h := lp.hasSum_inner (𝕜 := ℝ) (gaussianTransform I f) (gaussianTransform I f)
  simp only [real_inner_self_eq_norm_sq, LinearIsometry.norm_map] at h
  exact h

theorem gaussianCoeff_zero (f : WhiteL2 I) :
    gaussianCoeff I 0 f = ⟪wickVector (0 : I → ℝ), f⟫ • purePower (0 : I → ℝ) 0 := by
  refine total_ext (wickVector_total I) (A := gaussianCoeff I 0)
    (B := (innerSL ℝ (wickVector (0 : I → ℝ))).smulRight (purePower (0 : I → ℝ) 0)) ?_ f
  intro t
  change gaussianCoeff I 0 (wickVector t) =
    ⟪wickVector (0 : I → ℝ), wickVector t⟫ • purePower (0 : I → ℝ) 0
  rw [gaussianCoeff_wick, wickVector_inner]
  simp [purePower]

theorem whiteGaussian_neg (I : Type*) [Fintype I] :
    MeasurePreserving (fun x : I → ℝ ↦ -x) (whiteGaussian I) (whiteGaussian I) := by
  classical
  have hn : GaussianVector (whiteGaussian I) (fun x ↦ -x) 1 := by
    simpa [whiteGaussian, Matrix.neg_mulVec] using
      (gaussianVector_pi I).mulVec (-(1 : Matrix I I ℝ))
  exact ⟨by fun_prop, (hn.identDistrib (gaussianVector_pi I)).map_eq.trans Measure.map_id⟩

/-- Reflection of an L² function in the origin. -/
noncomputable def whiteReflection (I : Type*) [Fintype I] : WhiteL2 I →ₗᵢ[ℝ] WhiteL2 I :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (whiteGaussian_neg I)

theorem whiteReflection_wick (t : I → ℝ) : whiteReflection I (wickVector t) = wickVector (-t) := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ (whiteGaussian_neg I)).trans ?_
  refine Filter.EventuallyEq.trans ?_ (wickVector_ae (-t)).symm
  filter_upwards [(whiteGaussian_neg I).quasiMeasurePreserving.ae (wickVector_ae t)] with x hx
  change wickVector t (-x) = _
  change wickVector t (-x) = wickExp t (-x) at hx
  simp [hx, wickExp]

theorem gaussianCoeff_reflection (f : WhiteL2 I) (m : ℕ) :
    gaussianCoeff I m (whiteReflection I f) = (-1 : ℝ) ^ m • gaussianCoeff I m f := by
  refine total_ext (wickVector_total I)
    (A := (gaussianCoeff I m).comp (whiteReflection I).toContinuousLinearMap)
    (B := (-1 : ℝ) ^ m • gaussianCoeff I m) ?_ f
  intro t
  change gaussianCoeff I m (whiteReflection I (wickVector t)) =
    (-1 : ℝ) ^ m • gaussianCoeff I m (wickVector t)
  rw [whiteReflection_wick, gaussianCoeff_wick, purePower_neg, gaussianCoeff_wick]

theorem gaussianCoeff_odd {f : WhiteL2 I} (he : whiteReflection I f = f)
    {m : ℕ} (hm : Odd m) : gaussianCoeff I m f = 0 := by
  have h := gaussianCoeff_reflection f m
  rw [he, hm.neg_one_pow, neg_one_smul] at h
  ext w
  have hh := congrArg (fun v : WordSpace I m ↦ v w) h
  change gaussianCoeff I m f w = -(gaussianCoeff I m f w) at hh
  exact eq_zero_of_neg_eq hh.symm

end ELU
