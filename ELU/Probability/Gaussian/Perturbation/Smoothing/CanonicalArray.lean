/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Arrays.GaussianPrincipalLaw

/-!
# Coordinates on the canonical Gaussian array space
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix
namespace ELU

variable {Ω I D : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
  [Fintype D] [DecidableEq D] {μ : Measure Ω} {A : Matrix I I ℝ}

theorem centeredArrayLaw_gaussian (D : Type*) [Fintype D] (ha : A.PosSemidef) :
    IsGaussian (centeredArrayLaw D A) := by
  classical
  exact (gaussianArray_sample D ha).joint.isGaussian_map

theorem gaussianArray_id (D : Type*) [Fintype D] [DecidableEq D] (ha : A.PosSemidef) :
    GaussianArray (centeredArrayLaw D A) id A 1 := by
  have := centeredArrayLaw_gaussian D ha
  have hm := (gaussianArray_sample D ha).joint.aemeasurable
  have he (j : D) (i : I) : Measurable (fun x : D → I → ℝ ↦ x j i) := by fun_prop
  refine ⟨IsGaussian.hasGaussianLaw_id, ?_, ?_⟩
  · intro j i
    simp only [id_eq]
    rw [centeredArrayLaw, integral_map hm (he j i).aestronglyMeasurable]
    exact (gaussianArray_sample D ha).mean j i
  · intro j l i k
    simp only [id_eq]
    rw [centeredArrayLaw, covariance_map_fun (he j i).aestronglyMeasurable
      (he l k).aestronglyMeasurable hm]
    exact (gaussianArray_sample D ha).cov j l i k

theorem gaussianArray_of_preserving {X : Ω → D → I → ℝ}
    (hx : MeasurePreserving X μ (centeredArrayLaw D A)) (ha : A.PosSemidef) :
    GaussianArray μ X A 1 := by
  have ht := gaussianArray_id D ha
  rw [← hx.map_eq] at ht
  have hG : IsGaussian (μ.map X) := by rw [hx.map_eq]; exact centeredArrayLaw_gaussian D ha
  have hm (j : D) (i : I) : Measurable (fun x : D → I → ℝ ↦ id x j i) := by
    simp only [id_eq]
    fun_prop
  refine ⟨IsGaussian.hasGaussianLaw hx.aemeasurable, ?_, ?_⟩
  · intro j i
    have he := ht.mean j i
    rw [integral_map hx.aemeasurable (hm j i).aestronglyMeasurable] at he
    exact he
  · intro j l i k
    have he := ht.cov j l i k
    rw [covariance_map_fun (hm j i).aestronglyMeasurable
      (hm l k).aestronglyMeasurable hx.aemeasurable] at he
    exact he

theorem centeredArrayLaw_neg (D : Type*) [Fintype D] (ha : A.PosSemidef) :
    MeasurePreserving (fun x ↦ -x) (centeredArrayLaw D A) (centeredArrayLaw D A) := by
  classical
  have ht := (gaussianArray_id D ha).rows (-1 : Matrix I I ℝ)
  have he (x : D → I → ℝ) : mixRows (-1 : Matrix I I ℝ) (id x) = -x := by
    funext j i
    simp [mixRows, Matrix.one_apply]
  simp only [he, Matrix.neg_mul, Matrix.one_mul, transpose_neg, transpose_one, Matrix.mul_neg,
    Matrix.mul_one, neg_neg] at ht
  exact ⟨by fun_prop, ht.law ha⟩

end ELU
