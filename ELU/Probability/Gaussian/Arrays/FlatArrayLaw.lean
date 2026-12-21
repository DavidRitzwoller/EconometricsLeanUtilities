/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.Smoothing.CanonicalArray
public import ELU.Algebra.Matrices.ArrayCopies
public import ELU.Probability.Gaussian.Chaos.WickExponential

/-!
# Gaussian array laws in product coordinates
-/

@[expose] public section
open MeasureTheory Matrix Real
namespace ELU

variable {Ω I D : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype D]
  {μ : Measure Ω} {X : Ω → I → ℝ} {A : Matrix I I ℝ}

theorem GaussianVector.wick_integral (h : GaussianVector μ X A) (z : I → ℝ) :
    (∫ y, wickExp z (X y) ∂μ) = exp (z ⬝ᵥ (A *ᵥ z) / 2 - z ⬝ᵥ z / 2) := by
  simp only [wickExp, sub_eq_add_neg, Real.exp_add]
  rw [integral_mul_const, h.laplace]

omit [Fintype I] [Fintype D] in
theorem measurable_flatten :
    Measurable (Function.uncurry : (D → I → ℝ) → D × I → ℝ) := by
  unfold Function.uncurry
  fun_prop

omit [Fintype I] [Fintype D] in
theorem measurable_unflatten :
    Measurable (Function.curry : (D × I → ℝ) → D → I → ℝ) := by
  unfold Function.curry
  fun_prop

variable [DecidableEq I]

noncomputable def flatArrayLaw (D : Type*) [Fintype D] (A : Matrix I I ℝ) :
    Measure (D × I → ℝ) := (centeredArrayLaw D A).map Function.uncurry

theorem flatArrayLaw_probability (D : Type*) [Fintype D] (A : Matrix I I ℝ) :
    IsProbabilityMeasure (flatArrayLaw D A) :=
  (Measure.isProbabilityMeasure_map_iff measurable_flatten.aemeasurable).mpr
    (centeredArrayLaw_probability D A)

theorem flatArrayLaw_real {E : Set (D → I → ℝ)} (he : MeasurableSet E) :
    (flatArrayLaw D A).real (Function.curry ⁻¹' E) = (centeredArrayLaw D A).real E := by
  rw [flatArrayLaw, measureReal_def, Measure.map_apply measurable_flatten
    (measurable_unflatten he)]
  rfl

theorem flatArrayLaw_wick [DecidableEq D] (ha : A.PosSemidef) (z : D × I → ℝ) :
    (∫ y, wickExp z y ∂flatArrayLaw D A) =
      exp (z ⬝ᵥ (arrayCopies D A *ᵥ z) / 2 - z ⬝ᵥ z / 2) := by
  rw [flatArrayLaw, integral_map measurable_flatten.aemeasurable
    (measurable_wickExp z).aestronglyMeasurable]
  exact (gaussianArray_id D ha).vector.wick_integral z

theorem flatArrayLaw_integrable (ha : A.PosSemidef) (z : D × I → ℝ) :
    Integrable (wickExp z) (flatArrayLaw D A) := by
  classical
  by_contra h
  exact (exp_pos _).ne' ((flatArrayLaw_wick ha z).symm.trans (integral_undef h))

end ELU
