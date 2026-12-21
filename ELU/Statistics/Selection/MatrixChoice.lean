/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Conditional.FiniteChoice
public import ELU.Probability.Gaussian.QuadraticForms.QuadraticBlock
public import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Tactic.Ring

/-!
# Finite-valued symmetric random matrices

The same object can encode a random binary screening matrix, a
normalization of such a matrix, or a difference of two matrices.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Finset
namespace ELU

variable {Ω I : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {X : Ω → I → ℝ} {M : Matrix I I ℝ} {A B : Ω → Matrix I I ℝ}

structure MatrixChoice (A : Ω → Matrix I I ℝ) : Prop where
  measurable : Measurable A
  finite : (Set.range A).Finite
  symmetric : ∀ ω, (A ω).IsHermitian

theorem MatrixChoice.sub (ha : MatrixChoice A) (hb : MatrixChoice B) :
    MatrixChoice (fun ω ↦ A ω - B ω) := by
  refine ⟨Measurable.of_eval_matrix _ (fun _ _ ↦
    ha.measurable.eval_matrix.sub hb.measurable.eval_matrix), ?_,
    fun ω ↦ (ha.symmetric ω).sub (hb.symmetric ω)⟩
  refine ((ha.finite.prod hb.finite).image (fun p ↦ p.1 - p.2)).subset ?_
  rintro _ ⟨ω,rfl⟩
  exact ⟨(A ω, B ω), ⟨Set.mem_range_self _, Set.mem_range_self _⟩, rfl⟩

theorem MatrixChoice.moments [Finite I] [IsFiniteMeasure μ] (ha : MatrixChoice A)
    (f : Matrix I I ℝ → ℝ) : AllMoments μ (fun ω ↦ f (A ω)) :=
  allMoments_finite_choice ha.finite ha.measurable (f := fun a _ ↦ f a)
    (fun _ ↦ allMoments_const _)

variable [Fintype I]

theorem MatrixChoice.quadratic_moments (ha : MatrixChoice A) (h : GaussianVector μ X M) :
    AllMoments μ (fun ω ↦ quadraticValue (A ω) (X ω)) :=
  allMoments_finite_choice ha.finite ha.measurable
    (f := fun a ω ↦ quadraticValue a (X ω)) (fun z ↦ h.quadratic_moments (A z))

theorem MatrixChoice.quadratic_mean (ha : MatrixChoice A) (h : GaussianVector μ X M)
    (hm : M.PosSemidef) (hi : IndepFun X A μ) :
    (∫ ω, quadraticValue (A ω) (X ω) ∂μ) = ∫ ω, (A ω * M).trace ∂μ := by
  have := h.joint.isProbabilityMeasure
  rw [integral_indep_finite_choice ha.finite ha.measurable h.joint.aemeasurable hi
    (fun a z ↦ quadraticValue a z) (by intro a; unfold quadraticValue; fun_prop)
    (fun z ↦ (h.quadratic_moments (A z)).integrable)]
  exact integral_congr_ae (ae_of_all _ fun z ↦ h.quadratic_mean _ (fun i j ↦ hm.1.apply j i))

theorem MatrixChoice.quadratic_second (ha : MatrixChoice A) (h : GaussianVector μ X M)
    (hm : M.PosSemidef) (hi : IndepFun X A μ) :
    (∫ ω, quadraticValue (A ω) (X ω) ^ 2 ∂μ) =
      ∫ ω, (A ω * M).trace ^ 2 + quadraticVariance (A ω) M ∂μ := by
  have := h.joint.isProbabilityMeasure
  rw [integral_indep_finite_choice ha.finite ha.measurable h.joint.aemeasurable hi
    (fun a z ↦ quadraticValue a z ^ 2) (by intro a; unfold quadraticValue; fun_prop)
    (fun z ↦ ((h.quadratic_moments (A z)).pow 2).integrable)]
  apply integral_congr_ae
  filter_upwards with z
  have he := variance_eq_sub (h.quadratic_moments (A z) 2 (by simp))
  rw [h.quadratic_mean _ (fun i j ↦ hm.1.apply j i),
    h.quadratic_variance (A z) (fun i j ↦ (ha.symmetric z).apply j i)
      (fun i j ↦ hm.1.apply j i)] at he
  exact (sub_eq_iff_eq_add'.mp he.symm)

end ELU
