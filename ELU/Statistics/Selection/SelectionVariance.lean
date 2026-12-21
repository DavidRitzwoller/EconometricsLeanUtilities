/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.Selection.SelectionMatrix
public import ELU.Algebra.Matrices.QuadraticSpectralBounds

/-!
# Variance controlled by expected counts and disagreements
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped symmDiff
namespace ELU

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {U V : I → I → Set Ω}
  {A B : Ω → Matrix I I ℝ} {M : Matrix I I ℝ} {C : ℝ}

theorem MatrixChoice.expected_variance_upper (ha : MatrixChoice A) (hm : EuclideanBound M C) :
    (∫ ω, quadraticVariance (A ω) M ∂μ) ≤ 2 * C ^ 2 *
      ∑ i, ∑ j, ∫ ω, A ω i j ^ 2 ∂μ := by
  have hi (i j) := (ha.moments (μ := μ) (fun a ↦ a i j ^ 2)).integrable
  have hr (i) : Integrable (fun ω ↦ ∑ j, A ω i j ^ 2) μ :=
    integrable_finsetSum _ fun j _ ↦ hi i j
  have he := integral_mono (ha.moments (μ := μ) (fun a ↦ quadraticVariance a M)).integrable
    ((integrable_finsetSum _ fun i _ ↦ hr i).const_mul (2 * C ^ 2))
    (fun ω ↦ quadraticVariance_upper (A ω) hm)
  rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦ hr i)] at he
  exact he.trans_eq (by
    congr 1
    exact sum_congr rfl fun i _ ↦ integral_finsetSum _ (fun j _ ↦ hi i j))

omit [Fintype I] in
theorem SelectionMatrix.entry_sq (ha : SelectionMatrix A U) (ω : Ω) (i j : I) :
    A ω i j ^ 2 = A ω i j := by
  rw [ha.entry]
  by_cases h : ω ∈ U i j <;> simp [h]

omit [Fintype I] in
theorem SelectionMatrix.change_sq (ha : SelectionMatrix A U) (hb : SelectionMatrix B V)
    (ω : Ω) (i j : I) :
    (A ω - B ω) i j ^ 2 = (U i j ∆ V i j).indicator 1 ω := by
  rw [Matrix.sub_apply, ha.entry, hb.entry]
  by_cases h : ω ∈ U i j <;> by_cases k : ω ∈ V i j <;>
    simp [Set.mem_symmDiff, h, k]

theorem SelectionMatrix.expected_variance (ha : SelectionMatrix A U) (hm : EuclideanBound M C) :
    (∫ ω, quadraticVariance (A ω) M ∂μ) ≤
      2 * C ^ 2 * ∑ i, ∑ j, μ.real (U i j) := by
  simpa only [ha.entry_sq, ha.entry_mean] using ha.choice.expected_variance_upper (μ := μ) hm

theorem SelectionMatrix.expected_change (ha : SelectionMatrix A U) (hb : SelectionMatrix B V)
    (hm : EuclideanBound M C) :
    (∫ ω, quadraticVariance (A ω - B ω) M ∂μ) ≤
      2 * C ^ 2 * ∑ i, ∑ j, μ.real (U i j ∆ V i j) := by
  refine ((ha.choice.sub hb.choice).expected_variance_upper hm).trans_eq ?_
  congr 1
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  simp_rw [ha.change_sq hb]
  exact integral_indicator_one ((ha.event i j).symmDiff (hb.event i j))

end ELU
