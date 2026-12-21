/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.Regression.BlockResidual
public import ELU.Statistics.Regression.IndependentColumnMaps

/-!
# Gaussian regression on a block and on nested blocks
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix
namespace ELU

variable {Ω I J K D : Type*} [MeasurableSpace Ω] [Finite I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] [Fintype D] [DecidableEq D] {μ : Measure Ω}
  {X : Ω → J → I → ℝ} {A : Matrix I I ℝ} {B : Matrix J J ℝ}

/-- The residual array has the Schur complement column covariance. It is
independent of all the selected columns jointly. -/
theorem GaussianArray.block_regression (h : GaussianArray μ X A B)
    (hb : B.PosDef) (e : K ↪ J) :
    GaussianArray μ (fun ω ↦ blockResidual B e (X ω)) A (residualMap B e * B) ∧
      IndepFun (fun ω ↦ blockResidual B e (X ω)) (fun ω ↦ fun k ↦ X ω (e k)) μ := by
  have he : (fun ω ↦ fun k ↦ X ω (e k)) = (fun ω ↦ mixCols (rowSelection e) (X ω)) := by
    funext ω k i
    exact (congrFun (rowSelection_apply e (fun j ↦ X ω j i)) k).symm
  rw [he]
  have hg := h.cols (residualMap B e)
  rw [residualMap_cov hb] at hg
  exact ⟨hg, h.indep_col_maps (residualMap_cross hb e)⟩

/-- Comparing regressions on nested sets does not restore any dependence
on the smaller regressor block. -/
theorem GaussianArray.indep_nested_regressions (h : GaussianArray μ X A B)
    (hb : B.PosDef) (e : K ↪ J) (f : D ↪ J) (hf : ∀ k, ∃ j, e j = f k) :
    IndepFun (fun ω ↦ (blockResidual B f (X ω), blockResidual B e (X ω)))
      (fun ω ↦ fun k ↦ X ω (f k)) μ := by
  have hi := (h.block_regression hb f).2.comp
    (measurable_id.prodMk (measurable_blockResidual (I := I) B e)) measurable_id
  simpa only [Function.comp_def, id_eq, blockResidual_nested hb e f hf] using hi

end ELU
