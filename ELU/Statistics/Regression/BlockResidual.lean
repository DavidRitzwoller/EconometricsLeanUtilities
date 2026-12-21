/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.Regression.GaussianRegression
public import ELU.Statistics.Regression.BlockRegression

/-!
# Regression on several columns in a common coordinate system
-/

@[expose] public section
open Matrix MeasureTheory
namespace ELU

variable {I J K D : Type*} [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] [Fintype D] [DecidableEq D] {B : Matrix J J ℝ}

/-- Population residuals, with zero columns at the regressor indices. -/
noncomputable def blockResidual (B : Matrix J J ℝ) (e : K ↪ J) (x : J → I → ℝ) :=
  mixCols (residualMap B e) x

theorem measurable_blockResidual (B : Matrix J J ℝ) (e : K ↪ J) :
    Measurable (blockResidual (I := I) B e) := by
  unfold blockResidual mixCols
  fun_prop

theorem blockResidual_apply (B : Matrix J J ℝ) (e : K ↪ J) (x : J → I → ℝ) (j : J) (i : I) :
    blockResidual B e x j i = x j i - ∑ k, blockPredictor B e j k * x (e k) i := by
  change ((1 - blockPredictor B e * rowSelection e) *ᵥ (fun l ↦ x l i)) j = _
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, rowSelection_apply]
  rfl

theorem blockResidual_selected (hb : B.PosDef) (e : K ↪ J) (x : J → I → ℝ) (k : K) (i : I) :
    blockResidual B e x (e k) i = 0 := by
  have he := congrArg (fun M : Matrix K J ℝ ↦ (M *ᵥ (fun l ↦ x l i)) k)
    (residualMap_selected hb e)
  simp only [← Matrix.mulVec_mulVec, rowSelection_apply, Function.comp_apply,
    Matrix.zero_mulVec, Pi.zero_apply] at he
  exact he

theorem blockResidual_nested (hb : B.PosDef) (e : K ↪ J) (f : D ↪ J)
    (hf : ∀ k, ∃ j, e j = f k) (x : J → I → ℝ) :
    blockResidual B e (blockResidual B f x) = blockResidual B e x := by
  funext j i
  change (residualMap B e *ᵥ (residualMap B f *ᵥ (fun l ↦ x l i))) j =
    (residualMap B e *ᵥ (fun l ↦ x l i)) j
  rw [Matrix.mulVec_mulVec, residualMap_nested hb e f hf]

/-- One selected index as a one-element block. -/
def singletonBlock (j : J) : Fin 1 ↪ J := ⟨fun _ ↦ j, fun _ _ _ ↦ Subsingleton.elim _ _⟩

/-- A singleton unit-variance block gives ordinary coordinate regression. -/
theorem blockResidual_singleton (hb : B.IsHermitian) (p : J) (hp : B p p = 1)
    (x : J → I → ℝ) (j : J) (i : I) :
    blockResidual B (singletonBlock p) x j i = regressCols B p id x j i := by
  have he : B.submatrix (singletonBlock p) (singletonBlock p) = 1 := by
    ext k l
    rw [Subsingleton.elim k l, Matrix.one_apply_eq]
    exact hp
  rw [blockResidual_apply, Fin.sum_univ_one, blockPredictor, he, inv_one,
    Matrix.mul_one, mul_rowSelection_transpose]
  change x j i - B j p * x p i = x j i - B p j * x p i
  rw [show B j p = B p j by simpa using hb.apply p j]

end ELU
