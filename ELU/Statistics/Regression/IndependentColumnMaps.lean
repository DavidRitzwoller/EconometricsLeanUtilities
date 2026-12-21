/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Arrays.GaussianBlocks

/-!
# Independent linear images of the columns of a Gaussian array
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix
namespace ELU

variable {Ω I J K D : Type*} [MeasurableSpace Ω] [Finite I] [Fintype J]
  [Finite K] [Finite D] {μ : Measure Ω} {X : Ω → J → I → ℝ}
  {A : Matrix I I ℝ} {B : Matrix J J ℝ}

/-- Two linear operations on the same columns are independent when the
transformed cross covariance vanishes. No rank hypothesis is needed. -/
theorem GaussianArray.indep_col_maps (h : GaussianArray μ X A B)
    {L : Matrix K J ℝ} {R : Matrix D J ℝ} (hc : L * B * Rᵀ = 0) :
    IndepFun (fun ω ↦ mixCols L (X ω)) (fun ω ↦ mixCols R (X ω)) μ := by
  let W : Matrix (K ⊕ D) J ℝ := Matrix.of (Sum.elim L R)
  have hz (k : K) (d : D) : (W * B * Wᵀ) (.inl k) (.inr d) = 0 := by
    have h0 := congrArg (fun M : Matrix K D ℝ ↦ M k d) hc
    simp only [Matrix.mul_apply, transpose_apply, Matrix.zero_apply] at h0 ⊢
    exact h0
  have hi := (h.cols W).transpose.indep_rows Sum.inl Sum.inr hz
  let u (x : I × K → ℝ) : K → I → ℝ := fun k i ↦ x (i,k)
  let v (x : I × D → ℝ) : D → I → ℝ := fun d i ↦ x (i,d)
  exact hi.comp (show Measurable u by unfold u; fun_prop)
    (show Measurable v by unfold v; fun_prop)

end ELU
