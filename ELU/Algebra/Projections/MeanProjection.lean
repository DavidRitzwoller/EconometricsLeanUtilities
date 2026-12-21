/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.Centering
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projection onto constant vectors
-/

@[expose] public section
open Matrix Finset
namespace ELU

variable {n : ℕ}

noncomputable def meanProjection (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  .of fun _ _ ↦ 1 / n

theorem meanProjection_hermitian (n : ℕ) : (meanProjection n).IsHermitian := by
  ext i j
  rfl

theorem meanProjection_mulVec (x : Fin n → ℝ) (i : Fin n) :
    (meanProjection n *ᵥ x) i = sampleMean x := by
  simp only [Matrix.mulVec, dotProduct, meanProjection, Matrix.of_apply, ← Finset.mul_sum,
    sampleMean]
  ring

theorem meanProjection_psd (n : ℕ) : (meanProjection n).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (meanProjection_hermitian _) fun x ↦ ?_
  simp only [star_trivial, dotProduct, meanProjection_mulVec, ← Finset.sum_mul, sampleMean]
  rw [← mul_div_assoc, ← sq]
  positivity

end ELU
