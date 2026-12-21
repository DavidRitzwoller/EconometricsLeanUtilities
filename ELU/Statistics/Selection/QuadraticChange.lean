/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.Selection.MatrixChoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Squared cost of changing a quadratic coefficient
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Finset
namespace ELU
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
  {μ : Measure Ω} {X : Ω → I → ℝ} {A B M : Matrix I I ℝ}

/-- Mean square of a centered Gaussian quadratic form before subtracting
its trace. -/
noncomputable def quadraticCost (A M : Matrix I I ℝ) : ℝ :=
  (A * M).trace ^ 2 + quadraticVariance A M

theorem quadraticCost_nonneg (hm : M.PosSemidef) (ha : A.IsHermitian) :
    0 ≤ quadraticCost A M := add_nonneg (sq_nonneg _) (quadraticVariance_nonneg hm ha)

theorem quadraticVariance_change (hm : M.PosSemidef) (ha : A.IsHermitian) (hb : B.IsHermitian) :
    quadraticVariance A M ≤ 2 * quadraticVariance B M + 2 * quadraticVariance (A - B) M := by
  have ht := quadraticVariance_nonneg hm ((ha.sub hb).sub hb)
  simp only [quadraticVariance, Matrix.sub_mul, Matrix.mul_sub, trace_sub] at ht ⊢
  linarith only [ht]

theorem quadraticCost_comm (A B M : Matrix I I ℝ) :
    quadraticCost (A - B) M = quadraticCost (B - A) M := by
  simp only [quadraticCost, quadraticVariance, Matrix.sub_mul, Matrix.mul_sub, trace_sub]
  ring

theorem quadraticVariance_le_cost (A M : Matrix I I ℝ) :
    quadraticVariance A M ≤ quadraticCost A M := le_add_of_nonneg_left (sq_nonneg _)

theorem quadraticValue_sub (A B : Matrix I I ℝ) (z : I → ℝ) :
    quadraticValue (A - B) z = quadraticValue A z - quadraticValue B z := by
  simp only [quadraticValue, Matrix.sub_apply, sub_mul, sum_sub_distrib]

theorem MatrixChoice.quadratic_difference {D F : Ω → Matrix I I ℝ}
    (hd : MatrixChoice D) (hf : MatrixChoice F) (h : GaussianVector μ X M)
    (hm : M.PosSemidef) (hi : IndepFun X (fun ω ↦ D ω - F ω) μ) :
    (∫ ω, (quadraticValue (D ω) (X ω) - quadraticValue (F ω) (X ω)) ^ 2 ∂μ) =
      ∫ ω, quadraticCost (D ω - F ω) M ∂μ := by
  simp_rw [← quadraticValue_sub]
  exact (hd.sub hf).quadratic_second h hm hi

end ELU
