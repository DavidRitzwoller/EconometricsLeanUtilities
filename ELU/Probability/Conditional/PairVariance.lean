/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Probability.Moments.Variance
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Variance of an average over all ordered pairs
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset
namespace ELU

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω} [IsFiniteMeasure μ]
  {X : I → I → Ω → ℝ}

/-- Expand each coordinate in the average, allowing arbitrary dependence. -/
theorem variance_pair_average (h : ∀ i j, MemLp (X i j) 2 μ) :
    Var[fun ω ↦ (∑ i, ∑ j, X i j ω) / (Fintype.card I : ℝ) ^ 2; μ] =
      (∑ i, ∑ j, ∑ k, ∑ l, cov[X i j, X k l; μ]) / (Fintype.card I : ℝ) ^ 4 := by
  have hv := variance_fun_sum (X := fun p : I × I ↦ X p.1 p.2) (fun p ↦ h p.1 p.2)
  simp only [Fintype.sum_prod_type] at hv
  simp only [div_eq_mul_inv]
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, variance_mul_const, hv, inv_pow]

end ELU
