/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Literature.MuirheadDirection.Theorem
import Mathlib.Tactic.Linarith

/-!
# Upper bound on an even moment of a direction in a subspace
-/

@[expose] public section
open Matrix MeasureTheory Finset
open scoped Matrix
namespace ELU

variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
  {μ : Measure Ω} {X : Ω → I → ℝ} {P : Matrix I I ℝ}

/-- The product of moment factors is bounded termwise by the moment
order divided by the dimension. -/
theorem GaussianVector.direction_moment_le (h : GaussianVector μ X P)
    (hs : Pᵀ = P) (hp : P * P = P) (ht : 0 < ∑ i, P i i)
    (v : I → ℝ) (q : ℕ) :
    (∫ ω, (v ⬝ᵥ unitDirection (X ω)) ^ (2 * q) ∂μ) ≤
      ((v ⬝ᵥ (P *ᵥ v)) * (2 * q / ∑ i, P i i)) ^ q := by
  have hn : 0 ≤ v ⬝ᵥ (P *ᵥ v) := by
    have he : (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ v) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hs, mulVec_mulVec, hp, dotProduct_comm]
    rw [← he]
    exact sum_nonneg fun _ _ ↦ mul_self_nonneg _
  rw [muirhead_direction_moments _ _ h hs hp ht, mul_pow]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hn q)
  calc
    _ ≤ ∏ _j ∈ range q, (2 * (q : ℝ) / ∑ i, P i i) := by
      apply prod_le_prod₀
      · intro i hi
        positivity
      intro i hi
      have hi' : (i : ℝ) + 1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hi)
      exact div_le_div₀ (by positivity) (by linarith) ht (by simp)
    _ = _ := by rw [prod_const, card_range]

end ELU
