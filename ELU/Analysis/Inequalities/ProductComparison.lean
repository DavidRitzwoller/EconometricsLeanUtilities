/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring

/-!
# Comparing two finite products

Use a separate envelope for each position. The error at each position
is bounded by the envelope times a relative tolerance. An envelope
may be zero because the proof does not divide by it.
-/

@[expose] public section
open Finset
namespace ELU

/-- The product error is bounded by the sum of relative tolerances
times the product of the envelopes. -/
theorem norm_prod_sub_prod_le {I 𝕜 : Type*} [NormedField 𝕜]
    (a b : I → 𝕜) (w r : I → ℝ) (ha : ∀ i, ‖a i‖ ≤ w i) (hb : ∀ i, ‖b i‖ ≤ w i)
    (hr : ∀ i, 0 ≤ r i) (he : ∀ i, ‖a i - b i‖ ≤ w i * r i) (S : Finset I) :
    ‖(∏ i ∈ S, a i) - ∏ i ∈ S, b i‖ ≤ (∏ i ∈ S, w i) * ∑ i ∈ S, r i := by
  classical
  have hw (i : I) := (norm_nonneg _).trans (ha i)
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, prod_insert hi, prod_insert hi, sum_insert hi]
    have hs : ‖∏ j ∈ S, b j‖ ≤ ∏ j ∈ S, w j := by
      rw [norm_prod]
      exact prod_le_prod₀ (fun j _ ↦ norm_nonneg _) (fun j _ ↦ hb j)
    rw [show a i * (∏ j ∈ S, a j) - b i * (∏ j ∈ S, b j) =
      a i * ((∏ j ∈ S, a j) - ∏ j ∈ S, b j) + (a i - b i) * (∏ j ∈ S, b j) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact (add_le_add (mul_le_mul (ha i) ih (norm_nonneg _) (hw i))
      (mul_le_mul (he i) hs (norm_nonneg _) (mul_nonneg (hw i) (hr i)))).trans_eq (by ring)

end ELU
