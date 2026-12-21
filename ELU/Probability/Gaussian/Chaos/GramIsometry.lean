/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Isometry from a total family

A map between two families preserving their Gram matrices extends
isometrically from the closed span of the first family.
-/

@[expose] public section
open scoped RealInnerProductSpace
namespace ELU

variable {T E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem dense_linearCombination {v : T → E}
    (hv : (Submodule.span ℝ (Set.range v)).topologicalClosure = ⊤) :
    DenseRange (Finsupp.linearCombination ℝ v) := by
  change Dense (↑(LinearMap.range (Finsupp.linearCombination ℝ v)) : Set E)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Finsupp.range_linearCombination, hv]

/-- No linear independence or countability of the generating set is required. -/
theorem isometry_of_total_gram [CompleteSpace F] {v : T → E} {w : T → F}
    (hv : (Submodule.span ℝ (Set.range v)).topologicalClosure = ⊤)
    (h : ∀ s t, ⟪w s, w t⟫ = ⟪v s, v t⟫) :
    ∃ U : E →ₗᵢ[ℝ] F, ∀ t, U (v t) = w t := by
  have hn (x : T →₀ ℝ) :
      ‖Finsupp.linearCombination ℝ w x‖ = ‖Finsupp.linearCombination ℝ v x‖ := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner (Finsupp.linearCombination ℝ v x)]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, h]
  refine ⟨(Finsupp.linearCombination ℝ w).extendOfIsometry (dense_linearCombination hv) hn,
    fun t ↦ ?_⟩
  have ht := (Finsupp.linearCombination ℝ w).extendOfIsometry_eq (dense_linearCombination hv)
    hn (Finsupp.single t 1)
  rw [Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_single, one_smul] at ht
  exact ht

/-- Extend an identity from a total family by continuity and linearity. -/
theorem total_ext {v : T → E}
    (hv : (Submodule.span ℝ (Set.range v)).topologicalClosure = ⊤)
    {A B : E →L[ℝ] F} (h : ∀ t, A (v t) = B (v t)) (x : E) : A x = B x := by
  refine (dense_linearCombination hv).induction_on (p := fun z ↦ A z = B z) x
    (isClosed_eq A.continuous B.continuous) fun a ↦ ?_
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, h]

end ELU
