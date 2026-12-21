/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Chaos.GramIsometry
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Bounds from a series on a total family

A series for a linear functional is needed only on the generating
vectors. Its sum bound passes to the ambient space by continuity.
-/

@[expose] public section
namespace ELU

variable {T E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem total_series_bound {v : T → E}
    (hv : (Submodule.span ℝ (Set.range v)).topologicalClosure = ⊤)
    (A : E →L[ℝ] ℝ) (B : E →L[ℝ] F) (g : ℕ → F →ₗ[ℝ] ℝ) {r : ℝ}
    (h : ∀ t, HasSum (fun j ↦ g j (B (v t))) (A (v t)))
    (hb : ∀ y a, HasSum (fun j ↦ g j y) a → |a| ≤ r * ‖y‖)
    (x : E) : |A x| ≤ r * ‖B x‖ := by
  refine (dense_linearCombination hv).induction_on (p := fun z ↦ |A z| ≤ r * ‖B z‖) x
    (isClosed_le A.continuous.abs (continuous_const.mul B.continuous.norm)) fun f ↦ ?_
  apply hb
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, smul_eq_mul]
  exact hasSum_sum fun t _ ↦ (h t).mul_left (f t)

end ELU
