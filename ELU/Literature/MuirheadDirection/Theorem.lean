/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Literature.MuirheadDirection.Statement
public import ELU.Literature.MuirheadDirection.Recursion
import Mathlib.Tactic.FieldSimp

/-!
# Even moments of a Gaussian direction in a subspace

Muirhead (1982), Theorems 1.5.6 and 1.5.7(ii). Evaluate the moments
of the rank-one quadratic form by iterating their recursion.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped Matrix
namespace ELU

/-- The rank-one moment product on the range of the covariance projector. -/
theorem muirhead_direction_moments (Ω I : Type*) [MeasurableSpace Ω] [Fintype I] :
    GaussianDirectionMoments Ω I := by
  classical
  intro μ X P h hs hp ht v q
  have := h.joint.isProbabilityMeasure
  have hu := h.direction hs hp ht
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, prod_range_succ, pow_succ (v ⬝ᵥ _)]
    have hd : 0 < (∑ i, P i i) + 2 * (q : ℝ) := by positivity
    have he := hu.recursion v q
    rw [ih] at he
    apply mul_left_cancel₀ hd.ne'
    rw [he]
    field_simp

end ELU
