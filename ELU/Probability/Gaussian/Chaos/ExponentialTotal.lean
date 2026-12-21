/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Chaos.LaplaceUniqueness
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Totality of exponential vectors in real L²
-/

@[expose] public section
open MeasureTheory Real
open scoped RealInnerProductSpace
namespace ELU

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  {μ : Measure E} [IsFiniteMeasure μ]

/-- It suffices for the family to contain a nonzero scalar multiple
of every exponential of a continuous linear functional. -/
theorem exponential_total {v : T → Lp ℝ 2 μ}
    (h : ∀ L : StrongDual ℝ E, ∃ (t : T) (c : ℝ), v t =ᵐ[μ] fun x ↦ exp (L x - c)) :
    (Submodule.span ℝ (Set.range v)).topologicalClosure = ⊤ := by
  have hp (L : StrongDual ℝ E) :
      ∃ (t : T) (c : ℝ), (fun x ↦ exp (L x)) =ᵐ[μ] fun x ↦ c * v t x := by
    obtain ⟨t,c,ht⟩ := h L
    refine ⟨t,exp c,?_⟩
    filter_upwards [ht] with x hx
    simp only [hx, ← exp_add, add_sub_cancel]
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro g hg
  rw [Submodule.mem_orthogonal] at hg
  apply Lp.ext
  refine Filter.EventuallyEq.trans (ae_zero_of_laplace (Lp.memLp g) (fun L ↦ ?_) fun L ↦ ?_)
    (Lp.coeFn_zero _ _ _).symm
  · obtain ⟨t,c,ht⟩ := hp L
    exact ((Lp.memLp (v t)).const_mul c).ae_eq ht.symm
  · obtain ⟨t,c,ht⟩ := hp L
    have ho := hg (v t) (Submodule.subset_span (Set.mem_range_self _))
    rw [L2.inner_def] at ho
    simp only [RCLike.inner_apply, conj_trivial] at ho
    calc
      _ = ∫ x, c * (g x * v t x) ∂μ := by
        apply integral_congr_ae
        filter_upwards [ht] with x hx
        rw [hx, mul_left_comm]
      _ = 0 := by rw [integral_const_mul, ho, mul_zero]

end ELU
