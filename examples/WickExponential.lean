import ELU.Probability.Gaussian.Chaos.WickExponential
import ELU.Probability.Gaussian.Chaos.GramIsometry

open ELU Real MeasureTheory Matrix
open scoped RealInnerProductSpace

-- Orthogonality to every real tilt implies that an L² function vanishes.
example {I : Type*} [Fintype I] (f : Lp ℝ 2 (whiteGaussian I))
    (h : ∀ t, ⟪wickVector t, f⟫ = 0) : f = 0 := by
  have hu : f ∈ (Submodule.span ℝ (Set.range (wickVector (I := I))))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨t,rfl⟩ := hx; exact h t
    | zero => simp
    | add _ _ _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul _ _ _ ha => rw [real_inner_smul_left, ha, mul_zero]
  rw [Submodule.topologicalClosure_eq_top_iff.mp (wickVector_total I)] at hu
  exact hu
