/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.Selection.MatrixChoice
public import ELU.Statistics.Selection.BlockAveraging

/-!
# Blocks with an independent finite-valued quadratic coefficient
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix
namespace ELU
variable {Ω I E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {m : ℕ}
  {μ : Measure Ω} {A : Ω → Matrix I I ℝ} {Y : Ω → E}
  {X : Ω → Fin m → I → ℝ} {M : Matrix I I ℝ} {G : Matrix (Fin m) (Fin m) ℝ} {C : ℝ}

theorem MatrixChoice.integral_le [Finite I] [IsProbabilityMeasure μ] (ha : MatrixChoice A)
    (hy : AEMeasurable Y μ) (hi : IndepFun Y A μ)
    (f : Matrix I I ℝ → E → ℝ) (g : Matrix I I ℝ → ℝ) (hf : ∀ a, Measurable (f a))
    (hh : ∀ z, Integrable (fun ω ↦ f (A z) (Y ω)) μ)
    (hb : ∀ z, (∫ ω, f (A z) (Y ω) ∂μ) ≤ g (A z)) :
    (∫ ω, f (A ω) (Y ω) ∂μ) ≤ ∫ ω, g (A ω) ∂μ := by
  rw [integral_indep_finite_choice ha.finite ha.measurable hy hi f hf hh]
  exact integral_mono (ha.moments (fun a ↦ ∫ ω, f a (Y ω) ∂μ)).integrable
    (ha.moments g).integrable hb

/-- Integrate the two conditional moment bounds. The variance on
the right is the random conditional variance of a single column. -/
theorem MatrixChoice.quadratic_block [Fintype I] (ha : MatrixChoice A) (h : GaussianArray μ X M G)
    (hi : IndepFun X A μ) (hm : M.PosSemidef) (hg : G.PosSemidef)
    (hd : ∀ j, G j j = 1) (hs : (∑ i, ∑ j, G i j ^ 2) ≤ (m : ℝ) * C)
    (hn : 0 < m) :
    let Q := fun ω i ↦ quadraticValue (A ω) (X ω i)
    (∫ ω, (sampleMean (Q ω) - (A ω * M).trace) ^ 2 ∂μ) ≤
      C / m * ∫ ω, quadraticVariance (A ω) M ∂μ ∧
    (∫ ω, max 0 (quadraticVariance (A ω) M / 2 - sampleSpread (Q ω)) ∂μ) ≤
      17 * C / m * ∫ ω, quadraticVariance (A ω) M ∂μ := by
  have := h.joint.isProbabilityMeasure
  intro Q
  have hx (a : Matrix I I ℝ) (i) := (h.column i (hd i)).quadratic_moments a 2 (by simp)
  have hh (z) := h.quadratic_block hm (ha.symmetric z) hg hd hs hn
  constructor
  · rw [← integral_const_mul]
    refine ha.integral_le h.joint.aemeasurable hi
      (fun a x ↦ (sampleMean (fun j ↦ quadraticValue a (x j)) - (a * M).trace) ^ 2)
      (fun a ↦ C / m * quadraticVariance a M) ?_ ?_ (fun z ↦ (hh z).1)
    · intro a
      unfold sampleMean quadraticValue
      fun_prop
    · intro z
      exact ((memLp_sampleMean (X := fun i ω ↦ quadraticValue (A z) (X ω i))
        (hx (A z))).sub (memLp_const _)).integrable_sq
  · rw [← integral_const_mul]
    refine ha.integral_le h.joint.aemeasurable hi
      (fun a x ↦ max 0 (quadraticVariance a M / 2 -
        sampleSpread (fun i ↦ quadraticValue a (x i))))
      (fun a ↦ 17 * C / m * quadraticVariance a M) ?_ ?_ (fun z ↦ (hh z).2)
    · intro a
      unfold sampleSpread center sampleMean quadraticValue
      fun_prop
    · intro z
      exact (integrable_const (0 : ℝ)).sup ((integrable_const _).sub
        (sampleSpread_integrable (X := fun ω i ↦ quadraticValue (A z) (X ω i)) (hx (A z))))

end ELU
