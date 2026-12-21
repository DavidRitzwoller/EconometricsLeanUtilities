/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Asymptotics.StochasticOrder.ProbabilityFilter
public import ELU.Asymptotics.StochasticOrder.StochasticMoment
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Linarith

/-!
# Probability limits from first and second moments
-/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace ELU

variable {T : Type*} {Ω : T → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : (i : T) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  {l : Filter T} {X : (i : T) → Ω i → ℝ} {c : ℝ}

theorem tendsto_probabilityFilter_of_events
    (h : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
      EventBound μ l δ (fun i x ↦ |X i x - c| ≤ ε)) :
    Tendsto (fun x ↦ X x.1 x.2) (probabilityFilter μ l) (𝓝 c) := by
  apply (tendsto_probabilityFilter_iff μ l).mpr
  intro ε he
  rw [tendsto_order]
  refine ⟨fun _ hu ↦ Eventually.of_forall fun _ ↦ hu.trans_le measureReal_nonneg, ?_⟩
  intro δ hd
  have h1 := h ε he (δ / 2) (half_pos hd)
  unfold EventBound at h1
  simp only [not_le] at h1
  exact h1.mono fun _ ht ↦ ht.trans_lt (half_lt_self hd)

theorem tendsto_probabilityFilter_of_first
    (hi : ∀ᶠ i in l, Integrable (fun x ↦ |X i x|) (μ i))
    (hm : Tendsto (fun i ↦ ∫ x, |X i x| ∂μ i) l (𝓝 0)) :
    Tendsto (fun x ↦ X x.1 x.2) (probabilityFilter μ l) (𝓝 0) := by
  refine tendsto_probabilityFilter_of_events fun ε he δ hd ↦ ?_
  simp only [sub_zero]
  exact eventBound_markov (Eventually.of_forall fun _ ↦ he)
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ abs_nonneg _) hi
    ((hm.eventually (gt_mem_nhds (mul_pos hd he))).mono fun _ h ↦ le_of_lt h)

theorem tendsto_probabilityFilter_of_square
    (hi : ∀ᶠ i in l, Integrable (fun x ↦ X i x ^ 2) (μ i))
    (hm : Tendsto (fun i ↦ ∫ x, X i x ^ 2 ∂μ i) l (𝓝 0)) :
    Tendsto (fun x ↦ X x.1 x.2) (probabilityFilter μ l) (𝓝 0) := by
  refine tendsto_probabilityFilter_of_events fun ε he δ hd ↦ ?_
  simp only [sub_zero]
  exact eventBound_square (Eventually.of_forall fun _ ↦ he) hi
    ((hm.eventually (gt_mem_nhds (mul_pos hd (sq_pos_of_pos he)))).mono fun _ h ↦ le_of_lt h)

theorem tendsto_probabilityFilter_of_variance
    (hi : ∀ᶠ i in l, MemLp (X i) 2 (μ i))
    (hm : Tendsto (fun i ↦ ∫ x, X i x ∂μ i) l (𝓝 c))
    (hv : Tendsto (fun i ↦ Var[X i; μ i]) l (𝓝 0)) :
    Tendsto (fun x ↦ X x.1 x.2) (probabilityFilter μ l) (𝓝 c) := by
  let m := fun i ↦ ∫ x, X i x ∂μ i
  have hz := tendsto_probabilityFilter_of_square (X := fun i x ↦ X i x - m i) (μ := μ) (l := l)
    (hi.mono fun i h ↦ (h.sub (memLp_const (m i))).integrable_sq)
    (hv.congr' (hi.mono fun _ h ↦ variance_eq_integral h.aemeasurable))
  have ht := hz.add (hm.comp (probabilityFilter_index μ l))
  simpa only [Function.comp_def, m, sub_add_cancel, zero_add] using ht

end ELU
