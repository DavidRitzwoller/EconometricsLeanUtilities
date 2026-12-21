/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Simultaneous probability bounds for arrays

The sample space may vary with the row. Each event bound specifies
an eventual upper bound on the probability of failure. The use of
outer probability allows pointwise comparisons without additional
measurability hypotheses.
-/

@[expose] public section
open Filter MeasureTheory Finset
namespace ELU

variable {T : Type*} {Ω : T → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : (i : T) → Measure (Ω i)} {l : Filter T} {ε δ : ℝ}
  {p q : (i : T) → Ω i → Prop}

/-- For sufficiently late rows the probability of failure is at most ε. -/
def EventBound (μ : (i : T) → Measure (Ω i)) (l : Filter T) (ε : ℝ)
    (p : (i : T) → Ω i → Prop) : Prop :=
  ∀ᶠ i in l, (μ i).real {ω | ¬ p i ω} ≤ ε

theorem EventBound.weaken (h : EventBound μ l ε p) (he : ε ≤ δ) :
    EventBound μ l δ p :=
  Filter.Eventually.mono h fun _ hi ↦ hi.trans he

theorem eventBound_of_eventually (he : 0 ≤ ε) (hp : ∀ᶠ i in l, ∀ ω, p i ω) :
    EventBound μ l ε p := by
  unfold EventBound
  filter_upwards [hp] with i hi
  simpa [hi] using he

variable [∀ i, IsProbabilityMeasure (μ i)]

theorem EventBound.imp (h : EventBound μ l ε p)
    (hp : ∀ᶠ i in l, ∀ ω, p i ω → q i ω) : EventBound μ l ε q := by
  unfold EventBound at *
  filter_upwards [h,hp] with i hi hh
  exact le_trans (measureReal_mono fun ω hω ↦ mt (hh ω) hω) hi

theorem EventBound.inter (hp : EventBound μ l ε p) (hq : EventBound μ l δ q) :
    EventBound μ l (ε + δ) (fun i ω ↦ p i ω ∧ q i ω) := by
  unfold EventBound at *
  filter_upwards [hp,hq] with i hi hj
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add hi hj))
  exact fun _ h ↦ not_and_or.mp h

theorem EventBound.both (hp : EventBound μ l (ε / 2) p)
    (hq : EventBound μ l (ε / 2) q) :
    EventBound μ l ε (fun i ω ↦ p i ω ∧ q i ω) :=
  (hp.inter hq).weaken (by linarith)

theorem eventBound_all {J : Type*} [Fintype J] [Nonempty J]
    {P : J → (i : T) → Ω i → Prop}
    (h : ∀ j, EventBound μ l (ε / Fintype.card J) (P j)) :
    EventBound μ l ε (fun i ω ↦ ∀ j, P j i ω) := by
  unfold EventBound at *
  filter_upwards [eventually_all.mpr h] with i hi
  have hu := measureReal_iUnion_fintype_le (μ := μ i) (fun j ↦ {ω | ¬ P j i ω})
  have hb := sum_le_sum (s := univ) fun j _ ↦ hi j
  have hcard : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hcard.ne'] at hb
  refine le_trans (measureReal_mono ?_) (hu.trans hb)
  intro ω hω
  exact Set.mem_iUnion.mpr (not_forall.mp hω)

end ELU
