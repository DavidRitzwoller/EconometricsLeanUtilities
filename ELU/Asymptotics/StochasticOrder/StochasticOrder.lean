/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Asymptotics.StochasticOrder.EventBound
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stochastic order on varying sample spaces

For each positive error probability a single positive multiple of
the rate suffices on all late rows. Rates may tend to zero and the
underlying index need not be a natural number.
-/

@[expose] public section
open MeasureTheory Filter Finset
namespace ELU

variable {T : Type*} {Ω : T → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : (i : T) → Measure (Ω i)} {l : Filter T} {X Y : (i : T) → Ω i → ℝ}
  {a b : T → ℝ}

/-- The usual O in probability, using outer probabilities for arbitrary
functions. On measurable variables this is ordinary tail probability. -/
def IsBigOp (μ : (i : T) → Measure (Ω i)) (l : Filter T) (X : (i : T) → Ω i → ℝ)
    (a : T → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ EventBound μ l ε (fun i ω ↦ |X i ω| ≤ K * |a i|)

theorem isBigOp_iff :
    IsBigOp μ l X a ↔ ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ i in l, (μ i).real {ω | K * |a i| < |X i ω|} ≤ ε := by
  simp only [IsBigOp, EventBound, not_le]

theorem isBigOp_of_bound {K : ℝ} (hK : 0 < K)
    (h : ∀ᶠ i in l, ∀ ω, |X i ω| ≤ K * |a i|) : IsBigOp μ l X a :=
  fun _ hε ↦ ⟨K,hK,eventBound_of_eventually hε.le h⟩

variable [∀ i, IsProbabilityMeasure (μ i)]

theorem IsBigOp.mono (h : IsBigOp μ l X a)
    (hX : ∀ᶠ i in l, ∀ ω, |Y i ω| ≤ |X i ω|) (ha : ∀ᶠ i in l, |a i| ≤ |b i|) :
    IsBigOp μ l Y b := by
  intro ε hε
  obtain ⟨K,hK,hb⟩ := h ε hε
  refine ⟨K,hK,hb.imp ?_⟩
  filter_upwards [hX,ha] with i hi hai ω hw
  exact (hi ω).trans (hw.trans (mul_le_mul_of_nonneg_left hai hK.le))

theorem IsBigOp.add (hX : IsBigOp μ l X a) (hY : IsBigOp μ l Y a) :
    IsBigOp μ l (fun i ω ↦ X i ω + Y i ω) a := by
  intro ε hε
  obtain ⟨K,hK,h₁⟩ := hX _ (half_pos hε)
  obtain ⟨L,hL,h₂⟩ := hY _ (half_pos hε)
  refine ⟨K + L,add_pos hK hL,(h₁.both h₂).imp (Eventually.of_forall fun i ω h ↦ ?_)⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add h.1 h.2)

theorem IsBigOp.mul (hX : IsBigOp μ l X a) (hY : IsBigOp μ l Y b) :
    IsBigOp μ l (fun i ω ↦ X i ω * Y i ω) (fun i ↦ a i * b i) := by
  intro ε hε
  obtain ⟨K,hK,h₁⟩ := hX _ (half_pos hε)
  obtain ⟨L,hL,h₂⟩ := hY _ (half_pos hε)
  refine ⟨K * L,mul_pos hK hL,(h₁.both h₂).imp (Eventually.of_forall fun i ω h ↦ ?_)⟩
  rw [abs_mul, abs_mul]
  exact (mul_le_mul h.1 h.2 (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem IsBigOp.uniform {J : Type*} [Finite J] [Nonempty J]
    {F : J → (i : T) → Ω i → ℝ} {r : J → T → ℝ}
    (h : ∀ j, IsBigOp μ l (F j) (r j)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ EventBound μ l ε (fun i ω ↦ ∀ j, |F j i ω| ≤ K * |r j i|) := by
  let := Fintype.ofFinite J
  have hcard : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  choose C hC hh using fun j ↦ h j _ (div_pos hε hcard)
  obtain ⟨k,_,hk⟩ := univ.exists_max_image C univ_nonempty
  refine ⟨C k, hC k, eventBound_all (P := fun j i ω ↦ |F j i ω| ≤ C k * |r j i|) ?_⟩
  intro j
  exact (hh j).imp (Eventually.of_forall fun i ω hj ↦ hj.trans
    (mul_le_mul_of_nonneg_right (hk j (mem_univ j)) (abs_nonneg _)))

/-- A data-dependent choice may use the same observations as the
scores. The scale here is deterministic and common to all choices. -/
theorem IsBigOp.select {J : Type*} [Finite J] [Nonempty J]
    {F : J → (i : T) → Ω i → ℝ} (h : ∀ j, IsBigOp μ l (F j) a)
    (j : (i : T) → Ω i → J) : IsBigOp μ l (fun i ω ↦ F (j i ω) i ω) a := by
  intro ε hε
  obtain ⟨K,hK,hb⟩ := IsBigOp.uniform (r := fun _ ↦ a) h hε
  exact ⟨K,hK,hb.imp (Eventually.of_forall fun i ω hw ↦ hw (j i ω))⟩

end ELU
