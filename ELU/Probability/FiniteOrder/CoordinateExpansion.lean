/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.FiniteOrder.CoordinateProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Finite Hoeffding expansion

Repeated one-coordinate projections decompose any finite sum of
square-integrable local functions without raising the order.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology ENNReal
namespace ELU.FiniteOrder

variable {Ω E ι : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ι → Ω → E}

/-- Components of order at most `d`, indexed by their active sets. -/
def Components (μ : Measure Ω) (W : ι → Ω → E) (d : ℕ)
    (X : Finset ι → Ω → ℝ) : Prop :=
  ∀ s, Atom μ W s (X s) ∧ (d < s.card → X s = 0)

/-- Exact expansion by centered components. -/
def Expands (μ : Measure Ω) (W : ι → Ω → E) (d : ℕ) (f : Ω → ℝ) : Prop :=
  ∃ X, Components μ W d X ∧ ∑ s, X s = f

/-- Finite sums of square-integrable functions of at most `d` coordinates. -/
def LocalSum (μ : Measure Ω) (W : ι → Ω → E) (d : ℕ) (f : Ω → ℝ) : Prop :=
  ∃ (n : ℕ) (s : Fin n → Finset ι) (X : Fin n → Ω → ℝ),
    (∀ i, (s i).card ≤ d ∧ Measurable[info W (s i)] (X i) ∧ MemLp (X i) 2 μ) ∧
    f =ᵐ[μ] ∑ i, X i

variable {s : Finset ι} {d : ℕ} {f g : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem atom_zero : Atom μ W s 0 := by
  refine ⟨MemLp.zero,measurable_const,fun _ _ ↦ ?_⟩
  rw [condExp_zero]

theorem Atom.add (hf : Atom μ W s f) (hg : Atom μ W s g) : Atom μ W s (f + g) := by
  refine ⟨hf.lp.add hg.lp,hf.meas.add hg.meas,fun i hi ↦ ?_⟩
  refine (condExp_add (hf.lp.integrable one_le_two) (hg.lp.integrable one_le_two) _).trans
    (((hf.zero i hi).add (hg.zero i hi)).trans ?_)
  rw [add_zero]

omit [IsProbabilityMeasure μ] in
theorem Atom.expands (hf : Atom μ W s f) (hs : s.card ≤ d) : Expands μ W d f := by
  refine ⟨fun t ↦ if t = s then f else 0,fun t ↦ ?_,by simp⟩
  by_cases e : t = s
  · subst t
    exact ⟨by simpa using hf,fun h ↦ (not_lt.mpr hs h).elim⟩
  simp only [ite_eq_right e]
  exact ⟨atom_zero,fun _ ↦ trivial⟩

theorem Expands.add (hf : Expands μ W d f) (hg : Expands μ W d g) : Expands μ W d (f + g) := by
  obtain ⟨X,hX,rfl⟩ := hf
  obtain ⟨Y,hY,rfl⟩ := hg
  refine ⟨fun t ↦ X t + Y t,fun t ↦ ⟨(hX t).1.add (hY t).1,fun h ↦ ?_⟩,sum_add_distrib⟩
  dsimp only
  rw [(hX t).2 h,(hY t).2 h,add_zero]

/-- Split successively into an omitted-coordinate mean and its residual. -/
theorem Sample.expand (h : Sample μ W) (hs : s.card ≤ d)
    (hm : Measurable[info W s] f) (hf : MemLp f 2 μ) :
    Expands μ W d f := by
  suffices ∀ t : Finset ι, ∀ s : Finset ι, s.card ≤ d → ∀ X : Ω → ℝ,
      Measurable[info W s] X → MemLp X 2 μ →
      (∀ j ∈ s, j ∉ t → μ[X | others W j] =ᵐ[μ] 0) → Expands μ W d X from
    this univ s hs f hm hf fun j _ hj ↦ (hj (mem_univ j)).elim
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro s hs X hm hx hz
    exact (show Atom μ W s X from ⟨hx,hm,fun j hj ↦ hz j hj (notMem_empty _)⟩).expands hs
  | @insert i t _ ih =>
    intro s hs X hm hx hz
    let Y := μ[X | info W (s.erase i)]
    have hy : MemLp Y 2 μ := hx.condExp one_le_two
    have hY : Measurable[info W (s.erase i)] Y := stronglyMeasurable_condExp.measurable
    have he (j) (hj : j ∈ s) (hne : j ≠ i) (ht : j ∉ t) :
        μ[Y | others W j] =ᵐ[μ] 0 :=
      h.erase_zero (hz j hj (by simp [hne,ht]))
    have h₁ := ih (s.erase i) ((card_le_card (erase_subset _ _)).trans hs) Y hY hy
      (fun j hj ↦ he j (mem_erase.mp hj).2 (mem_erase.mp hj).1)
    have h₂ : Expands μ W d (X - Y) := by
      refine ih s hs _ (hm.sub (hY.mono (info_mono (erase_subset _ _)) le_rfl)) (hx.sub hy)
        (fun j hj ht ↦ ?_)
      refine (condExp_sub (hx.integrable one_le_two) (hy.integrable one_le_two) _).trans ?_
      by_cases e : j = i
      · subst j
        have hm' := hY.mono (info_others (notMem_erase _ _)) le_rfl
        rw [condExp_of_stronglyMeasurable (h.le _) hm'.stronglyMeasurable
          (hy.integrable one_le_two)]
        exact ((h.erase i hm (hx.integrable one_le_two)).sub EventuallyEq.rfl).trans
          (by unfold Y; rw [sub_self])
      refine ((hz j hj (by simp [e,ht])).sub (he j hj e ht)).trans ?_
      rw [sub_self]
    simpa using h₂.add h₁

theorem LocalSum.expand (h : Sample μ W) (hf : LocalSum μ W d f) :
    ∃ X, Components μ W d X ∧ f =ᵐ[μ] ∑ s, X s := by
  obtain ⟨n,S,Y,hy,he⟩ := hf
  have hx : Expands μ W d (∑ i, Y i) :=
    sum_induction _ _ (fun _ _ ↦ Expands.add)
      ((atom_zero (s := ∅)).expands (by simp))
      (fun i _ ↦ h.expand (hy i).1 (hy i).2.1 (hy i).2.2)
  obtain ⟨X,hX,e⟩ := hx
  exact ⟨X,hX,e.symm ▸ he⟩

end ELU.FiniteOrder
