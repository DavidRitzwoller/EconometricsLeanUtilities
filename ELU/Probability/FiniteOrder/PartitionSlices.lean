/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.FiniteOrder.SeparateBilinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Slices of centered coordinate expansions

A single slice retains the distinguished coordinate and the background.
A double slice requires one additional site from the opposite group.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology ENNReal
namespace ELU.FiniteOrder

variable {Ω E ι : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ι → Ω → E}

/-- Active supports of size at most four containing the distinguished site. -/
structure Active (μ : Measure Ω) (W : ι → Ω → E)
    (X : ι → Finset ι → Ω → ℝ) : Prop where
  atom : ∀ i s, Atom μ W s (X i s)
  site : ∀ i s, X i s ≠ 0 → i ∈ s
  order : ∀ i s, X i s ≠ 0 → s.card ≤ 4

/-- Recover the vector from its components. -/
noncomputable def total (X : ι → Finset ι → Ω → ℝ) (i : ι) := ∑ s, X i s

/-- Sites shared by both blocks. -/
def background (χ : ι → Fin 3) := univ.filter fun i ↦ χ i = 2

/-- Condition for a single slice. -/
def OneSite (χ : ι → Fin 3) (a : Fin 3) (i : ι) (s : Finset ι) :=
  χ i = a ∧ ∀ l ∈ s, l = i ∨ χ l = 2

/-- Condition for a double slice. -/
def TwoSites (χ : ι → Fin 3) (a b : Fin 3) (i k : ι) (s : Finset ι) :=
  χ i = a ∧ χ k = b ∧ k ∈ s ∧ ∀ l ∈ s, l = i ∨ l = k ∨ χ l = 2

open Classical in
/-- A selected subcollection of the expansion. -/
noncomputable def select (X : ι → Finset ι → Ω → ℝ) (i : ι) (p : Finset ι → Prop) :=
  ∑ s ∈ univ.filter p, X i s

/-- Restrict to one site and the background. -/
noncomputable def single (X : ι → Finset ι → Ω → ℝ) (χ : ι → Fin 3) (a : Fin 3) (i : ι) :=
  select X i (OneSite χ a i)

/-- Restrict to a pair and the background, retaining only the interaction. -/
noncomputable def double (X : ι → Finset ι → Ω → ℝ) (χ : ι → Fin 3) (a b : Fin 3) (i k : ι) :=
  select X i (TwoSites χ a b i k)

variable {X : ι → Finset ι → Ω → ℝ} {χ : ι → Fin 3} {a b : Fin 3}
    {i k : ι} {p : Finset ι → Prop}

omit [IsProbabilityMeasure μ] in
theorem Active.lp (hx : Active μ W X) (i : ι) (p : Finset ι → Prop) :
    MemLp (select X i p) 2 μ := memLp_finsetSum' _ fun s _ ↦ (hx.atom i s).lp

omit [IsProbabilityMeasure μ] in
theorem Active.total_lp (hx : Active μ W X) (i : ι) :
    MemLp (total X i) 2 μ := memLp_finsetSum' _ fun s _ ↦ (hx.atom i s).lp

omit [IsProbabilityMeasure μ] in
theorem Active.support (hx : Active μ W X) {t : Finset ι} (hp : ∀ s, p s → s ⊆ t) :
    Measurable[info W t] (select X i p) := by
  classical
  exact sum_induction _ _ (fun _ _ ↦ Measurable.add) measurable_const fun s hs ↦
    (hx.atom i s).meas.mono (info_mono (hp s (mem_filter.mp hs).2)) le_rfl

theorem Active.center (hx : Active μ W X) (i : ι) (p : Finset ι → Prop) :
    μ[select X i p | others W i] =ᵐ[μ] 0 := by
  classical
  have he (s) : μ[X i s | others W i] =ᵐ[μ] 0 := by
    by_cases e : X i s = 0
    · rw [e,condExp_zero]
    exact (hx.atom i s).zero i (hx.site i s e)
  refine (condExp_finsetSum (s := univ.filter p)
    (fun s _ ↦ (hx.atom i s).lp.integrable one_le_two) _).trans ?_
  filter_upwards [ae_all_iff.mpr he] with w hw
  rw [Finset.sum_apply]
  exact sum_eq_zero fun s _ ↦ hw s

omit [IsProbabilityMeasure μ] in
theorem Active.single_meas (hx : Active μ W X) (χ : ι → Fin 3) (a : Fin 3) (i : ι) :
    Measurable[info W (insert i (background χ))] (single X χ a i) := by
  refine hx.support (p := OneSite χ a i) fun s hs l hl ↦ ?_
  simpa [background] using hs.2 l hl

omit [IsProbabilityMeasure μ] in
theorem Active.double_meas (hx : Active μ W X) (χ : ι → Fin 3) (a b : Fin 3) (i k : ι) :
    Measurable[info W (insert i (insert k (background χ)))] (double X χ a b i k) := by
  refine hx.support (p := TwoSites χ a b i k) fun s hs l hl ↦ ?_
  simpa [background] using hs.2.2.2 l hl

omit mΩ [DecidableEq ι] in
theorem single_color (hn : single X χ a i ≠ 0) : χ i = a := by
  classical
  by_contra he
  exact hn (sum_eq_zero fun _ hs ↦ (he ((mem_filter.mp hs).2.1)).elim)

omit mΩ [DecidableEq ι] in
theorem double_color (hn : double X χ a b i k ≠ 0) : χ i = a ∧ χ k = b := by
  classical
  by_contra he
  apply hn
  unfold double select
  exact sum_eq_zero fun _ hs ↦ (he ⟨(mem_filter.mp hs).2.1,(mem_filter.mp hs).2.2.1⟩).elim

theorem Active.single_sep (hx : Active μ W X) (χ : ι → Fin 3) (ha : a ≠ 2) :
    Separate μ W (background χ) (single X χ a) := by
  refine ⟨fun i ↦ hx.lp i _,fun i ↦ hx.center i _,fun i hi ↦ ?_,fun i hi _ j hj ↦ ?_⟩
  · by_contra hn
    exact ha ((single_color hn).symm.trans (mem_filter.mp hi).2)
  exact (hx.single_meas χ a j).mono (info_others (by simp [hj.symm,hi])) le_rfl

theorem Active.double_sep (hx : Active μ W X) (χ : ι → Fin 3) (ha : a ≠ 2)
    (hab : a ≠ b) (k : ι) :
    Separate μ W (insert k (background χ)) (fun i ↦ double X χ a b i k) := by
  refine ⟨fun i ↦ hx.lp i _,fun i ↦ hx.center i _,fun i hi ↦ ?_,fun i hi _ j hj ↦ ?_⟩
  · by_contra hn
    obtain ⟨h₁,h₂⟩ := double_color hn
    rcases mem_insert.mp hi with rfl | h
    · exact hab (h₁.symm.trans h₂)
    exact ha (h₁.symm.trans (mem_filter.mp h).2)
  exact (hx.double_meas χ a b j k).mono
    (info_others (fun e ↦ (mem_insert.mp e).elim hj.symm hi)) le_rfl

theorem Active.single_energy (h : Sample μ W) (hx : Active μ W X) (χ : ι → Fin 3) (a : Fin 3) :
    energy μ (single X χ a) ≤ energy μ (total X) := by
  refine sum_le_sum fun i _ ↦ ?_
  unfold single select total
  rw [atom_mass h (hx.atom i),atom_mass h (hx.atom i)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ mass_nn _ _

/-- A component using an opposite site can occur in only one double slice. -/
theorem Active.double_energy (h : Sample μ W) (hx : Active μ W X) (χ : ι → Fin 3)
    (hab : a ≠ b) (hb : b ≠ 2) :
    (∑ i, ∑ k, mass μ (double X χ a b i k)) ≤ energy μ (total X) := by
  refine sum_le_sum fun i _ ↦ ?_
  unfold double select total
  simp_rw [atom_mass h (hx.atom i),sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun s _ ↦ ?_
  by_cases he : ∃ k, TwoSites χ a b i k s
  · obtain ⟨k,hk⟩ := he
    rw [sum_eq_single_of_mem k (mem_univ _) ?_,ite_eq_left hk]
    intro l _ hl
    refine ite_eq_right (fun ht ↦ ?_)
    rcases hk.2.2.2 l ht.2.2.1 with e|e|e
    · exact hab (hk.1.symm.trans (e ▸ ht.2.1))
    · exact hl e
    exact hb (ht.2.1.symm.trans e)
  rw [sum_eq_zero fun k _ ↦ ite_eq_right (not_exists.mp he k)]
  exact mass_nn _ _

end ELU.FiniteOrder
