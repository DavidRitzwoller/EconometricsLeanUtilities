/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.FiniteOrder.PartitionSlices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Decomposition at the distinguished coordinate

Only components containing the coordinate survive subtraction of
the leave-one-out mean. The surviving mass is at most the original mass.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology ENNReal
namespace ELU.FiniteOrder

variable {Ω E ι : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ι → Ω → E}

/-- Vector of means given every coordinate except the corresponding index. -/
noncomputable def omitted (μ : Measure Ω) (W : ι → Ω → E) (F : ι → Ω → ℝ) (i : ι) :=
  μ[F i | others W i]

/-- Energy penalizing dependence on the other sites through the conditional mean. -/
noncomputable def cost (μ : Measure Ω) (W : ι → Ω → E) (m : ℝ) (F : ι → Ω → ℝ) :=
  energy μ F + m * energy μ (omitted μ W F)

variable {F : ι → Ω → ℝ} {d : ℕ} {f : Ω → ℝ}

omit [Fintype ι] [DecidableEq ι] [IsProbabilityMeasure μ] in
theorem LocalSum.lp (hf : LocalSum μ W d f) : MemLp f 2 μ := by
  obtain ⟨n,S,X,hx,he⟩ := hf
  exact (memLp_finsetSum' univ fun i _ ↦ (hx i).2.2).ae_eq he.symm

omit [IsProbabilityMeasure μ] in
theorem omitted_lp (hf : ∀ i, LocalSum μ W d (F i)) (i : ι) :
    MemLp (omitted μ W F i) 2 μ := (hf i).lp.condExp one_le_two

theorem omitted_expansion (h : Sample μ W) {U : Finset ι → Ω → ℝ}
    (hu : Components μ W d U) (he : f =ᵐ[μ] ∑ s, U s) (i : ι) :
    f =ᵐ[μ] (∑ s : Finset ι, if i ∈ s then U s else 0) + μ[f | others W i] := by
  have ht (s : Finset ι) : μ[U s | others W i] =ᵐ[μ] if i ∈ s then 0 else U s := by
    by_cases e : i ∈ s
    · rw [ite_eq_left e]
      exact (hu s).1.zero i e
    rw [ite_eq_right e,condExp_of_stronglyMeasurable (h.le _)
      ((hu s).1.meas.mono (info_others e) le_rfl).stronglyMeasurable
      ((hu s).1.lp.integrable one_le_two)]
  have hc := (condExp_congr_ae (m := others W i) he).trans
    (condExp_finsetSum (s := univ) (fun s _ ↦ (hu s).1.lp.integrable one_le_two) _)
  filter_upwards [he,hc,ae_all_iff.mpr ht] with w hw hh hh'
  rw [hw,Pi.add_apply,hh,Finset.sum_apply,Finset.sum_apply,Finset.sum_apply,← sum_add_distrib]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [hh' s]
  by_cases e : i ∈ s <;> simp [e]

/-- Decompose at all distinguished coordinates simultaneously. -/
theorem leave_one_out (h : Sample μ W) (hf : ∀ i, LocalSum μ W 4 (F i)) :
    ∃ X, Active μ W X ∧ energy μ (total X) ≤ energy μ F ∧
      ∀ i, F i =ᵐ[μ] total X i + omitted μ W F i := by
  choose U hu he using fun i ↦ (hf i).expand h
  let X := fun i s ↦ if i ∈ s then U i s else (0 : Ω → ℝ)
  have ha i s : Atom μ W s (X i s) := by
    unfold X
    split
    · exact (hu i s).1
    · exact atom_zero
  have hb i s (hn : X i s ≠ 0) : i ∈ s := by
    by_contra e
    exact hn (ite_eq_right e)
  have hc i s (hn : X i s ≠ 0) : s.card ≤ 4 := by
    by_contra! e
    exact hn (by simp [X,(hu i s).2 e])
  refine ⟨X,⟨ha,hb,hc⟩,?_,fun i ↦ omitted_expansion h (hu i) (he i) i⟩
  refine sum_le_sum fun i _ ↦ ?_
  have hm : mass μ (F i) = mass μ (∑ s, U i s) :=
    integral_congr_ae ((he i).mono fun _ e ↦ congrArg (fun x : ℝ ↦ x ^ 2) e)
  rw [hm,total,atom_mass h (ha i),atom_mass h (fun s ↦ (hu i s).1)]
  refine sum_le_sum fun s _ ↦ ?_
  by_cases e : i ∈ s
  · simp [X,e]
  simp only [X,ite_eq_right e,mass_zero]
  exact mass_nn _ _

end ELU.FiniteOrder
