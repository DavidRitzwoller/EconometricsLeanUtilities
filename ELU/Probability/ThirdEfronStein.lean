/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.MixedReplacement
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Third-order Efron–Stein inequality

Order the replaceable coordinates and telescope the cross moment three
times. Conditional centering kills the terms with at most two retained
coordinates. The remaining terms are indexed by increasing triples.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset
namespace ELU

variable {ι : Type*} [LinearOrder ι]

/-- Telescope in decreasing order over a subset of the replacement block. -/
theorem replacement_telescope (g : Finset ι → ℝ) (u s : Finset ι) (hs : s ⊆ u) :
    g (u \ s) - g u =
      ∑ j ∈ s, blockDiff g [j] (u.erase j \ s.filter (j < ·)) := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert a s ha ih =>
    have hn : a ∉ s := fun h ↦ (lt_irrefl a) (ha a h)
    have hu := hs (mem_insert_self a s)
    have hf : (insert a s).filter (a < ·) = s := by
      ext j
      simp only [mem_filter, mem_insert]
      grind
    have he (j) (hj : j ∈ s) : (insert a s).filter (j < ·) = s.filter (j < ·) := by
      rw [filter_insert, ite_eq_right (not_lt.mpr (ha j hj).le)]
    rw [sum_insert hn, hf, sum_congr rfl (fun j hj ↦
      congrArg (fun t ↦ blockDiff g [j] (u.erase j \ t)) (he j hj)),
      ← ih (fun j hj ↦ hs (mem_insert_of_mem hj))]
    have h1 : u \ insert a s = u.erase a \ s := by ext; simp; tauto
    have h2 : insert a (u.erase a \ s) = u \ s := by ext; simp; grind
    simp only [blockDiff, h1, h2]
    ring

/-- Three telescoping sums for a set function vanishing when at most two
coordinates are kept. No multiplicity factor occurs. -/
theorem replacement_telescope_three (g : Finset ι → ℝ) (s : Finset ι)
    (hz : ∀ u ⊆ s, u.card ≤ 2 → g (s \ u) = 0) :
    g ∅ = ∑ j ∈ s, ∑ k ∈ s.filter (j < ·), ∑ l ∈ (s.filter (j < ·)).filter (k < ·),
      blockDiff g [l,k,j] (((s.erase j).erase k).erase l \
        ((s.filter (j < ·)).filter (k < ·)).filter (l < ·)) := by
  have h0 : g s = 0 := by simpa using hz ∅ (empty_subset _) (by simp)
  have h1 (j) (hj : j ∈ s) : g (s.erase j) = 0 := by
    simpa only [sdiff_singleton_eq_erase] using hz {j} (singleton_subset_iff.mpr hj) (by simp)
  have h2 (j k) (hj : j ∈ s) (hk : k ∈ s) : g ((s.erase j).erase k) = 0 := by
    have e : s \ {j,k} = (s.erase j).erase k := by ext; simp; tauto
    rw [← e]
    exact hz {j,k} (insert_subset hj (singleton_subset_iff.mpr hk))
      ((card_insert_le _ _).trans (by simp))
  have H := replacement_telescope g s s (Subset.refl _)
  rw [sdiff_self, h0, sub_zero] at H
  erw [H]
  apply sum_congr rfl
  intro j hj
  have hj' : s.filter (j < ·) ⊆ s.erase j := by
    intro k hk
    obtain ⟨hk, h⟩ := mem_filter.mp hk
    exact mem_erase.mpr ⟨h.ne', hk⟩
  have K := replacement_telescope (blockDiff g [j]) _ _ hj'
  have hj0 : blockDiff g [j] (s.erase j) = 0 := by
    simp only [blockDiff, insert_erase hj, h1 j hj, h0, sub_zero]
  rw [hj0, sub_zero] at K
  rw [K]
  apply sum_congr rfl
  intro k hk
  obtain ⟨hks,hjk⟩ := mem_filter.mp hk
  have hk' : (s.filter (j < ·)).filter (k < ·) ⊆ (s.erase j).erase k := by
    intro l hl
    obtain ⟨hl,h⟩ := mem_filter.mp hl
    exact mem_erase.mpr ⟨h.ne', hj' hl⟩
  have hk0 : blockDiff (blockDiff g [j]) [k] ((s.erase j).erase k) = 0 := by
    have he : insert j ((s.erase j).erase k) = s.erase k := by ext; simp; grind
    simp only [blockDiff, insert_erase (hj' hk), he, insert_erase hj, h0, h1 j hj, h1 k hks,
      h2 j k hj hks, sub_zero]
  have L := replacement_telescope (blockDiff (blockDiff g [j]) [k]) _ _ hk'
  rw [hk0, sub_zero] at L
  exact L

variable {E Ω : Type*} [Finite ι] [MeasurableSpace E]
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → E} {f : (ι → E) → ℝ}

/-- Third-order Efron–Stein for a square-integrable residual. For each
subset of at most two active coordinates, the conditioning information
must reveal that subset and all inactive coordinates, and the conditional
mean must vanish. Only the integrated second moment is asserted. -/
theorem efronStein_third (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hf : Measurable f) (h2 : MemLp (fun ω ↦ f (fun i ↦ X i ω)) 2 μ)
    (s : Finset ι) (hz : ∀ u ⊆ s, u.card ≤ 2 → ∃ m : MeasurableSpace Ω, m ≤ mΩ ∧
      (∀ i, i ∉ s \ u → Measurable[m] (X i)) ∧
      μ[fun ω ↦ f (fun i ↦ X i ω) | m] =ᵐ[μ] fun _ ↦ 0) :
    (∫ ω, f (fun i ↦ X i ω) ^ 2 ∂μ) ≤
      (∑ j ∈ s, ∑ k ∈ s.filter (j < ·), ∑ l ∈ (s.filter (j < ·)).filter (k < ·),
        ∫ p, mixedResample X f [l,k,j] ∅ p ^ 2 ∂μ.prod μ) / 8 := by
  have he (p : Ω × Ω) : resample X ∅ p = fun i ↦ X i p.1 := by
    funext i
    simp [resample, replaceBlock]
  have h0 (u) (hu : u ⊆ s) (hc : u.card ≤ 2) : replacementMoment μ X f (s \ u) = 0 := by
    obtain ⟨m, hle, hobs, hzero⟩ := hz u hu hc
    simpa only [replacementMoment, he] using
      resample_orthogonal hm hi hf h2 (s \ u) hle hobs hzero
  have heq : replacementMoment μ X f ∅ = ∫ ω, f (fun i ↦ X i ω) ^ 2 ∂μ := by
    simp only [replacementMoment, he, ← sq]
    rw [integral_fun_fst (f := fun ω ↦ f (fun i ↦ X i ω) ^ 2)]
    simp
  rw [← heq, replacement_telescope_three _ s h0, le_div_iff₀ (by norm_num : (0 : ℝ) < 8),
    mul_comm, mul_sum]
  apply sum_le_sum
  intro j hj
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  rw [mul_sum]
  apply sum_le_sum
  intro l hl
  have hjk := (mem_filter.mp hk).2
  have hkl := (mem_filter.mp hl).2
  have hnd : [l,k,j].Nodup := by simp [hkl.ne', hjk.ne', (hjk.trans hkl).ne']
  have h := blockDiff_le_energy hm hi hf h2 [l,k,j] hnd
    (((s.erase j).erase k).erase l \ ((s.filter (j < ·)).filter (k < ·)).filter (l < ·))
    (by simp only [List.mem_cons, List.not_mem_nil, mem_sdiff, mem_erase]; grind)
  norm_num only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.cast_ofNat,
    show (2 : ℝ) ^ 3 = 8 by norm_num] at h
  exact h

/-- With at least two active coordinates, testing just pairs suffices.
The active set may exclude any coordinates held fixed throughout. -/
theorem efronStein_third_of_pairs (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hf : Measurable f) (h2 : MemLp (fun ω ↦ f (fun i ↦ X i ω)) 2 μ)
    (s : Finset ι) (hs : 2 ≤ s.card)
    (hz : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∃ m : MeasurableSpace Ω, m ≤ mΩ ∧
      (∀ i, i ∉ s ∨ i = j ∨ i = k → Measurable[m] (X i)) ∧
      μ[fun ω ↦ f (fun i ↦ X i ω) | m] =ᵐ[μ] fun _ ↦ 0) :
    (∫ ω, f (fun i ↦ X i ω) ^ 2 ∂μ) ≤
      (∑ j ∈ s, ∑ k ∈ s.filter (j < ·), ∑ l ∈ (s.filter (j < ·)).filter (k < ·),
        ∫ p, mixedResample X f [l,k,j] ∅ p ^ 2 ∂μ.prod μ) / 8 := by
  apply efronStein_third hm hi hf h2
  intro u hu hc
  obtain ⟨v, huv, hvs, hv⟩ := exists_subsuperset_card_eq hu hc hs
  obtain ⟨j,k,hjk,rfl⟩ := card_eq_two.mp hv
  obtain ⟨m,hle,hobs,hzero⟩ := hz j (hvs (by simp)) k (hvs (by simp)) hjk
  refine ⟨m,hle,fun i h ↦ hobs i ?_,hzero⟩
  by_cases hi' : i ∈ s
  · exact Or.inr (by simpa using huv (by grind : i ∈ u))
  · exact Or.inl hi'

end ELU
