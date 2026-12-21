/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.Selection.FiniteOptimizer
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Measurability of the greatest optimizing index

A score tie is permitted at a smaller index only. Thus each fiber
is a finite intersection of weak and strict comparisons.
-/

@[expose] public section
open MeasureTheory
namespace ELU

variable {I Ω : Type*} [Fintype I] [Nonempty I] [LinearOrder I]
    [MeasurableSpace I] [MeasurableSpace Ω] {f : Ω → I → ℝ}

theorem measurable_lastMax (hf : ∀ i, Measurable (fun ω ↦ f ω i)) :
    Measurable (fun ω ↦ lastMax (f ω)) := by
  apply measurable_to_countable'
  intro i
  have he : (fun ω ↦ lastMax (f ω)) ⁻¹' {i} =
      (⋂ j, {ω | f ω j ≤ f ω i}) ∩ (⋂ j, {ω | i < j → f ω j < f ω i}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, lastMax_eq_iff,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [he]
  refine (MeasurableSet.iInter fun j ↦ measurableSet_le (hf j) (hf i)).inter
    (MeasurableSet.iInter fun j ↦ ?_)
  by_cases hij : i < j
  · simpa only [hij, true_implies] using measurableSet_lt (hf j) (hf i)
  · simp [hij]

theorem measurable_lastMin (hf : ∀ i, Measurable (fun ω ↦ f ω i)) :
    Measurable (fun ω ↦ lastMin (f ω)) :=
  measurable_lastMax (f := fun ω i ↦ -f ω i) fun i ↦ (hf i).neg

end ELU
