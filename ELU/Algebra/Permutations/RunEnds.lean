/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Sets

/-!
# Run ends and relabeling a monotone word

For a sorted sequence, the ends of its constant runs determine the
equality pattern. A bijection between the used labels extends to a
permutation on the whole alphabet.
-/

@[expose] public section
open Finset
namespace ELU

variable {I R : Type*}

theorem perm_of_same_fibers [Finite I] {f g : I → R}
    (h : ∀ i j, f i = f j ↔ g i = g j) :
    ∃ σ : Equiv.Perm R, ∀ i, σ (f i) = g i := by
  let : Finite (Set.range f) := Finite.of_surjective _ (Set.codRestrict_range_surjective f)
  let u := Set.rangeSplitting f
  have he (t : Set.range f) : f (u t) = t := Set.apply_rangeSplitting f t
  have hi : Function.Injective (fun t : Set.range f ↦ g (u t)) := by
    intro t s ht
    exact Subtype.ext ((he t).symm.trans (((h _ _).mpr ht).trans (he s)))
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (fun t : Set.range f ↦ t.val)
    (fun t ↦ g (u t)) Subtype.val_injective hi
  refine ⟨σ,fun i ↦ ?_⟩
  let t : Set.range f := ⟨f i,i,rfl⟩
  exact (hσ t).trans ((h _ _).mp (he t))

variable [LinearOrder I] [LinearOrder R] {f g : I → R}

def runEnds (f : I → R) : Set I := {i | ∀ j, i < j → f i < f j}

theorem lt_iff_runEnd [Finite I] (hf : Monotone f) (i j : I) :
    f i < f j ↔ ∃ k ∈ runEnds f, i ≤ k ∧ k < j := by
  let := Fintype.ofFinite I
  constructor
  · intro hij
    let s := univ.filter (fun k ↦ f k = f i)
    have hi : i ∈ s := mem_filter.mpr ⟨mem_univ i,rfl⟩
    let k := s.max' ⟨i,hi⟩
    have hk : f k = f i := (mem_filter.mp (s.max'_mem ⟨i,hi⟩)).2
    refine ⟨k,?_,s.le_max' i hi, hf.reflect_lt (hk.trans_lt hij)⟩
    intro u hu
    refine (hf hu.le).lt_of_ne fun hku ↦ ?_
    have hm : u ∈ s := mem_filter.mpr ⟨mem_univ u,hku.symm.trans hk⟩
    exact hu.not_ge (s.le_max' u hm)
  · rintro ⟨k,hk,hi,hj⟩
    exact (hf hi).trans_lt (hk j hj)

theorem perm_of_runEnds [Finite I] (hf : Monotone f) (hg : Monotone g)
    (he : runEnds f = runEnds g) : ∃ σ : Equiv.Perm R, ∀ i, σ (f i) = g i := by
  have ht (i j) : f i < f j ↔ g i < g j := by
    rw [lt_iff_runEnd hf, he, lt_iff_runEnd hg]
  apply perm_of_same_fibers
  intro i j
  simp only [le_antisymm_iff, ← not_lt, ht]

end ELU
