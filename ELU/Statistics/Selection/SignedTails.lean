/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Monotone scores against signed tail weights

Write a monotone function on a finite set as a sum of nonnegative
increments times upper-tail indicators. Both sides of a bound on
the signed weight of every upper tail are preserved.
-/

@[expose] public section
open Finset
namespace ELU

variable {I : Type*} [Fintype I] {x w : I → ℝ} {F : ℝ → ℝ} {B : ℝ}

/-- The difference of two truncations at consecutive levels. -/
theorem signed_tail_step {a t : ℝ} (ha : a ≤ t)
    (hgap : ∀ i, x i < t → x i ≤ a) (F : ℝ → ℝ) (w : I → ℝ) :
    (∑ i, w i * F (min (x i) t)) = (∑ i, w i * F (min (x i) a)) +
      (∑ i, if t ≤ x i then w i else 0) * (F t - F a) := by
  rw [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases h : t ≤ x i
  · rw [ite_eq_left h, min_eq_right h, min_eq_right (ha.trans h)]
    ring
  · rw [ite_eq_right h, min_eq_left (le_of_not_ge h), min_eq_left (hgap i (lt_of_not_ge h))]
    ring

theorem signed_tail_truncated (hx : ∀ i, 0 ≤ x i)
    (htail : ∀ t : ℝ, 0 ≤ t → (∑ i, if t ≤ x i then w i else 0) ∈ Set.Icc 0 B)
    (hf : MonotoneOn F (Set.Ici 0)) (h0 : F 0 = 0) (S : Finset ℝ) {t : ℝ}
    (ht : 0 ≤ t) (hs : ∀ i, 0 < x i → x i < t → x i ∈ S) :
    (∑ i, w i * F (min (x i) t)) ∈ Set.Icc 0 (B * F t) := by
  induction S using Finset.induction_on_max generalizing t with
  | empty =>
    have hg (i) (hi : x i < t) : x i ≤ 0 :=
      le_of_not_gt fun h ↦ notMem_empty _ (hs i h hi)
    rw [signed_tail_step ht hg, show (∑ i, w i * F (min (x i) 0)) = 0 from
      sum_eq_zero fun i _ ↦ by rw [min_eq_right (hx i), h0, mul_zero], zero_add, h0, sub_zero]
    have hp : 0 ≤ F t := h0 ▸ hf (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    exact ⟨mul_nonneg (htail t ht).1 hp, mul_le_mul_of_nonneg_right (htail t ht).2 hp⟩
  | insert a S ha ih =>
    by_cases h : 0 < a ∧ a < t
    · have hg (i) (hi : x i < t) : x i ≤ a := by
        by_cases hp : 0 < x i
        · rcases mem_insert.mp (hs i hp hi) with hi' | hi'
          · exact hi'.le
          · exact (ha _ hi').le
        · exact (le_of_not_gt hp).trans h.1.le
      have hi := ih h.1.le (fun i hp hi ↦
        (mem_insert.mp (hs i hp (hi.trans h.2))).resolve_left hi.ne)
      have hm : 0 ≤ F t - F a :=
        sub_nonneg.mpr (hf (Set.mem_Ici.mpr h.1.le) (Set.mem_Ici.mpr ht) h.2.le)
      rw [signed_tail_step h.2.le hg]
      refine ⟨add_nonneg hi.1 (mul_nonneg (htail t ht).1 hm), ?_⟩
      exact (add_le_add hi.2 (mul_le_mul_of_nonneg_right (htail t ht).2 hm)).trans_eq
        (by ring)
    · apply ih ht
      intro i hp hi
      exact (mem_insert.mp (hs i hp hi)).resolve_left fun he ↦ h (he ▸ And.intro hp hi)

theorem signed_tail_monotone (hx : ∀ i, 0 ≤ x i)
    (htail : ∀ t : ℝ, 0 ≤ t → (∑ i, if t ≤ x i then w i else 0) ∈ Set.Icc 0 B)
    (hf : MonotoneOn F (Set.Ici 0)) (h0 : F 0 = 0) (h1 : ∀ t, 0 ≤ t → F t ≤ 1) :
    (∑ i, w i * F (x i)) ∈ Set.Icc 0 B := by
  let t := ∑ i, x i
  have ht : 0 ≤ t := sum_nonneg fun i _ ↦ hx i
  have hle (i : I) : x i ≤ t := single_le_sum (fun j _ ↦ hx j) (mem_univ i)
  have h := signed_tail_truncated hx htail hf h0 (univ.image x) ht
    (fun i _ _ ↦ mem_image_of_mem x (mem_univ i))
  simp only [min_eq_left (hle _)] at h
  have hb := (htail t ht).1.trans (htail t ht).2
  exact ⟨h.1, h.2.trans (mul_le_of_le_one_right hb (h1 t ht))⟩

end ELU
