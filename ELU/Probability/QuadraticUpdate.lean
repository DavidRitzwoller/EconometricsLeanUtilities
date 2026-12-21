/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.QuadraticForm
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Eliminating a coordinate in a bounded quadratic form

The rank-one update absorbs the linear part of the conditional
exponential moment. A small absolute row sum pays for the update
out of the deleted row's sum of squares.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Real
open scoped ENNReal
namespace ELU

variable {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}


noncomputable def quadUpdate (A : ι → ι → ℝ) (i j k : ι) :=
  A j k + 4 * A i j * A i k

noncomputable def quadMass (s : Finset ι) (A : ι → ι → ℝ) :=
  ∑ j ∈ s, ∑ k ∈ s, A j k ^ 2

noncomputable def quadCenter (s : Finset ι) (A : ι → ι → ℝ) (m : ι → ℝ) (x : ι → ℝ) :=
  (∑ j ∈ s, ∑ k ∈ s, A j k * (x j * x k)) - ∑ j ∈ s, A j j * m j

omit [DecidableEq ι] in
theorem quadUpdate_symm {A : ι → ι → ℝ} (h : ∀ j k, A j k = A k j) (i j k : ι) :
    quadUpdate A i j k = quadUpdate A i k j := by
  unfold quadUpdate
  rw [h j k]
  ring

variable {s : Finset ι} {i : ι} {A : ι → ι → ℝ}

theorem quadUpdate_rows (hi : i ∉ s) (hs : ∀ j k, A j k = A k j)
    (hb : ∀ j ∈ insert i s, ∑ k ∈ insert i s, |A j k| ≤ 1 / 32) :
    ∀ j ∈ s, ∑ k ∈ s, |quadUpdate A i j k| ≤ 1 / 32 := by
  intro j hj
  have ht := hb i (mem_insert_self ..)
  have hu := hb j (mem_insert_of_mem hj)
  rw [sum_insert hi] at ht hu
  refine (sum_le_sum fun k (_ : k ∈ s) ↦ abs_add_le (A j k) (4 * A i j * A i k)).trans ?_
  simp only [sum_add_distrib,abs_mul,abs_of_pos (show (0 : ℝ) < 4 by norm_num),← mul_sum]
  rw [hs j i] at hu
  have he : (∑ k ∈ s, |A i k|) ≤ 1 / 32 := by linarith [abs_nonneg (A i i)]
  linarith only [hu,abs_nonneg (A i j),mul_le_mul_of_nonneg_left he (abs_nonneg (A i j))]

theorem quadUpdate_mass (hi : i ∉ s) (hs : ∀ j k, A j k = A k j)
    (hb : ∀ j ∈ insert i s, ∑ k ∈ insert i s, |A j k| ≤ 1 / 32) :
    A i i ^ 2 + 4 * (∑ j ∈ s, A i j ^ 2) + 4 * quadMass s (quadUpdate A i) ≤
      4 * quadMass (insert i s) A := by
  have hr (j) (hj : j ∈ insert i s) : (∑ k ∈ s, |A j k|) ≤ 1 / 32 := by
    have h := hb j hj
    rw [sum_insert hi] at h
    linarith [abs_nonneg (A j i)]
  have he (j k) (_hj : j ∈ s) (_hk : k ∈ s) :
      quadUpdate A i j k ^ 2 ≤ A j k ^ 2 +
        4 * (|A j k| * A i j ^ 2 + |A k j| * A i k ^ 2) +
        16 * A i j ^ 2 * A i k ^ 2 := by
    rw [quadUpdate,hs k j]
    have ha := le_abs_self (A j k * A i j * A i k)
    rw [abs_mul,abs_mul] at ha
    have hn := mul_nonneg (abs_nonneg (A j k)) (sq_nonneg (|A i j| - |A i k|))
    rw [sub_sq,sq_abs,sq_abs] at hn
    linarith only [ha,hn]
  let M := ∑ j ∈ s, A i j ^ 2
  have hm : M ≤ 1 / 32 := by
    refine le_trans (sum_le_sum ?_) (hr i (mem_insert_self ..))
    intro k hk
    have hu := (single_le_sum (f := fun l ↦ |A i l|) (fun _ _ ↦ abs_nonneg _) hk).trans
      (hr i (mem_insert_self ..))
    rw [← sq_abs,sq]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  have hn : 0 ≤ M := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hl : (∑ j ∈ s, ∑ k ∈ s, |A j k| * A i j ^ 2) ≤ 1 / 32 * M := by
    unfold M
    rw [mul_sum]
    exact sum_le_sum fun j hj ↦ by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hr j (mem_insert_of_mem hj)) (sq_nonneg _)
  have ht := sum_le_sum fun j hj ↦ sum_le_sum fun k hk ↦ he j k hj hk
  simp only [sum_add_distrib,← mul_sum,← sum_mul] at ht
  have ht' : quadMass s (quadUpdate A i) ≤ quadMass s A +
      4 * ((∑ j ∈ s, ∑ k ∈ s, |A j k| * A i j ^ 2) +
        (∑ k ∈ s, ∑ j ∈ s, |A j k| * A i j ^ 2)) + 16 * M * M := by
    simpa only [quadMass,M,← sum_mul,← mul_sum,mul_assoc] using ht
  rw [← sum_comm (f := fun j k ↦ |A j k| * A i j ^ 2)] at ht'
  have hd : quadMass (insert i s) A = A i i ^ 2 + M + (M + quadMass s A) := by
    unfold quadMass M
    simp only [sum_insert hi,sum_add_distrib,hs _ i]
  rw [hd]
  change _ + 4 * M + _ ≤ _
  linarith only [ht',hl,mul_le_mul_of_nonneg_left hm hn,hn,sq_nonneg (A i i)]

theorem quadCenter_insert (hi : i ∉ s) (hs : ∀ j k, A j k = A k j)
    (m x : ι → ℝ) :
    quadCenter (insert i s) A m x = quadCenter s A m x +
      (A i i * (x i ^ 2 - m i) + 2 * (∑ j ∈ s, A i j * x j) * x i) := by
  unfold quadCenter
  simp only [sum_insert hi,sum_add_distrib]
  have he : (∑ j ∈ s, A j i * (x j * x i)) = ∑ j ∈ s, A i j * (x i * x j) :=
    sum_congr rfl fun j _ ↦ by rw [hs j i,mul_comm (x j)]
  rw [he]
  have hh : (∑ j ∈ s, A i j * (x i * x j)) = (∑ j ∈ s, A i j * x j) * x i := by
    rw [sum_mul]
    exact sum_congr rfl fun j _ ↦ by ring
  rw [hh]
  ring

omit [DecidableEq ι] in
theorem quadCenter_update (s : Finset ι) (A : ι → ι → ℝ) (i : ι) (m x : ι → ℝ) :
    quadCenter s A m x + 4 * (∑ j ∈ s, A i j * x j) ^ 2 =
      quadCenter s (quadUpdate A i) m x + 4 * ∑ j ∈ s, A i j ^ 2 * m j := by
  have he (j k) : quadUpdate A i j k * (x j * x k) =
      A j k * (x j * x k) + 4 * (A i j * x j * (A i k * x k)) := by unfold quadUpdate; ring
  have hd (j) : quadUpdate A i j j * m j =
      A j j * m j + 4 * (A i j ^ 2 * m j) := by unfold quadUpdate; ring
  unfold quadCenter
  simp only [he,hd,sum_add_distrib,← mul_sum,← sum_mul,sq]
  ring

end ELU
