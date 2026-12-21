/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Literature.Haeusler.Smoothing
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Predictable variance blocks for Haeusler (2.12)–(2.15)

Index blocks from zero. An increment is assigned using the clock strictly
before it, so an increment crossing a level belongs to the earlier block.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
namespace ELU

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} {F : Fin n → MeasurableSpace Ω}

/-- Block number for variance width b, known before observing increment i. -/
noncomputable def varianceBlockIndex (μ : Measure Ω) (X : Fin n → Ω → ℝ)
    (F : Fin n → MeasurableSpace Ω) (b : ℝ) (i : Fin n) (w : Ω) :=
  ⌊(∑ j ∈ Iio i, μ[X j ^ 2 | F j] w) / b⌋₊

theorem varianceBlockIndex_measurable (h : PriorHistory X F) (b : ℝ) (i : Fin n) :
    Measurable[F i] (varianceBlockIndex μ X F b i) := by
  have hm : Measurable[F i] (fun w ↦ ∑ j ∈ Iio i, μ[X j ^ 2 | F j] w) :=
    Finset.measurable_sum _ fun _ hj ↦
      (stronglyMeasurable_condExp.mono (h.mono (mem_Iio.mp hj).le)).measurable
  exact (Nat.measurable_floor (R := ℝ)).comp (hm.div_const b)

/-- The sum inside a single block is bounded by its width plus one overshoot. -/
theorem variance_block_mass (a : Fin n → ℝ) {b : ℝ} (hb : 0 < b)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ b) (j : ℕ) :
    (∑ i ∈ univ.filter (fun i ↦ ⌊(∑ k ∈ Iio i, a k) / b⌋₊ = j), a i) ≤ 2*b := by
  let U := univ.filter (fun i ↦ ⌊(∑ k ∈ Iio i, a k) / b⌋₊ = j)
  change (∑ i ∈ U, a i) ≤ _
  by_cases hu : U.Nonempty
  · let l := U.min' hu
    let r := U.max' hu
    have lo := (mem_filter.mp (min'_mem U hu)).2
    have hi := (mem_filter.mp (max'_mem U hu)).2
    have hl : (j : ℝ)*b ≤ ∑ k ∈ Iio l, a k := by
      rw [← lo]
      exact (le_div_iff₀ hb).mp (Nat.floor_le
        (div_nonneg (sum_nonneg fun k _ ↦ (ha k).1) hb.le))
    have hr : (∑ k ∈ Iio r, a k) < ((j : ℝ)+1)*b := by
      rw [← hi]
      exact (div_lt_iff₀ hb).mp (Nat.lt_floor_add_one _)
    have hs : Disjoint (Iio l) U :=
      disjoint_left.mpr fun k hk hu' ↦ (not_le_of_gt (mem_Iio.mp hk)) (min'_le U k hu')
    have ht : Iio l ∪ U ⊆ Iic r := by
      intro k hk
      apply mem_Iic.mpr
      rcases mem_union.mp hk with e | e
      · exact (mem_Iio.mp e).le.trans (le_max' U l (min'_mem U hu))
      · exact le_max' U k e
    have h := sum_le_sum_of_subset_of_nonneg (f := a) ht (fun k _ _ ↦ (ha k).1)
    have he : Iic r = insert r (Iio r) := by ext k; simp [le_iff_eq_or_lt]
    rw [sum_union hs,he,sum_insert (by simp)] at h
    linarith only [hl,hr,h,(ha r).2]
  · rw [not_nonempty_iff_eq_empty.mp hu,sum_empty]
    positivity

variable [IsProbabilityMeasure μ]

/-- Simultaneous pathwise bounds in original variance units. For zero-based
block j the reference smoothing variances are 1 − j d² + d² and 1 − j d² + 3d².
The last block may be empty or contain only zero-variance increments. -/
theorem haeusler_variance_blocks {v d : ℝ} (hv : 0 < v) (hd : 0 < d)
    (row : BoundedDifferences μ X F (d * Real.sqrt v))
    (hq : ∀ᵐ w ∂μ, predictableTotal μ X F w = v) (x : ℝ) :
    let b := d ^ 2 * v
    let J := varianceBlockIndex μ X F b
    ∀ᵐ w ∂μ, (∀ j : ℕ, (∑ i ∈ univ.filter (fun i ↦ J i w = j), μ[X i ^ 2 | F i] w) ≤ 2*b) ∧
      ∀ i, let j := J i w
           let l := 1 - j*d^2 + d^2
           let u := 1 - j*d^2 + 3*d^2
           let t := (replacementState μ X F v d x i w).2
           j ≤ ⌊v / b⌋₊ ∧ 0 < l ∧ l ≤ t ∧ t ≤ u ∧ u ≤ 3*l := by
  intro b J
  have hb : 0 < b := by unfold b; positivity
  let a := fun i ↦ μ[X i ^ 2 | F i]
  have ha (i) : ∀ᵐ w ∂μ, 0 ≤ a i w ∧ a i w ≤ b := by
    have h1 : 0 ≤ᵐ[μ] a i := condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have h2 := condExp_mono (m := F i) ((row.fourth i).integrable one_le_two)
      (integrable_const b) (by
        filter_upwards [row.bound i] with w hw
        have he := pow_le_pow_left₀ (abs_nonneg _) hw 2
        rw [sq_abs,mul_pow,Real.sq_sqrt hv.le] at he
        exact he)
    rw [condExp_const (row.history.le i)] at h2
    exact h1.and h2
  filter_upwards [hq,ae_all_iff.mpr ha] with w hw hp
  refine ⟨variance_block_mass (fun i ↦ a i w) hb hp,?_⟩
  intro i
  let p := ∑ k ∈ Iio i, a k w
  let j := J i w
  have pn : 0 ≤ p := sum_nonneg fun k _ ↦ (hp k).1
  have pv : p ≤ v := (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun k _ _ ↦ (hp k).1)).trans_eq hw
  have hl : (j : ℝ)*b ≤ p := (le_div_iff₀ hb).mp (Nat.floor_le (div_nonneg pn hb.le))
  have hu : p < ((j : ℝ)+1)*b := (div_lt_iff₀ hb).mp (Nat.lt_floor_add_one _)
  have e : (∑ k ∈ Iic i, a k w) = a i w + p := by
    rw [show Iic i = insert i (Iio i) by ext k; simp [le_iff_eq_or_lt],sum_insert (by simp)]
  have hj : (j : ℝ)*d^2 ≤ 1 := by
    apply le_of_mul_le_mul_right _ hv
    rw [one_mul,mul_assoc]
    exact hl.trans pv
  have he : (replacementState μ X F v d x i w).2 =
      (v - (a i w + p)) / v + 3*d^2 := by
    rw [← e]
    rfl
  dsimp only
  rw [he]
  refine ⟨Nat.floor_mono (div_le_div_of_nonneg_right pv hb.le),?_,?_,?_,?_⟩
  · nlinarith only [hj,sq_pos_of_pos hd]
  · have h := (hp i).2
    unfold b at h hu
    field_simp
    linarith only [h,hu]
  · unfold b at hl
    field_simp
    linarith only [hl,(hp i).1]
  · linarith only [hj]

end ELU
