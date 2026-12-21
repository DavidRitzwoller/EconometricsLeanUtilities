/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.MartingaleFourth
public import ELU.Literature.Haeusler.Statement
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Stopping before predictable variance exceeds the target
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
namespace ELU

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {X : Fin n → Ω → ℝ} {F : Fin n → MeasurableSpace Ω}

/-- Discard the crossing increment and everything after it. -/
def varianceCrossed (μ : Measure Ω) (X : Fin n → Ω → ℝ)
    (F : Fin n → MeasurableSpace Ω) (v : ℝ) (i : Fin n) :=
  {w | v < ∑ j ∈ Iic i, μ[X j ^ 2 | F j] w}

omit [IsProbabilityMeasure μ] in
theorem varianceCrossed_measurable (h : PriorHistory X F) (v : ℝ) (i : Fin n) :
    MeasurableSet[F i] (varianceCrossed μ X F v i) :=
  measurableSet_lt measurable_const (Finset.measurable_sum _ fun _ hj ↦
    (stronglyMeasurable_condExp.mono (h.mono (mem_Iic.mp hj))).measurable)

/-- The unused budget is bounded by the total shortfall or by one crossing
step. The sum of the omitted variances is controlled at the same time. -/
theorem variance_crossing_bounds (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    {v : ℝ} (hv : 0 ≤ v) :
    let T := ∑ i, if v < ∑ j ∈ Iic i, a j then a i else 0
    let D := (∑ i, a i) - v
    0 ≤ T - D ∧ (T - D) ^ 2 ≤ D ^ 2 + ∑ i, a i ^ 2 ∧
      T ^ 2 ≤ 2 * D ^ 2 + 2 * ∑ i, a i ^ 2 := by
  classical
  let U := univ.filter fun i ↦ v < ∑ j ∈ Iic i, a j
  have hm {i j : Fin n} (h : i ≤ j) : (∑ k ∈ Iic i, a k) ≤ ∑ k ∈ Iic j, a k :=
    sum_le_sum_of_subset_of_nonneg (Iic_subset_Iic.mpr h) (fun k _ _ ↦ ha k)
  have hs : 0 ≤ ∑ i, a i ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg _
  dsimp only
  rw [← sum_filter]
  by_cases hu : U.Nonempty
  · let i := U.min' hu
    have hi : v < ∑ j ∈ Iic i, a j := (mem_filter.mp (min'_mem U hu)).2
    have hbefore : (∑ j ∈ Iio i, a j) ≤ v := by
      by_cases h : (Iio i).Nonempty
      · let j := (Iio i).max' h
        have he : Iio i = Iic j := by
          ext k
          exact ⟨fun hk ↦ mem_Iic.mpr (le_max' _ _ hk),fun hk ↦ mem_Iio.mpr
            (lt_of_le_of_lt (mem_Iic.mp hk) (mem_Iio.mp (max'_mem _ h)))⟩
        rw [he]
        by_contra! hx
        exact (not_le_of_gt (mem_Iio.mp (max'_mem _ h)))
          (min'_le U j (mem_filter.mpr ⟨mem_univ _,hx⟩))
      · rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
        exact hv
    have he : U = (Iio i)ᶜ := by
      ext k
      simp only [U,mem_filter,mem_univ,true_and,mem_compl,mem_Iio,not_lt]
      exact ⟨fun hk ↦ min'_le U k (mem_filter.mpr ⟨mem_univ _,hk⟩),
        fun hk ↦ hi.trans_le (hm hk)⟩
    have htotal : (∑ j ∈ Iio i, a j) + (∑ j ∈ U, a j) = ∑ j, a j := by
      rw [he,sum_add_sum_compl]
    have hins : Iic i = insert i (Iio i) := by
      ext k
      simp [le_iff_eq_or_lt]
    rw [hins,sum_insert (by simp)] at hi
    have hsmall : 0 ≤ (∑ j ∈ U, a j) - ((∑ j, a j) - v) := by linarith
    have hbig : (∑ j ∈ U, a j) - ((∑ j, a j) - v) ≤ a i := by linarith
    have hsq := (pow_le_pow_left₀ hsmall hbig 2).trans
      (single_le_sum (f := fun j ↦ a j ^ 2) (fun j _ ↦ sq_nonneg _) (mem_univ i))
    refine ⟨hsmall,hsq.trans (le_add_of_nonneg_left (sq_nonneg _)),?_⟩
    change (∑ j ∈ U, a j) ^ 2 ≤ _
    nlinarith only [hsq,sq_nonneg ((∑ j ∈ U, a j) - 2 * ((∑ j, a j) - v))]
  · have he := not_nonempty_iff_eq_empty.mp hu
    have htot : (∑ j, a j) ≤ v := by
      by_cases h : (univ : Finset (Fin n)).Nonempty
      · let i := univ.max' h
        have hi : Iic i = univ := by
          ext j
          exact iff_of_true (mem_Iic.mpr (le_max' _ _ (mem_univ j))) (mem_univ _)
        by_contra! hx
        exact hu ⟨i,mem_filter.mpr ⟨mem_univ _,by rwa [hi]⟩⟩
      · rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
        exact hv
    unfold U at he
    rw [he,sum_empty]
    constructor
    · linarith
    constructor <;> nlinarith [sq_nonneg ((∑ j, a j) - v)]


/-- Split at the first strict crossing. The retained row has predictable
variation at most V. Its mean squared shortfall and the fourth moment of
the discarded sum are both controlled by the original error budget. -/
theorem haeusler_stopping (hm : ∀ i, Measurable (X i)) (h : PriorHistory X F)
    (h4 : ∀ i, MemLp (X i ^ 2) 2 μ) (hz : ∀ i, μ[X i | F i] =ᵐ[μ] fun _ ↦ 0) :
    let v := incrementVariance μ X
    let U := varianceCrossed μ X F v
    let R := fun i ↦ ((U i)ᶜ).indicator (X i)
    let Y := fun i ↦ (U i).indicator (X i)
    (∀ᵐ w ∂μ, predictableTotal μ R F w ≤ v) ∧
    (∫ w, (v - predictableTotal μ R F w) ^ 2 ∂μ) ≤
      predictableEnergy μ X F + incrementFourth μ X ∧
    (∫ w, ((∑ i, Y i w) ^ 2) ^ 2 ∂μ) ≤
      224 * predictableEnergy μ X F + 366 * incrementFourth μ X := by
  classical
  let v := incrementVariance μ X
  let U := varianceCrossed μ X F v
  let R := fun i ↦ ((U i)ᶜ).indicator (X i)
  let Y := fun i ↦ (U i).indicator (X i)
  have hv : 0 ≤ v := sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hu : ∀ i, MeasurableSet[F i] (U i) := varianceCrossed_measurable h v
  obtain ⟨ym,yh,y4,yz,yB,ye⟩ := predictable_mask hm h h4 hz hu
  obtain ⟨_,_,r4,_,_,re⟩ := predictable_mask hm h h4 hz (fun i ↦ MeasurableSet.compl (hu i))
  let a := fun i ↦ μ[X i ^ 2 | F i]
  let Z := fun w ↦ predictableError μ X F w ^ 2 + ∑ i, (a i w) ^ 2
  have ha (i) : ∀ᵐ w ∂μ, 0 ≤ a i w := condExp_nonneg
    (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hp : ∀ᵐ w ∂μ, predictableTotal μ R F w ≤ v ∧
      (v - predictableTotal μ R F w) ^ 2 ≤ Z w ∧
      predictableTotal μ Y F w ^ 2 ≤ 2 * Z w := by
    filter_upwards [ae_all_iff.mpr ha,ae_all_iff.mpr ye,ae_all_iff.mpr re] with w hw hy hr
    have ht : predictableTotal μ Y F w =
        ∑ i, if v < ∑ j ∈ Iic i, a j w then a i w else 0 := by
      apply sum_congr rfl
      intro i _
      exact (hy i).trans (by simp [Set.indicator,U,varianceCrossed,a])
    have hs : predictableTotal μ R F w + predictableTotal μ Y F w = ∑ i, a i w := by
      unfold predictableTotal
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      dsimp only [Y,R]
      rw [hr i,hy i]
      by_cases e : w ∈ U i <;> simp [Set.indicator,e,a]
    have hb := variance_crossing_bounds (fun i ↦ a i w) hw hv
    dsimp only at hb
    rw [← ht,← hs] at hb
    unfold Z predictableError
    change _ ∧ _ ≤ ((∑ i, a i w) - v) ^ 2 + _ ∧ _ ≤ 2 * (((∑ i, a i w) - v) ^ 2 + _)
    rw [← hs]
    exact ⟨by linarith only [hb.1],by linarith only [hb.2.1],by linarith only [hb.2.2]⟩
  have hi : MemLp (predictableError μ X F) 2 μ :=
    (memLp_finsetSum univ fun i _ ↦ (h4 i).condExp (m := F i) one_le_two).sub (memLp_const _)
  have hj (i) : Integrable (fun w ↦ a i w ^ 2) μ :=
    ((h4 i).condExp (m := F i) one_le_two).integrable_sq
  have hk := integrable_finsetSum univ fun i _ ↦ hj i
  have hZ : Integrable Z μ := hi.integrable_sq.add hk
  have H : (∫ w, Z w ∂μ) ≤ predictableEnergy μ X F + incrementFourth μ X := by
    unfold Z
    rw [integral_add hi.integrable_sq hk,integral_finsetSum univ fun i _ ↦ hj i]
    refine add_le_add le_rfl (sum_le_sum ?_)
    intro i _
    have e := integral_sq_sub_eq_condexp_decomposition μ (h.le i) _ (h4 i) 0
    simp only [sub_zero] at e
    exact (le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _)).trans_eq e.symm
  have hy : MemLp (predictableTotal μ Y F) 2 μ :=
    memLp_finsetSum univ fun i _ ↦ (y4 i).condExp one_le_two
  have hr : MemLp (predictableTotal μ R F) 2 μ :=
    memLp_finsetSum univ fun i _ ↦ (r4 i).condExp one_le_two
  refine ⟨hp.mono fun _ hw ↦ hw.1,?_,?_⟩
  · exact (integral_mono_ae ((memLp_const v).sub hr).integrable_sq hZ
      (hp.mono fun _ hw ↦ hw.2.1)).trans H
  · have H' := integral_mono_ae hy.integrable_sq (hZ.const_mul 2) (hp.mono fun _ hw ↦ hw.2.2)
    rw [integral_const_mul] at H'
    refine (martingale_fourth_predictable ym yh y4 yz).trans ?_
    change 142 * incrementFourth μ Y + 112 * (∫ w, predictableTotal μ Y F w ^ 2 ∂μ) ≤ _
    change incrementFourth μ Y ≤ _ at yB
    linarith only [H,H',yB]

end ELU
