/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.FiniteSums
public import ELU.Probability.PredictableVariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Doob's conditional L² inequality for a finite martingale difference row

The proof telescopes a deterministic inequality with a predictable
multiplier. The maximum includes the zero partial sum, even for an empty row.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
namespace ELU

variable {Ω : Type*} {n : ℕ} {X : Fin n → Ω → ℝ}

/-- Maximum absolute partial sum over the specified end indices and time zero.
An end index i includes the increment at i. -/
noncomputable def partialSumMax (X : Fin n → Ω → ℝ) (s : Finset (Fin n)) (w : Ω) :=
  s.fold max 0 fun i ↦ |∑ j ∈ Iic i, X j w|

/-- The maximum is nonnegative, including at the start of a row. -/
theorem partialSumMax_nonneg (X : Fin n → Ω → ℝ) (s : Finset (Fin n)) (w : Ω) :
    0 ≤ partialSumMax X s w := by
  unfold partialSumMax
  rw [le_fold_max]
  exact .inl le_rfl

/-- A partial sum at any included time is controlled by the maximum. -/
theorem abs_sum_le_partialSumMax {s : Finset (Fin n)} {i : Fin n} (hi : i ∈ s)
    (X : Fin n → Ω → ℝ) (w : Ω) :
    |∑ j ∈ Iic i, X j w| ≤ partialSumMax X s w := by
  unfold partialSumMax
  rw [le_fold_max]
  exact .inr ⟨i,hi,le_rfl⟩

/-- Multiplier evaluated before the next increment. -/
noncomputable def doobMultiplier (X : Fin n → Ω → ℝ) (i : Fin n) (w : Ω) :=
  if 0 ≤ ∑ j ∈ Iio i, X j w then -4 * partialSumMax X (Iio i) w
  else 4 * partialSumMax X (Iio i) w

/-- One-step inequality for the potential 2m² − 4m|s|. -/
theorem doob_step (s x m : ℝ) (hm : 0 ≤ m) :
    let r := max |x+s| m
    (2*r^2 - 4*r*|x+s|) - (2*m^2 - 4*m*|s|) ≤ (if 0 ≤ s then -4*m else 4*m)*x := by
  intro r
  have he : 2*r^2 - 4*r*|x+s| ≤ 2*m^2 - 4*m*|x+s| := by
    unfold r
    rcases le_total |x+s| m with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h]
      nlinarith only [sq_nonneg (m-|x+s|)]
  split
  next h =>
    rw [abs_of_nonneg h]
    nlinarith only [he,mul_le_mul_of_nonneg_left (le_abs_self (x+s)) hm]
  next h =>
    rw [abs_of_neg (not_le.mp h)]
    nlinarith only [he,mul_le_mul_of_nonneg_left (neg_le_abs (x+s)) hm]

/-- Pathwise L² maximal inequality with the predictable sum retained. -/
theorem doob_pathwise (X : Fin n → Ω → ℝ) (w : Ω) :
    partialSumMax X univ w ^ 2 ≤
      4 * (∑ i, X i w)^2 + ∑ i, doobMultiplier X i w * X i w := by
  let P (s : Finset (Fin n)) := 2 * partialSumMax X s w ^ 2 -
    4 * partialSumMax X s w * |∑ i ∈ s, X i w|
  have he : P univ - P ∅ ≤ ∑ i, doobMultiplier X i w * X i w := by
    rw [← initial_segment_telescope P]
    apply sum_le_sum
    intro i _
    have hi : Iic i = insert i (Iio i) := by ext j; simp [le_iff_eq_or_lt]
    have hm : partialSumMax X (Iic i) w =
        max |∑ j ∈ Iic i, X j w| (partialSumMax X (Iio i) w) := by
      unfold partialSumMax
      conv => lhs; arg 4; rw [hi]
      rw [fold_insert (show i ∉ Iio i by simp)]
    unfold P
    rw [hm, hi, sum_insert (show i ∉ Iio i by simp)]
    exact doob_step _ _ _ (partialSumMax_nonneg X (Iio i) w)
  have h0 : P ∅ = 0 := by simp [P,partialSumMax]
  rw [h0,sub_zero] at he
  unfold P at he
  nlinarith only [he,sq_nonneg (partialSumMax X univ w - 2*|∑ i, X i w|),
    sq_abs (∑ i, X i w)]

variable {G : MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Fin n → MeasurableSpace Ω}

/-- The maximum uses only the information available at the selected times. -/
theorem partialSumMax_measurable (s : Finset (Fin n))
    (hm : ∀ i ∈ s, ∀ j ≤ i, Measurable (X j)) : Measurable (partialSumMax X s) := by
  induction s using Finset.induction_on with
  | empty => exact measurable_const (a := (0:ℝ))
  | insert i s hi ih =>
    have e : partialSumMax X (insert i s) = fun w ↦
        max |∑ j ∈ Iic i, X j w| (partialSumMax X s w) := by
      funext w
      simp only [partialSumMax, fold_insert hi]
    rw [e]
    simp only [← Real.norm_eq_abs]
    exact (Finset.measurable_sum _ (fun j hj ↦
      hm i (mem_insert_self _ _) j (mem_Iic.mp hj))).norm.max
        (ih fun k hk ↦ hm k (mem_insert_of_mem hk))

omit [IsProbabilityMeasure μ] in
/-- Square integrability follows from finiteness of the row. -/
theorem partialSumMax_memLp (hm : ∀ i, Measurable (X i)) (hi : ∀ i, MemLp (X i) 2 μ)
    (s : Finset (Fin n)) : MemLp (partialSumMax X s) 2 μ := by
  have hu : MemLp (fun w ↦ ∑ i, ‖X i w‖) 2 μ := memLp_finsetSum univ fun i _ ↦ (hi i).norm
  apply hu.mono' (partialSumMax_measurable s (fun _ _ j _ ↦ hm j)).aestronglyMeasurable
  refine Eventually.of_forall fun w ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (partialSumMax_nonneg _ _ _)]
  unfold partialSumMax
  rw [fold_max_le]
  refine ⟨sum_nonneg fun _ _ ↦ norm_nonneg _,fun i _ ↦ ?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_sum_le _ _).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ ↦ norm_nonneg _))

/-- Conditional centering of a finite martingale transform with predictable
square-integrable multipliers, given any initial information G. -/
theorem condExp_predictable_sum (hg : ∀ i, G ≤ F i)
    (h : PriorHistory X F) (hi : ∀ i, MemLp (X i) 2 μ)
    (hz : ∀ i, μ[X i | F i] =ᵐ[μ] fun _ ↦ 0)
    {Y : Fin n → Ω → ℝ} (hy : ∀ i, Measurable[F i] (Y i)) (hl : ∀ i, MemLp (Y i) 2 μ) :
    μ[∑ i, Y i * X i | G] =ᵐ[μ] 0 := by
  have hp (i) := (hl i).integrable_mul (hi i)
  have he (i) : μ[Y i * X i | G] =ᵐ[μ] 0 := by
    have hc : μ[Y i * X i | F i] =ᵐ[μ] 0 := by
      have eq := condExp_mul_of_stronglyMeasurable_left (hy i).stronglyMeasurable
        (hp i) ((hi i).integrable one_le_two)
      filter_upwards [eq,hz i] with w hw hw'
      rw [hw, Pi.mul_apply, hw', mul_zero, Pi.zero_apply]
    refine (condExp_condExp_of_le (μ := μ) (f := Y i * X i) (hg i) (h.le i)).symm.trans
      ((condExp_congr_ae (m := G) hc).trans ?_)
    rw [condExp_zero]
  apply (condExp_finsetSum (s := univ) (fun i _ ↦ hp i) G).trans
  filter_upwards [ae_all_iff.mpr he] with w hw
  simp only [Finset.sum_apply, hw, Pi.zero_apply, sum_const_zero]

/-- Doob's conditional L² bound. The initial sigma field G may contain
arbitrary information available before every increment. -/
theorem doob_maximal_second_cond (hg : ∀ i, G ≤ F i)
    (hm : ∀ i, Measurable (X i)) (h : PriorHistory X F) (hi : ∀ i, MemLp (X i) 2 μ)
    (hz : ∀ i, μ[X i | F i] =ᵐ[μ] fun _ ↦ 0) :
    μ[(fun w ↦ partialSumMax X univ w ^ 2) | G] ≤ᵐ[μ]
      fun w ↦ 4 * μ[(fun w ↦ (∑ i, X i w)^2) | G] w := by
  have hy (i) : Measurable[F i] (doobMultiplier X i) := by
    have hs : Measurable[F i] (partialSumMax X (Iio i)) :=
      partialSumMax_measurable (m := F i) _ fun j hj k hk ↦
        h.observed k i (hk.trans_lt (mem_Iio.mp hj))
    have ht : Measurable[F i] (fun w ↦ ∑ j ∈ Iio i, X j w) :=
      Finset.measurable_sum _ fun j hj ↦ h.observed j i (mem_Iio.mp hj)
    exact Measurable.ite (measurableSet_le measurable_const ht)
      (measurable_const.mul hs) (measurable_const.mul hs)
  have hl (i) : MemLp (doobMultiplier X i) 2 μ := by
    apply ((partialSumMax_memLp hm hi (Iio i)).const_mul (4 : ℝ)).mono'
      ((hy i).mono (h.le i) le_rfl).aestronglyMeasurable
    refine Eventually.of_forall fun w ↦ ?_
    rw [Real.norm_eq_abs,doobMultiplier]
    split <;> rw [abs_mul,abs_of_nonneg (partialSumMax_nonneg _ _ _)] <;> norm_num
  let T := fun w ↦ (∑ i, X i w)^2
  let U := ∑ i, doobMultiplier X i * X i
  have ht : Integrable T μ := (memLp_finsetSum univ fun i _ ↦ hi i).integrable_sq
  have hu : Integrable U μ := integrable_finsetSum' _ fun i _ ↦ (hl i).integrable_mul (hi i)
  have he := condExp_mono (m := G) (partialSumMax_memLp hm hi univ).integrable_sq
    ((ht.smul (4 : ℝ)).add hu) (Eventually.of_forall fun w ↦ by
      simpa only [T,U,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Pi.mul_apply]
        using doob_pathwise X w)
  filter_upwards [he,condExp_add (ht.smul (4 : ℝ)) hu G,condExp_smul (μ := μ) (4 : ℝ) T G,
    condExp_predictable_sum hg h hi hz hy hl] with w hw hw' he' h0
  change μ[_ | G] w ≤ μ[(4:ℝ) • T + U | G] w at hw
  change μ[U | G] w = 0 at h0
  rw [hw',Pi.add_apply,he',h0,add_zero] at hw
  exact hw

/-- Unconditional version of the finite-row L² maximal inequality. -/
theorem doob_maximal_second (hm : ∀ i, Measurable (X i)) (h : PriorHistory X F)
    (hi : ∀ i, MemLp (X i) 2 μ) (hz : ∀ i, μ[X i | F i] =ᵐ[μ] fun _ ↦ 0) :
    (∫ w, partialSumMax X univ w ^ 2 ∂μ) ≤ 4 * ∫ w, (∑ i, X i w)^2 ∂μ := by
  obtain ⟨w,hw⟩ := (doob_maximal_second_cond (fun _ ↦ bot_le) hm h hi hz).exists
  simpa only [condExp_bot] using hw

end ELU
