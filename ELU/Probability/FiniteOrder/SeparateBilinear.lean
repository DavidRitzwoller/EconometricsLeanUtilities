/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.FiniteOrder.ConditionalProductBound
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Bilinear sums of separate groups

Truncate the weighted row sums before squaring. The limit uses
dominated convergence with integrable products of two L² inputs.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology ENNReal
namespace ELU.FiniteOrder

variable {Ω E ι : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ι → Ω → E}

/-- Full matrix with its diagonal set to zero. -/
structure Weights (K : ι → ι → ℝ) (m : ℝ) : Prop where
  nonneg : 0 ≤ m
  diagonal : ∀ i, K i i = 0
  symm : ∀ i j, K i j = K j i
  entry : ∀ i j, |K i j| ≤ 1
  row : ∀ i, ∑ j, |K i j| ≤ m

/-- Bilinear statistic with deterministic weights. -/
noncomputable def form (K : ι → ι → ℝ) (F G : ι → Ω → ℝ) (w : Ω) :=
  ∑ i, ∑ j, K i j * F i w * G j w

variable {H : Finset ι} {F G : ι → Ω → ℝ} {K : ι → ι → ℝ} {m : ℝ}

omit [DecidableEq ι] [IsProbabilityMeasure μ] in
theorem form_int (K : ι → ι → ℝ) (hf : ∀ i, MemLp (F i) 2 μ) (hg : ∀ i, MemLp (G i) 2 μ) :
    Integrable (form K F G) μ :=
  integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    ((hf i).const_mul (K i j)).integrable_mul (hg j)

/-- Fixed partition estimate for products with no mutual dependence. -/
theorem separate_bilinear (h : Sample μ W) (hk : Weights K m)
    (hf : Separate μ W H F) (hg : Separate μ W H G)
    (hm : ∀ i, Measurable[info W (insert i H)] (F i))
    (hn : ∀ i, F i ≠ 0 → ∀ j, Measurable[others W i] (G j)) :
    (∫ w, |form K F G w| ∂μ) ≤ √(energy μ F) * √(energy μ G) := by
  let Y (i) := ∑ j, K i j • G j
  have hy i : MemLp (Y i) 2 μ := memLp_finsetSum' _ fun j _ ↦ (hg.lp j).const_smul _
  let T (n : ℕ) (i : ι) := {w | |Y i w| ≤ (n : ℝ)}
  let Z (n : ℕ) (i : ι) := (T n i).indicator (Y i)
  have hz n i : MemLp (Z n i) ∞ μ := by
    have ht : NullMeasurableSet (T n i) μ :=
      nullMeasurableSet_le (hy i).abs.aemeasurable aemeasurable_const
    refine MemLp.of_bound (((hy i).indicator ht).aestronglyMeasurable) (n : ℝ)
      (Eventually.of_forall fun w ↦ ?_)
    unfold Z
    by_cases e : w ∈ T n i
    · rw [Set.indicator_of_mem e,Real.norm_eq_abs]; exact e
    rw [Set.indicator_of_notMem e,norm_zero]; positivity
  have hm' n i (hi : F i ≠ 0) j : Measurable[others W i] (Z n j) := by
    have ha : Measurable[others W i] (Y j) := Finset.sum_induction _ _
      (fun _ _ ↦ Measurable.add) measurable_const (fun k _ ↦ measurable_const.mul (hn i hi k))
    have hb : Measurable[others W i] (fun w ↦ |Y j w|) := by
      simp_rw [← Real.norm_eq_abs]
      exact measurable_norm.comp ha
    exact ha.indicator (measurableSet_le hb measurable_const)
  have ha n i w : |Z n i w| ≤ |Y i w| := by
    by_cases e : w ∈ T n i <;> simp [Z,e]
  have hb n i : μ[Z n i ^ 2 | info W H] ≤ᵐ[μ] condEnergy μ (info W H) G := by
    refine EventuallyLE.trans ?_ (hg.weighted h (hk.entry i))
    have he : MemLp (Z n i) 2 μ := (hz n i).mono_exponent (by simp)
    refine condExp_mono (show Integrable (Z n i ^ 2) μ from he.integrable_sq)
      (show Integrable (Y i ^ 2) μ from (hy i).integrable_sq) (Eventually.of_forall fun w ↦ ?_)
    rw [Pi.pow_apply,Pi.pow_apply]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (ha n i w) 2
  have he : form K F G = fun w ↦ ∑ i, F i w * Y i w := by
    ext w
    simp only [form,Y,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  rw [he]
  let U := fun n w ↦ |∑ i, F i w * Z n i w|
  have hu n : Integrable (U n) μ :=
    (integrable_finsetSum _ fun i _ ↦ (hf.lp i).integrable_mul
      ((hz n i).mono_exponent (by simp : (2 : ℝ≥0∞) ≤ ∞))).abs
  refine le_of_tendsto (tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (l := atTop) (f := fun w ↦ |∑ i, F i w * Y i w|) (F := U) (fun w ↦ ∑ i, |F i w * Y i w|)
    (Eventually.of_forall fun n ↦ (hu n).aestronglyMeasurable) ?_
    (integrable_finsetSum _ fun i _ ↦ ((hf.lp i).integrable_mul (hy i)).abs) ?_)
    (Eventually.of_forall fun n ↦ hf.dot h hm (hz n) (hm' n) (hb n))
  · refine Eventually.of_forall fun n ↦ Eventually.of_forall fun w ↦ ?_
    unfold U
    rw [Real.norm_eq_abs,abs_abs]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (ha n i w) (abs_nonneg _)
  · refine Eventually.of_forall fun w ↦ tendsto_const_nhds.congr' ?_
    have ht : ∀ᶠ n : ℕ in atTop, ∀ i, w ∈ T n i :=
      eventually_all.mpr fun i ↦ tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
    filter_upwards [ht] with n hw
    simp [U,Z,hw]

end ELU.FiniteOrder
