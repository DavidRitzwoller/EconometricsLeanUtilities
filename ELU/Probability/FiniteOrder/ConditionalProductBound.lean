/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.FiniteOrder.ConditionalOrthogonality
public import Mathlib.Probability.CondVar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Conditional Cauchy–Schwarz with a common background

Only the multipliers are assumed bounded in the intermediate product
identity. The final estimate uses just the two marginal second moments.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology ENNReal
namespace ELU.FiniteOrder

variable {Ω E ι : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ι → Ω → E}

/-- A sum of conditional second moments. -/
noncomputable def condEnergy (μ : Measure Ω) (m : MeasurableSpace Ω) (F : ι → Ω → ℝ) :=
  ∑ i, μ[F i ^ 2 | m]

variable {H : Finset ι} {F G : ι → Ω → ℝ}

omit [DecidableEq ι] in
theorem condEnergy_sqrt (h : Sample μ W) (H : Finset ι) (F : ι → Ω → ℝ) :
    MemLp (fun w ↦ √(condEnergy μ (info W H) F w)) 2 μ ∧
    mass μ (fun w ↦ √(condEnergy μ (info W H) F w)) = energy μ F := by
  have hi : Integrable (condEnergy μ (info W H) F) μ :=
    integrable_finsetSum' _ fun _ _ ↦ integrable_condExp
  have he : (fun w ↦ √(condEnergy μ (info W H) F w) ^ 2) =ᵐ[μ]
      condEnergy μ (info W H) F := by
    have hn i : 0 ≤ᵐ[μ] μ[F i ^ 2 | info W H] :=
      condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
    filter_upwards [ae_all_iff.mpr hn] with w hw
    apply Real.sq_sqrt
    rw [condEnergy,Finset.sum_apply]
    exact sum_nonneg fun i _ ↦ hw i
  refine ⟨(memLp_two_iff_integrable_sq hi.aemeasurable.sqrt.aestronglyMeasurable).mpr
    (hi.congr he.symm), (integral_congr_ae he).trans ?_⟩
  simp only [condEnergy,Finset.sum_apply]
  rw [integral_finsetSum _ fun _ _ ↦ integrable_condExp]
  exact sum_congr rfl fun _ _ ↦ integral_condExp (h.le _)

omit [DecidableEq ι] in
theorem conditional_l1 (h : Sample μ W) {Z : Ω → ℝ} (hz : MemLp Z 2 μ)
    (hb : μ[Z ^ 2 | info W H] ≤ᵐ[μ] condEnergy μ (info W H) F * condEnergy μ (info W H) G) :
    (∫ w, |Z w| ∂μ) ≤ √(energy μ F) * √(energy μ G) := by
  obtain ⟨ha,ea⟩ := condEnergy_sqrt h H F
  obtain ⟨hc,ec⟩ := condEnergy_sqrt h H G
  rw [← ea,← ec,← integral_condExp (h.le H) (f := fun w ↦ |Z w|)]
  refine (integral_mono_ae integrable_condExp (ha.integrable_mul hc).abs ?_).trans
    (integral_abs_mul ha hc)
  have he := condVar_ae_eq_condExp_sq_sub_sq_condExp (h.le H) hz.abs
  have hn : 0 ≤ᵐ[μ] condVar (info W H) |Z| μ :=
    condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hx : |Z| ^ 2 = Z ^ 2 := by ext; simp
  rw [hx] at he
  have hn' i : 0 ≤ᵐ[μ] μ[F i ^ 2 | info W H] :=
    condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
  filter_upwards [he,hn,hb,ae_all_iff.mpr hn'] with w hw hh ht hf
  rw [hw,Pi.sub_apply,Pi.pow_apply] at hh
  rw [Pi.mul_apply] at ht
  refine le_of_sq_le_sq ((sub_nonneg.mp hh).trans (ht.trans ?_)) (abs_nonneg _)
  rw [Pi.mul_apply,sq_abs,← Real.sqrt_mul (show 0 ≤ condEnergy μ (info W H) F w from ?_)]
  · exact (Real.sq_sqrt ((sq_nonneg _).trans ((sub_nonneg.mp hh).trans ht))).symm.le
  · rw [condEnergy,Finset.sum_apply]
    exact sum_nonneg fun i _ ↦ hf i

/-- Factor the conditional product of squares by removing the independent site. -/
theorem square_factor (h : Sample μ W) {i : ι} (hi : i ∉ H) {X Y : Ω → ℝ}
    (hm : Measurable[info W (insert i H)] X) (hn : Measurable[others W i] Y)
    (hx : MemLp X 2 μ) (hy : MemLp Y ∞ μ) :
    μ[(X * Y) ^ 2 | info W H] =ᵐ[μ] μ[X ^ 2 | info W H] * μ[Y ^ 2 | info W H] := by
  have hx' : Integrable (X ^ 2) μ := hx.integrable_sq
  have hy' : Integrable (Y ^ 2) μ := (hy.mono_exponent (by simp : (2 : ℝ≥0∞) ≤ ∞)).integrable_sq
  have ht : Integrable (X ^ 2 * Y ^ 2) μ := by
    rw [← mul_pow]
    exact (show MemLp (X * Y) 2 μ from hx.mul hy).integrable_sq
  have he := h.erase i (show Measurable[info W (insert i H)] (X ^ 2) from hm.pow_const 2) hx'
  rw [erase_insert hi] at he
  have hn' : Measurable[others W i] (Y ^ 2) := hn.pow_const 2
  have ha := (condExp_mul_of_stronglyMeasurable_right hn'.stronglyMeasurable ht hx').trans
    (he.mul EventuallyEq.rfl)
  have hu : Integrable (μ[X ^ 2 | info W H] * Y ^ 2) μ := integrable_condExp.congr ha
  rw [mul_pow]
  exact (condExp_condExp_of_le (info_others hi) (h.le _)).symm.trans
    ((condExp_congr_ae ha).trans (condExp_mul_of_stronglyMeasurable_left
      stronglyMeasurable_condExp hu hy'))

/-- A separate family multiplied by bounded functions of the other block. -/
theorem Separate.dot (h : Sample μ W) (hf : Separate μ W H F)
    (hm : ∀ i, Measurable[info W (insert i H)] (F i)) {Y : ι → Ω → ℝ}
    (hy : ∀ i, MemLp (Y i) ∞ μ) (hn : ∀ i, F i ≠ 0 → ∀ j, Measurable[others W i] (Y j))
    (hb : ∀ i, μ[Y i ^ 2 | info W H] ≤ᵐ[μ] condEnergy μ (info W H) G) :
    (∫ w, |∑ i, F i w * Y i w| ∂μ) ≤ √(energy μ F) * √(energy μ G) := by
  let Z := fun i ↦ F i * Y i
  have hz (i) : MemLp (Z i) 2 μ := (hf.lp i).mul (hy i)
  have he (i) (hi : Z i ≠ 0) : F i ≠ 0 := fun e ↦ hi (by simp [Z,e])
  have hs : Separate μ W H Z := by
    refine ⟨hz,fun i ↦ ?_,fun i hi ↦ by simp [Z,hf.absent i hi],
      fun i hi h₀ j hj ↦ (hf.off i hi (he i h₀) j hj).mul (hn i (he i h₀) j)⟩
    by_cases e : F i = 0
    · simp [Z,e]
    exact (condExp_mul_of_stronglyMeasurable_right (hn i e i).stronglyMeasurable
      ((hz i).integrable one_le_two) ((hf.lp i).integrable one_le_two)).trans
        (((hf.zero i).mul EventuallyEq.rfl).trans (by rw [zero_mul]))
  have ha i : μ[Z i ^ 2 | info W H] ≤ᵐ[μ]
      μ[F i ^ 2 | info W H] * condEnergy μ (info W H) G := by
    by_cases e : F i = 0
    · simp only [Z,e,zero_mul,zero_pow (by decide : (2 : ℕ) ≠ 0),condExp_zero]
      exact EventuallyLE.rfl
    have hp : 0 ≤ᵐ[μ] μ[F i ^ 2 | info W H] :=
      condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
    refine (square_factor h (fun hi ↦ e (hf.absent i hi)) (hm i) (hn i e i)
      (hf.lp i) (hy i)).le.trans ?_
    filter_upwards [hp,hb i] with w hw ht
    exact mul_le_mul_of_nonneg_left ht hw
  have hl := memLp_finsetSum' univ fun i _ ↦ hz i
  have ht : (fun w ↦ ∑ i, F i w * Y i w) = ∑ i, Z i := by ext; simp [Z,Finset.sum_apply]
  simp_rw [show ∀ w, (∑ i, F i w * Y i w) = (∑ i, Z i) w from congrFun ht]
  refine conditional_l1 h hl ((hs.square h).le.trans ?_)
  filter_upwards [ae_all_iff.mpr ha] with w hw
  rw [condEnergy,sum_mul,Finset.sum_apply,Finset.sum_apply]
  exact sum_le_sum fun i _ ↦ hw i

end ELU.FiniteOrder
