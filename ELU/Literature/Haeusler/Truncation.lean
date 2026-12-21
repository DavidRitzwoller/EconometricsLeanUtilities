/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Literature.Haeusler.Completion
public import ELU.Probability.MartingaleTruncation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Haeusler (1988), Section 2, at δ = 1

Use β = d² and leave the row in its original units. The middle of the proof
must still supply the estimate for a bounded row with a small variance gap.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
namespace ELU

/-- The recursive error term at the balanced scale in (2.28) can be
absorbed without taking fractional powers. -/
theorem haeusler_absorb {D K d : ℝ} (hk : 0 ≤ K) (hd : 0 < d)
    (h : D ^ 4 ≤ K * (D ^ 3 * d + d ^ 4)) : D ≤ (2*K + 1)*d := by
  by_cases e : D ≤ d
  · exact e.trans (by nlinarith)
  have hp := hd.trans (lt_of_not_ge e)
  have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le (le_of_not_ge e) 3) hd.le
  apply le_of_mul_le_mul_left _ (show 0 < D ^ 3 by positivity)
  nlinarith only [h,mul_le_mul_of_nonneg_left h3 hk,mul_nonneg (pow_nonneg hp.le 3) hd.le]

/-- The remaining block estimate for the recentered row. The scale d is
dimensionless. D is the actual uniform CDF error before the extra signs. -/
def HaeuslerBlocks (Ω : Type*) [MeasurableSpace Ω] (K : ℝ) : Prop :=
  ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) (_ : 0 < n)
    (Y : Fin n → Ω → ℝ) (F : Fin n → MeasurableSpace Ω),
    (∀ i, Measurable (Y i)) → PriorHistory Y F → (∀ i, MemLp (Y i ^ 2) 2 μ) →
    (∀ i, μ[Y i | F i] =ᵐ[μ] fun _ ↦ 0) →
    ∀ v d : ℝ, 0 < v → 0 < d → d < 1 →
    (∀ i, ∀ᵐ w ∂μ, |Y i w| ≤ d * Real.sqrt v) →
    (∀ᵐ w ∂μ, predictableTotal μ Y F w ≤ v) →
    v - incrementVariance μ Y ≤ 8 * d ^ 3 * v →
    incrementFourth μ Y ≤ 16 * d ^ 5 * v ^ 2 →
    let Z := fun w ↦ (∑ i, Y i w) / Real.sqrt v
    let D := ⨆ x : ℝ, |cdf (μ.map Z) x - cdf (gaussianReal 0 1) x|
    D ^ 4 ≤ K * (D ^ 3 * d + d ^ 4)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Truncate at half the allowed jump size as on p. 280. Equation (2.4)
costs at most 5d at this scale. Absorb the remaining recursive error. -/
theorem haeusler_exact_of_blocks {K : ℝ} (hk : 0 ≤ K) (hb : HaeuslerBlocks Ω K) :
    HaeuslerExact Ω ((2*K + 7) ^ 5) := by
  intro μ hμ n hn X F hm h h4 hz v hv hq x
  let S := fun w ↦ (∑ i, X i w) / Real.sqrt v
  let e := |cdf (μ.map S) x - cdf (gaussianReal 0 1) x|
  let d := e / (2*K + 7)
  let B := incrementFourth μ X
  have hnB : 0 ≤ B := sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hc : 0 < 2*K + 7 := by positivity
  change e ^ 5 ≤ (2*K + 7) ^ 5 * B / v ^ 2
  by_contra! he
  have he0 : 0 < e := by
    have ep : 0 < e ^ 5 := lt_of_le_of_lt (by positivity) he
    exact (show Odd 5 by decide).pow_pos_iff.mp ep
  have hd : 0 < d := div_pos he0 hc
  have hd1 : d < 1 := (div_lt_one hc).mpr
    ((abs_cdf_sub_cdf_le_one _ _ _).trans_lt (by linarith))
  have hB : B ≤ d ^ 5 * v ^ 2 := by
    unfold d
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at he
    linarith only [he]
  let r := d * Real.sqrt v / 2
  have hr : 0 < r := by unfold r; positivity
  have hr2 : r ^ 2 = d ^ 2 * v / 4 := by
    unfold r
    rw [div_pow,mul_pow,Real.sq_sqrt hv.le]
    ring
  let Y := fun i ↦ recenteredCut μ (F i) r (X i)
  obtain ⟨ym,yh,yb,yz,yq,ye,yg⟩ := martingale_recenteredCut hr hm h h4 hz
  have y4 (i) : MemLp (Y i ^ 2) 2 μ :=
    (recenteredCut_fourth (r := r) (h.le i) (hm i) (h4 i)).1
  have cap (i) : ∀ᵐ w ∂μ, |Y i w| ≤ d * Real.sqrt v := by
    exact (yb i).mono fun w hw ↦ hw.trans_eq (show 2*r = _ by unfold r; ring)
  have tq : ∀ᵐ w ∂μ, predictableTotal μ Y F w ≤ v := yq.trans_eq hq
  have ev : incrementVariance μ X = v := by
    have hh := integral_congr_ae hq
    unfold predictableTotal at hh
    rw [integral_finsetSum _ (fun i _ ↦ integrable_condExp),integral_const,probReal_univ,
      one_smul] at hh
    refine Eq.trans (sum_congr rfl fun i _ ↦ ?_) hh
    exact (integral_condExp (h.le i)).symm
  have gap : v - incrementVariance μ Y ≤ 8 * d ^ 3 * v := by
    rw [ev] at yg
    refine yg.trans ?_
    rw [div_le_iff₀ (by positivity),hr2]
    change 2*B ≤ _
    linarith only [hB]
  have cost : incrementFourth μ Y ≤ 16 * d ^ 5 * v ^ 2 := by
    have hb' : incrementFourth μ Y ≤ 16 * B := by
      unfold B incrementFourth
      rw [mul_sum]
      exact sum_le_sum fun i _ ↦ (recenteredCut_fourth (r := r) (h.le i) (hm i) (h4 i)).2
    linarith only [hb',hB]
  let T := fun w ↦ (∑ i, Y i w) / Real.sqrt v
  have hu := haeusler_absorb hk hd (hb μ n hn Y F ym yh y4 yz v d hv hd hd1 cap tq gap cost)
  have hcdf (t : ℝ) : |cdf (μ.map T) t - cdf (gaussianReal 0 1) t| ≤ (2*K+1)*d := by
    let f := fun z ↦ |cdf (μ.map T) z - cdf (gaussianReal 0 1) z|
    have hu' : (⨆ z, f z) ≤ (2*K+1)*d := hu
    refine (le_ciSup (f := f) ?_ t).trans hu'
    exact ⟨1, by rintro _ ⟨z,rfl⟩; exact abs_cdf_sub_cdf_le_one _ _ _⟩
  have sm : Measurable S := (Finset.measurable_sum _ fun i _ ↦ hm i).div_const _
  have tm : Measurable T := (Finset.measurable_sum _ fun i _ ↦ ym i).div_const _
  have lp (A : Fin n → Ω → ℝ) (ma : ∀ i, Measurable (A i))
      (ha : ∀ i, MemLp (A i ^ 2) 2 μ) :
      MemLp (fun w ↦ (∑ i, A i w) / Real.sqrt v) 2 μ := by
    have hi : MemLp (fun w ↦ ∑ i, A i w) 2 μ := memLp_finsetSum univ fun i _ ↦
      (memLp_two_iff_integrable_sq (ma i).aestronglyMeasurable).mpr
        ((ha i).integrable one_le_two)
    simp only [div_eq_mul_inv]
    exact hi.mul_const _
  have err : (∫ w, (S w - T w) ^ 2 ∂μ) ≤ 4 * d ^ 3 := by
    simp only [S,T,← sub_div,div_pow,Real.sq_sqrt hv.le]
    rw [integral_div,div_le_iff₀ hv]
    refine ye.trans ?_
    rw [div_le_iff₀ (by positivity),hr2]
    change B ≤ _
    linarith only [hB]
  have H : e ≤ (2*K+1)*d + (4+1)*d :=
    gaussian_transfer_second sm tm ((lp X hm h4).sub (lp Y ym y4)).integrable_sq hd err hcdf x
  have eq : (2*K + 7)*d = e := mul_div_cancel₀ e hc.ne'
  linarith only [H,eq,hd]

/-- Return to the natural-history formulation used by downstream papers. -/
theorem haeusler_of_blocks {K : ℝ} (hk : 0 ≤ K) (hb : HaeuslerBlocks (Ω × Bool) K) :
    HaeuslerFourth Ω (3 ^ 5 * (2 * (3 ^ 5 * ((2*K + 7) ^ 5 + 1)) + 366)) :=
  haeusler_of_exact (by positivity) (haeusler_exact_of_blocks hk hb)

/-- Variance assigned to sign j. Each full step uses b, a final partial step
uses the remainder, and all subsequent steps vanish. -/
noncomputable def signVariance (b g : ℝ) (j : ℕ) :=
  max (g - j*b) 0 - max (g - (j+1 : ℕ)*b) 0

/-- Pathwise accounting for the sign extension in (2.5)–(2.7).
The sum of fourth moments is at most the variance cap times the gap. -/
theorem signVariance_bounds {b g : ℝ} (hb : 0 ≤ b) (hg : 0 ≤ g) {n : ℕ}
    (hn : g ≤ n * b) :
    (∀ j, 0 ≤ signVariance b g j ∧ signVariance b g j ≤ b) ∧
    (∑ j ∈ range n, signVariance b g j) = g ∧
    (∑ j ∈ range n, signVariance b g j ^ 2) ≤ b*g := by
  have h (j : ℕ) : 0 ≤ signVariance b g j ∧ signVariance b g j ≤ b := by
    unfold signVariance
    push_cast
    constructor
    · exact sub_nonneg.mpr (max_le_max (by linarith) le_rfl)
    · apply sub_le_iff_le_add.mpr
      apply max_le
      · linarith only [le_max_left (g - (j + 1 : ℝ)*b) 0]
      · exact add_nonneg hb (le_max_right _ _)
  have hs : (∑ j ∈ range n, signVariance b g j) = g := by
    unfold signVariance
    have e := sum_range_sub (fun j : ℕ ↦ max (g - j*b) 0) n
    rw [sum_sub_distrib] at e ⊢
    rw [max_eq_right (sub_nonpos.mpr hn)] at e
    simp only [Nat.cast_zero,zero_mul,sub_zero,max_eq_left hg] at e
    linarith only [e]
  refine ⟨h,hs,?_⟩
  calc
    _ ≤ ∑ j ∈ range n, b * signVariance b g j := by
      apply sum_le_sum
      intro j _
      rw [sq]
      exact mul_le_mul_of_nonneg_right (h j).2 (h j).1
    _ = _ := by rw [← mul_sum,hs]

end ELU
