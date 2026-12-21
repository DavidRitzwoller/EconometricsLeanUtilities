/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Literature.Haeusler.Completion
public import ELU.Probability.VarianceBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reduction to deterministic inequalities for two real variables -/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
namespace ELU

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Balance the smoothing width against fourth-order errors, allowing zero error. -/
theorem fifth_power_balance {e K r : ℝ} (hk : 0 < K) (hr : 0 ≤ r)
    (h : ∀ d : ℝ, 0 < d → e ≤ K*d + 2*K*r / d^4) :
    e^5 ≤ 4*K*(2*K)^4 * r := by
  by_cases he : 0 < e
  · let d := e / (2*K)
    have hd : 0 < d := by unfold d; positivity
    have eq : e = 2*K*d := (mul_div_cancel₀ e (by positivity : 2*K ≠ 0)).symm
    have hl : e/2 ≤ 2*K*r / d^4 := by linarith only [h d hd,eq]
    have hmul := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp hl)
      (show 0 ≤ (2*K)^4 by positivity)
    rw [mul_assoc (e/2),← mul_pow,mul_comm d,← eq] at hmul
    linarith only [hmul]
  · exact ((show Odd 5 by decide).pow_nonpos (le_of_not_gt he)).trans (by positivity)

/-- Deterministic analytic input for the two signs of the CDF error.
The smoothing width d is measured in standard deviations. -/
def HaeuslerBarriers (K : ℝ) : Prop :=
  ∀ v : ℝ, 0 < v → ∀ d : ℝ, 0 < d → K*d < 1 → ∀ x σ : ℝ, (σ = 1 ∨ σ = -1) →
    ∃ U L M : ℝ × ℝ → ℝ, VarianceBarrier U L M (K / (d^4 * v^2)) ∧
      U (0,v) ≤ σ * cdf (gaussianReal 0 1) x + K*d ∧
      ∀ s, σ * (if s / Real.sqrt v ≤ x then 1 else 0) ≤ U (s,0)

/-- The deterministic comparison criterion implies the exact-variance bound
uniformly over laws, filtrations and row lengths. -/
theorem haeusler_exact_of_barriers {K : ℝ} (hk : 0 < K) (hb : HaeuslerBarriers K) :
    HaeuslerExact Ω (4*K*(2*K)^4) := by
  intro μ hμ n _ X F hm h h4 hz v hv hq x
  let S := fun w ↦ ∑ i, X i w
  let Z := fun w ↦ S w / Real.sqrt v
  have hs : Measurable S := Finset.measurable_sum _ fun i _ ↦ hm i
  have hz' : Measurable Z := hs.div_const _
  have hn : 0 ≤ incrementFourth μ X := sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  rw [mul_div_assoc]
  apply fifth_power_balance hk (div_nonneg hn (sq_nonneg _))
  intro d hd
  by_cases hd' : K*d < 1
  swap
  · exact (abs_cdf_sub_cdf_le_one _ _ _).trans
      ((le_of_not_gt hd').trans (le_add_of_nonneg_right (by positivity)))
  have aux (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
      σ * (cdf (μ.map Z) x - cdf (gaussianReal 0 1) x) ≤
        K*d + 2*K*(incrementFourth μ X / v^2) / d^4 := by
    obtain ⟨U,L,M,b,h0,ht⟩ := hb v hv d hd hd' x σ hσ
    have he := varianceBarrier_expectation (by positivity) b hm h h4 hz hq
    let A := Z ⁻¹' Set.Iic x
    have ha : MeasurableSet A := hz' measurableSet_Iic
    have hu : Integrable (fun w ↦ U (S w,0)) μ := by
      obtain ⟨hm',c,hc⟩ := b.regular U (by simp)
      exact (MemLp.of_bound (p := 1) (hm'.comp (hs.prodMk measurable_const)).aestronglyMeasurable
        c (Eventually.of_forall fun _ ↦ hc _)).integrable le_rfl
    have hi := integral_mono (((integrable_const (1 : ℝ)).indicator ha).const_mul σ) hu (by
      intro w
      simpa only [Set.indicator,A,Set.mem_preimage,Set.mem_Iic,Z] using ht (S w))
    rw [integral_const_mul,show (∫ w, A.indicator (fun _ ↦ (1 : ℝ)) w ∂μ) = μ.real A from
      integral_indicator_one ha] at hi
    have e : cdf (μ.map Z) x = μ.real A := by
      rw [cdf_eq_real,measureReal_def,Measure.map_apply hz' measurableSet_Iic]
      rfl
    rw [e]
    have ea : 2 * (K / (d^4 * v^2)) * incrementFourth μ X =
        2*K*(incrementFourth μ X / v^2) / d^4 := by ring
    rw [ea] at he
    linarith only [hi.trans he,h0]
  have hu := aux 1 (Or.inl rfl)
  have hl := aux (-1) (Or.inr rfl)
  rw [one_mul] at hu
  rw [neg_one_mul] at hl
  exact abs_le.mpr ⟨neg_le.mp hl,hu⟩

/-- The original target follows from a single deterministic family. -/
theorem haeusler_of_barriers {K : ℝ} (hk : 0 < K) (hb : HaeuslerBarriers K) :
    HaeuslerFourth Ω (3 ^ 5 * (2 * (3 ^ 5 * (4*K*(2*K)^4 + 1)) + 366)) :=
  haeusler_of_exact (by positivity) (haeusler_exact_of_barriers hk hb)

end ELU
