/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.ConditionalRareEvents
public import ELU.Probability.GaussianSmoothing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Transfer conditional Gaussian approximation under ordinary convergence in probability. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ProbabilityTheory Topology

namespace ELU

variable {Ω L : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (L n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X Y : (n : ℕ) → Ω n → ℝ} {Z : (n : ℕ) → Ω n → L n}

/-- An ordinary negligible perturbation preserves conditional Gaussian approximation. -/
theorem array_conditional_gaussian_transfer
    (hY : ArrayConditionalGaussianApproximation μ Y Z)
    (hX : ∀ n, Measurable (X n))
    (hsmall : ArrayTendstoInProbabilityZero μ (fun n ω ↦ X n ω - Y n ω)) :
    ArrayConditionalGaussianApproximation μ X Z := by
  have hZ := hY.measurable_information
  have hy := hY.measurable_statistic
  apply (array_conditional_gaussian_iff_tails μ X Z hX hZ).mpr
  intro ε hε
  let δ := ε / 3 * Real.sqrt (2 * Real.pi)
  have hd : 0 < δ := by unfold δ; positivity
  have he : δ / Real.sqrt (2 * Real.pi) = ε / 3 := mul_div_cancel_right₀ _ (by positivity)
  let A := fun n ↦ {ω | δ < |X n ω - Y n ω|}
  have hm (n) : MeasurableSet (A n) := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((hX n).sub (hy n)))
  have hr : Tendsto (fun n ↦ μ n (A n)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hsmall.tails δ hd)
    · exact fun _ ↦ zero_le
    · exact fun n ↦ measure_mono fun ω h ↦
        (show δ ≤ |X n ω - Y n ω| from le_of_lt h)
  have ht := (array_conditional_rare_events μ Z hZ A hm hr).tails (ε / 3) (by positivity)
  have hg := (array_conditional_gaussian_iff_tails μ Y Z hy hZ).mp hY (ε / 3) (by positivity)
  have hb := hg.add ht
  rw [zero_add] at hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
  · exact fun _ ↦ zero_le
  intro n
  refine le_trans (measure_mono_ae ?_) (measure_union_le _ _)
  filter_upwards [conditional_gaussian_smoothing (μ n) (hX n) (hy n) (hZ n) hd] with ω h
  intro hx
  simp only [mem_union, mem_ofPred] at hx ⊢
  rw [he] at h
  apply or_iff_not_imp_left.mpr
  intro hlt
  apply le_trans _ (le_abs_self _)
  unfold A
  linarith only [hx, h, not_le.mp hlt]

/-- On the positive-scale event X and Y differ by R / s. Both statistics may
use arbitrary measurable fallbacks elsewhere. No deterministic lower bound is needed. -/
theorem array_conditional_gaussian_transfer_scaled
    (hY : ArrayConditionalGaussianApproximation μ Y Z)
    (hX : ∀ n, Measurable (X n))
    (R s : (n : ℕ) → Ω n → ℝ)
    (hpos : Tendsto (fun n ↦ μ n {ω | s n ω ≤ 0}) atTop (𝓝 0))
    (heq : ∀ n, ∀ᵐ ω ∂μ n, 0 < s n ω → X n ω - Y n ω = R n ω / s n ω)
    (hR : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun n ↦ μ n {ω | δ * s n ω < |R n ω|}) atTop (𝓝 0)) :
    ArrayConditionalGaussianApproximation μ X Z := by
  apply array_conditional_gaussian_transfer hY hX
  refine ⟨fun n ↦ ((hX n).sub (hY.measurable_statistic n)).aemeasurable, ?_⟩
  intro ε hε
  have hb := hpos.add (hR (ε / 2) (by positivity))
  rw [zero_add] at hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
  · exact fun _ ↦ zero_le
  intro n
  refine le_trans (measure_mono_ae ?_) (measure_union_le _ _)
  filter_upwards [heq n] with ω h
  intro hx
  by_cases hs : 0 < s n ω
  · right
    change ε ≤ |X n ω - Y n ω| at hx
    rw [h hs, abs_div, abs_of_pos hs, le_div_iff₀ hs] at hx
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (half_lt_self hε) hs) hx
  · exact Or.inl (le_of_not_gt hs)

end ELU
