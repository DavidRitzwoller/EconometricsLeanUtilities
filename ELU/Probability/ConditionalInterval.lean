/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.GaussianInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional interval comparison

The threshold is a measurable function of the conditioning information.
An exceptional event can depend on the statistic and on the threshold.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ProbabilityTheory Topology
namespace ELU

variable {Ω L : Type*} [MeasurableSpace Ω] [MeasurableSpace L]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ} {Z : Ω → L}

/-- Evaluate a conditional probability at an information-dependent threshold. -/
theorem conditional_abs_eq (hX : Measurable X) (hZ : Measurable Z)
    {T : L → ℝ} (hT : Measurable T) :
    ∀ᵐ w ∂μ, (μ⟦{v | |X v| ≤ T (Z v)} | MeasurableSpace.comap Z inferInstance⟧) w =
      (condDistrib X Z μ (Z w)).real {x | |x| ≤ T (Z w)} := by
  let B := {p : L × ℝ | |p.2| ≤ T p.1}
  have hm : MeasurableSet B :=
    measurableSet_le (continuous_abs.measurable.comp measurable_snd) (hT.comp measurable_fst)
  let f := B.indicator (fun _ ↦ (1 : ℝ))
  have hi : Integrable (fun w ↦ f (Z w,X w)) μ :=
    (integrable_const (1 : ℝ)).indicator (hm.preimage (hZ.prodMk hX))
  filter_upwards [condExp_prod_ae_eq_integral_condDistrib (μ := μ) (f := f) hZ
    hX.aemeasurable (stronglyMeasurable_const.indicator hm) hi] with w hw
  refine hw.trans ?_
  have hs : MeasurableSet {x : ℝ | |x| ≤ T (Z w)} :=
    measurableSet_le continuous_abs.measurable measurable_const
  exact integral_indicator_one hs

/-- Conditional union bound in a form suited to event inclusions. -/
theorem conditional_event_le_add {A B F : Set Ω} (ha : MeasurableSet A)
    (hb : MeasurableSet B) (hf : MeasurableSet F) (h : A ⊆ B ∪ F)
    (m : MeasurableSpace Ω) :
    ∀ᵐ w ∂μ, (μ⟦A | m⟧) w ≤ (μ⟦B | m⟧) w + (μ⟦F | m⟧) w := by
  have hi := integrable_const (μ := μ) (1 : ℝ)
  have he : μ⟦A | m⟧ ≤ᵐ[μ] μ[B.indicator (fun _ ↦ (1 : ℝ)) +
      F.indicator (fun _ ↦ (1 : ℝ)) | m] := by
    apply condExp_mono (hi.indicator ha) ((hi.indicator hb).add (hi.indicator hf))
    apply ae_of_all
    intro w
    have hw : w ∈ A → w ∈ B ∨ w ∈ F := fun ha' ↦ h ha'
    simp only [Pi.add_apply,indicator]
    split_ifs <;> norm_num
    grind
  filter_upwards [he,condExp_add (hi.indicator hb) (hi.indicator hf) m] with w hw heq
  exact hw.trans_eq heq

/-- A finite conditional coverage bound. The radius may be unbounded. -/
theorem conditional_interval_bound (hX : Measurable X) (hZ : Measurable Z)
    {T : L → ℝ} (hT : Measurable T) (ht : ∀ s, 0 ≤ T s)
    {A F : Set Ω} (ha : MeasurableSet A) (hf : MeasurableSet F)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1 / 2)
    (hl : {w | |X w| ≤ (1 - δ) * T (Z w)} ⊆ A ∪ F)
    (hu : A ⊆ {w | |X w| ≤ (1 + δ) * T (Z w)} ∪ F) :
    ∀ᵐ w ∂μ, |(μ⟦A | MeasurableSpace.comap Z inferInstance⟧) w -
      (2 * cdf (gaussianReal 0 1) (T (Z w)) - 1)| ≤
      2 * kernelCdfDistance (condDistrib X Z μ) (gaussianReal 0 1) (Z w) +
        (μ⟦F | MeasurableSpace.comap Z inferInstance⟧) w + 4 * δ := by
  have hm (a : ℝ) : MeasurableSet {w | |X w| ≤ a * T (Z w)} :=
    measurableSet_le (continuous_abs.measurable.comp hX) ((hT.comp hZ).const_mul a)
  filter_upwards [
    conditional_event_le_add μ (hm _) ha hf hl (MeasurableSpace.comap Z inferInstance),
    conditional_event_le_add μ ha (hm _) hf hu (MeasurableSpace.comap Z inferInstance),
    conditional_abs_eq μ hX hZ (hT.const_mul (1 - δ)),
    conditional_abs_eq μ hX hZ (hT.const_mul (1 + δ))] with w h₁ h₂ e₁ e₂
  rw [e₁] at h₁
  rw [e₂] at h₂
  have hp := mul_le_mul_of_nonneg_left gaussian_peak_le_one hd.le
  have hs (a : ℝ) (ha' : 1 / 2 ≤ a) (he : |a - 1| = δ) :
      |(condDistrib X Z μ (Z w)).real {x | |x| ≤ a * T (Z w)} -
        (2 * cdf (gaussianReal 0 1) (T (Z w)) - 1)| ≤
          2 * kernelCdfDistance (condDistrib X Z μ) (gaussianReal 0 1) (Z w) + 4 * δ := by
    have h := gaussian_scale_error ha' (T (Z w))
    rw [he] at h
    have hk := kernel_symmetric_error (condDistrib X Z μ) (Z w)
      (mul_nonneg (show 0 ≤ a by linarith) (ht (Z w)))
    rw [abs_le] at h hk ⊢
    constructor <;> linarith only [h.1,h.2,hk.1,hk.2,hp]
  have h₃ := (abs_le.mp (hs (1 - δ) (by linarith)
    (by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos hd]))).1
  have h₄ := (abs_le.mp (hs (1 + δ) (by linarith)
    (by rw [add_sub_cancel_left,abs_of_pos hd]))).2
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

end ELU
