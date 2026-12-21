/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module


public import ELU.Probability.Haeusler
public import ELU.Probability.GaussianScale
public import Mathlib.Probability.ConditionalExpectation
import Mathlib.Tactic.Linarith

/-!
# Conditional normal approximation by independent sections

Fix the information and integrate over an independent source of randomness.
The exceptional set for the conditional law is common to all rational thresholds.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace ELU

variable {Ω S B : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A finite row bound uniform in the threshold, on the original scale. -/
theorem haeusler_distance {n : ℕ} {X : Fin n → Ω → ℝ} {F : Fin n → MeasurableSpace Ω}
    {C δ : ℝ} (e : HaeuslerFourth Ω C) (hc : 0 ≤ C)
    (hn : 0 < n) (hm : ∀ i, Measurable (X i)) (h4 : ∀ i, MemLp (X i ^ 2) 2 μ)
    (hf : PriorHistory X F) (hz : ∀ i, μ[X i | F i] =ᵐ[μ] fun _ ↦ 0)
    (ha : 1 / 2 ≤ Real.sqrt (incrementVariance μ X)) (hd : 0 ≤ δ)
    (he : C * (7 * incrementFourth μ X + 3 * predictableEnergy μ X F) /
        incrementVariance μ X ^ 2 ≤ δ ^ 5) (x : ℝ) :
    |cdf (μ.map (fun w ↦ ∑ j, X j w)) x - cdf (gaussianReal 0 1) x| ≤
      δ + |Real.sqrt (incrementVariance μ X) - 1| * (2 * (Real.sqrt (2 * Real.pi))⁻¹) := by
  have hp : 0 < Real.sqrt (incrementVariance μ X) := by linarith
  have h := haeusler_at_scale e hc hn hm h4 hf hz (Real.sqrt_pos.mp hp) x
  have hg := gaussian_scale_error ha (x / Real.sqrt (incrementVariance μ X))
  rw [mul_div_cancel₀ _ hp.ne',abs_sub_comm] at hg
  exact (abs_sub_le _ _ _).trans (add_le_add
    (le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) hd (h.trans he)) hg)

/-- Conditional CDF errors are bounded by any uniform section bound,
simultaneously for every possible bound on a common full-measure set. -/
theorem conditional_distance_of_sections {Z : Ω → S} {U : Ω → B} {f : S × B → ℝ}
    (hZ : Measurable Z) (hU : Measurable U) (hi : IndepFun Z U μ) (hf : Measurable f) :
    ∀ᵐ w ∂μ, ∀ d : ℝ, (∀ x : ℝ,
      |cdf (μ.map (fun v ↦ f (Z w, U v))) x - cdf (gaussianReal 0 1) x| ≤ d) →
      kernelCdfDistance (condDistrib (fun v ↦ f (Z v, U v)) Z μ)
        (gaussianReal 0 1) (Z w) ≤ d := by
  have he : condDistrib U Z μ =ᵐ[μ.map Z] Kernel.const _ (μ.map U) := by
    apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hZ hU
    rw [Measure.compProd_const]
    exact hi.map_prod_eq_prod_map_map hZ.aemeasurable hU.aemeasurable
  have hr (q : ℚ) : ∀ᵐ w ∂μ,
      cdf (condDistrib (fun v ↦ f (Z v, U v)) Z μ (Z w)) q =
      cdf (μ.map (fun v ↦ f (Z w, U v))) q := by
    let A := f ⁻¹' Iic (q : ℝ)
    let g := A.indicator (fun _ ↦ (1 : ℝ))
    have hg : Measurable g := measurable_const.indicator (hf measurableSet_Iic)
    have hm := hf.comp (hZ.prodMk hU)
    have ht : Integrable (fun v ↦ g (Z v, U v)) μ :=
      (integrable_const _).indicator (hm measurableSet_Iic)
    filter_upwards [condDistrib_ae_eq_condExp (μ := μ) hZ hm measurableSet_Iic
      (s := Iic (q : ℝ)), condExp_prod_ae_eq_integral_condDistrib hZ hU.aemeasurable
        hg.stronglyMeasurable ht, ae_of_ae_map hZ.aemeasurable he] with w h1 h2 h3
    rw [cdf_eq_real,cdf_eq_real]
    refine h1.trans (h2.trans ?_)
    rw [h3, Kernel.const_apply,integral_map (f := fun y ↦ g (Z w,y)) hU.aemeasurable
      (hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable]
    let T := fun v ↦ f (Z w, U v)
    have hT : Measurable T := hf.comp (measurable_const.prodMk hU)
    change (∫ v, (T ⁻¹' Iic (q : ℝ)).indicator (fun _ ↦ (1 : ℝ)) v ∂μ) =
      (μ.map T).real (Iic (q : ℝ))
    rw [integral_indicator (hT measurableSet_Iic),setIntegral_const,smul_eq_mul,
      mul_one,measureReal_def,measureReal_def,Measure.map_apply hT measurableSet_Iic]
  filter_upwards [ae_all_iff.mpr hr] with w hw
  intro d h
  rw [kernelCdfDistance_eq_rational]
  apply ciSup_le
  intro q
  rw [hw q]
  exact h _


/-- Uniform approximation on events whose complements have vanishing probability
suffices. The bound may fail for any finite initial segment of rows. -/
theorem array_gaussian_of_sections
    {A L D : ℕ → Type*} [∀ n, MeasurableSpace (A n)] [∀ n, MeasurableSpace (L n)]
    [∀ n, MeasurableSpace (D n)] [∀ n, StandardBorelSpace (D n)] [∀ n, Nonempty (D n)]
    (ν : (n : ℕ) → Measure (A n)) [∀ n, IsProbabilityMeasure (ν n)]
    {Z : (n : ℕ) → A n → L n} {U : (n : ℕ) → A n → D n}
    {f : (n : ℕ) → L n × D n → ℝ}
    (hZ : ∀ n, Measurable (Z n)) (hU : ∀ n, Measurable (U n))
    (hi : ∀ n, IndepFun (Z n) (U n) (ν n)) (hf : ∀ n, Measurable (f n))
    (good : ℝ → (n : ℕ) → Set (A n))
    (ht : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ ν n (good ε n)ᶜ) atTop (𝓝 0))
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ w ∈ good ε n, ∀ x : ℝ,
      |cdf ((ν n).map (fun v ↦ f n (Z n w, U n v))) x - cdf (gaussianReal 0 1) x| ≤ ε) :
    ArrayConditionalGaussianApproximation ν (fun n w ↦ f n (Z n w, U n w)) Z := by
  apply (array_conditional_gaussian_iff_tails ν _ Z
    (fun n ↦ (hf n).comp ((hZ n).prodMk (hU n))) hZ).mpr
  intro ε hε
  have hp := half_pos hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ht _ hp)
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hb _ hp] with n hn
  apply measure_mono_ae
  filter_upwards [conditional_distance_of_sections (hZ n) (hU n) (hi n) (hf n)] with w hw
  intro hle hw'
  exact (half_lt_self hε).not_ge (hle.trans (hw _ (hn w hw')))

end ELU
