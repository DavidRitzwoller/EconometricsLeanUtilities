/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.FourthMomentTransfer
public import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Removing independent smoothing noise at the standard deviation scale -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
namespace ELU

/-- Conditioning the sum on its first summand gives the CDF of the convolution.
Closed half-lines retain any atoms at the threshold. -/
theorem convolution_cdf (ν μ : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (x : ℝ) : cdf (ν ∗ μ) x = ∫ y, cdf μ (x-y) ∂ν := by
  let A := {z : ℝ × ℝ | z.1 + z.2 ≤ x}
  have ha : MeasurableSet A :=
    measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  rw [cdf_eq_real,Measure.conv,measureReal_def,Measure.map_apply measurable_add measurableSet_Iic]
  change (ν.prod μ).real A = _
  rw [← integral_indicator_one ha]
  change (∫ z, A.indicator (fun _ ↦ (1 : ℝ)) z ∂ν.prod μ) = _
  rw [integral_prod _
    ((integrable_const (1 : ℝ)).indicator ha)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  dsimp only
  rw [cdf_eq_real,← integral_indicator_one measurableSet_Iic]
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦ by
    simp [A,Set.indicator,le_sub_iff_add_le']

/-- Remove noise using an integrable nonnegative penalty with mean
at most one half and value at least two outside the central interval.
The noise need not have a finite moment. -/
theorem gaussian_remove_noise_of_penalty (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {d R : ℝ} (hd : 0 < d)
    {p : ℝ → ℝ} (hi : Integrable p ν) (hp : ∀ y, 0 ≤ p y)
    (hlarge : ∀ y, ¬ |y| ≤ 4 * d → 2 ≤ p y) (hm : (∫ y, p y ∂ν) ≤ 1 / 2)
    (hs : ∀ t, |cdf (ν ∗ μ) t - cdf (ν ∗ gaussianReal 0 1) t| ≤ R) (x : ℝ) :
    |cdf μ x - cdf (gaussianReal 0 1) x| ≤ 2 * R + 16 * d := by
  let γ := gaussianReal 0 1
  let E := fun t ↦ cdf μ t - cdf γ t
  let D := ⨆ t, |E t|
  have hD (t) : |E t| ≤ D :=
    le_ciSup (f := fun s ↦ |E s|) ⟨1,by rintro _ ⟨z,rfl⟩; exact abs_cdf_sub_cdf_le_one _ _ _⟩ t
  have hn : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have ht (y : ℝ) (hy : ¬ |y| ≤ 4 * d) : 2 * D ≤ D * p y := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hlarge y hy) hn
  have ha (a b : ℝ) (hab : a ≤ b) (hba : b-a ≤ 8*d) : E a ≤ E b + 8*d := by
    have hg : (b-a) / Real.sqrt (2 * Real.pi) ≤ 8*d :=
      (div_le_self (sub_nonneg.mpr hab)
        (Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three]))).trans hba
    unfold E γ
    linarith only [hg,stdGaussian_cdf_increment hab,monotone_cdf μ hab]
  have ic (P : Measure ℝ) (t : ℝ) : Integrable (fun y ↦ cdf P (t-y)) ν := by
    apply (integrable_const (1 : ℝ)).mono'
      (((monotone_cdf P).measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
    exact Eventually.of_forall fun y ↦ by
      change ‖cdf P (t-y)‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg (cdf_nonneg _ _)]
      exact cdf_le_one _ _
  have ie (t) : Integrable (fun y ↦ E (t-y)) ν := (ic μ t).sub (ic γ t)
  have se (t) : |∫ y, E (t-y) ∂ν| ≤ R := by
    unfold E
    rw [integral_sub (ic μ t) (ic γ t),← convolution_cdf,← convolution_cdf]
    exact hs t
  have penalty : D * (∫ y, p y ∂ν) ≤ D / 2 :=
    (mul_le_mul_of_nonneg_left hm hn).trans_eq (by ring)
  have bound : D ≤ R + 8*d + D/2 := by
    apply ciSup_le
    intro t
    have aux (s σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
        (hp : ∀ y, σ * E t ≤ σ * E (s-y) + 8*d + D * p y) :
        σ * E t ≤ R + 8*d + D/2 := by
      have H := integral_mono (integrable_const (μ := ν) (σ * E t))
        ((((ie s).const_mul σ).add (integrable_const (8*d))).add (hi.const_mul D)) hp
      rw [integral_add' (((ie s).const_mul σ).add (integrable_const (8*d))) (hi.const_mul D),
        integral_add' ((ie s).const_mul σ) (integrable_const (8*d)),
        integral_const,integral_const_mul,integral_const_mul,integral_const,
        probReal_univ,one_smul,one_smul] at H
      rw [integral_const_mul D p] at H
      rcases hσ with rfl | rfl <;> linarith only [H,penalty,abs_le.mp (se s)]
    have hu := aux (t+4*d) 1 (Or.inl rfl) (by
      intro y
      by_cases hy : |y| ≤ 4*d
      · have he := ha t (t+4*d-y) (by linarith [abs_le.mp hy]) (by linarith [abs_le.mp hy])
        linarith only [he,mul_nonneg hn (hp y)]
      · linarith only [hd,ht y hy,abs_le.mp (hD t),abs_le.mp (hD (t+4*d-y))])
    have hl := aux (t-4*d) (-1) (Or.inr rfl) (by
      intro y
      by_cases hy : |y| ≤ 4*d
      · have he := ha (t-4*d-y) t (by linarith [abs_le.mp hy]) (by linarith [abs_le.mp hy])
        linarith only [he,mul_nonneg hn (hp y)]
      · linarith only [hd,ht y hy,abs_le.mp (hD t),abs_le.mp (hD (t-4*d-y))])
    exact abs_le.mpr ⟨by linarith only [hl],by linarith only [hu]⟩
  exact (hD x).trans (by linarith only [bound])


/-- If an independent perturbation has second moment at most 4d², a uniform
error R for the smoothed distributions implies error at most 2R + 16d
before smoothing. The comparison uses no density assumption on μ or ν. -/
theorem gaussian_remove_noise (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {d R : ℝ} (hd : 0 < d)
    (hi : Integrable (fun y ↦ y ^ 2) ν) (hm : (∫ y, y ^ 2 ∂ν) ≤ 4 * d ^ 2)
    (hs : ∀ t, |cdf (ν ∗ μ) t - cdf (ν ∗ gaussianReal 0 1) t| ≤ R) (x : ℝ) :
    |cdf μ x - cdf (gaussianReal 0 1) x| ≤ 2*R + 16*d := by
  let c := 1 / (8 * d ^ 2)
  have hc : 0 ≤ c := by unfold c; positivity
  refine gaussian_remove_noise_of_penalty μ ν hd (hi.const_mul c)
    (fun y ↦ mul_nonneg hc (sq_nonneg y)) ?_ ?_ hs x
  · intro y hy
    have hy' := pow_le_pow_left₀ (by positivity : 0 ≤ 4 * d) (le_of_not_ge hy) 2
    rw [sq_abs] at hy'
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hy' hc)
    unfold c
    exact le_of_eq (by field_simp; ring)
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hm hc).trans_eq ?_
    unfold c
    field_simp; ring

/-- CDF of a centered Gaussian at positive variance, in standard units. -/
theorem centeredGaussian_cdf {w : ℝ≥0} (hw : 0 < (w : ℝ)) (x : ℝ) :
    cdf (gaussianReal 0 w) x = cdf (gaussianReal 0 1) (x / Real.sqrt w) := by
  have e : (gaussianReal 0 1).map (Real.sqrt w * ·) = gaussianReal 0 w := by
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    exact NNReal.eq (Real.sq_sqrt hw.le)
  rw [← e,cdf_eq_real,cdf_eq_real,measureReal_def,measureReal_def,
    Measure.map_apply (show Measurable (Real.sqrt w * ·) from
      measurable_const.mul measurable_id') measurableSet_Iic]
  congr 2
  ext z
  change Real.sqrt w * z ≤ x ↔ z ≤ x / Real.sqrt w
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hw),mul_comm]

/-- Gaussian smoothing with noise variance 3d², as in Haeusler (2.9).
It suffices to compare two smooth functions at each threshold. -/
theorem gaussian_remove_smoothing {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Ω → ℝ} (hm : Measurable S)
    {d R : ℝ} (hd : 0 < d)
    (h : ∀ t, |(∫ w, cdf (gaussianReal 0 1) ((t - S w) / Real.sqrt (3 * d ^ 2)) ∂μ) -
        cdf (gaussianReal 0 1) (t / Real.sqrt (1 + 3 * d ^ 2))| ≤ R) (x : ℝ) :
    |cdf (μ.map S) x - cdf (gaussianReal 0 1) x| ≤ 2*R + 16*d := by
  let b : ℝ≥0 := ⟨3 * d ^ 2,by positivity⟩
  have hb : 0 < (b : ℝ) := by change 0 < 3 * d ^ 2; positivity
  let ν := gaussianReal 0 b
  have hi : Integrable (fun y ↦ y ^ 2) ν :=
    (memLp_id_gaussianReal' 2 (by simp)).integrable_sq
  have he : (∫ y, y ^ 2 ∂ν) = (b : ℝ) := by
    have H := variance_fun_id_gaussianReal (μ := 0) (v := b)
    rw [variance_eq_integral measurable_id'.aemeasurable] at H
    simpa [ν,integral_id_gaussianReal] using H
  refine gaussian_remove_noise (μ.map S) ν hd hi (he.trans_le ?_) ?_ x
  · change 3 * d ^ 2 ≤ 4*d^2
    nlinarith [sq_nonneg d]
  intro t
  have hj : Measurable (fun y ↦ cdf ν (t-y)) :=
    (monotone_cdf ν).measurable.comp (measurable_const.sub measurable_id')
  rw [Measure.conv_comm ν (μ.map S),convolution_cdf,integral_map hm.aemeasurable
    hj.aestronglyMeasurable]
  unfold ν
  rw [gaussianReal_conv_gaussianReal,zero_add,add_comm b,
    centeredGaussian_cdf (w := 1 + b) (by positivity)]
  simp only [centeredGaussian_cdf hb,
    NNReal.coe_add,NNReal.coe_one]
  exact h t


/-- Centered Gaussian CDF as a function of distance and remaining variance. -/
noncomputable def gaussianHeat (s t : ℝ) := cdf (gaussianReal 0 1) (s / Real.sqrt t)

/-- Residual after removing the constant, linear and quadratic terms in
the increment. The comparison identity holds for any two coefficients. -/
noncomputable def gaussianResidual (s t l q y : ℝ) :=
  gaussianHeat (s-y) t - gaussianHeat s t - l*y - q*y^2

/-- Average a residual under a centered Gaussian of variance a. This also
covers the point mass at zero, which occurs at zero conditional variance. -/
theorem integral_gaussianResidual (s t l q a : ℝ) (ht : 0 < t) (ha : 0 ≤ a) :
    (∫ y, gaussianResidual s t l q y ∂gaussianReal 0 a.toNNReal) =
      gaussianHeat s (t+a) - gaussianHeat s t - q*a := by
  let ν := gaussianReal 0 a.toNNReal
  let τ : ℝ≥0 := ⟨t,ht.le⟩
  have he : (∫ y, gaussianHeat (s-y) t ∂ν) = gaussianHeat s (t+a) := by
    have e (z : ℝ) : gaussianHeat z t = cdf (gaussianReal 0 τ) z :=
      (centeredGaussian_cdf (w := τ) ht z).symm
    simp_rw [e]
    rw [← convolution_cdf]
    unfold ν
    rw [gaussianReal_conv_gaussianReal,zero_add,
      centeredGaussian_cdf (w := a.toNNReal + τ) (by
        rw [NNReal.coe_add,Real.coe_toNNReal _ ha]; change 0 < a + t; positivity),
      NNReal.coe_add,Real.coe_toNNReal _ ha,add_comm a]
    rfl
  have hi : Integrable (fun y ↦ gaussianHeat (s-y) t) ν := by
    have hm : Measurable (fun y ↦ gaussianHeat (s-y) t) :=
      (monotone_cdf _).measurable.comp ((measurable_const.sub measurable_id').div_const _)
    apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    exact Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ gaussianHeat _ _ from cdf_nonneg _ _)]
      exact cdf_le_one _ _
  have h1 : Integrable (fun y ↦ y) ν := (memLp_id_gaussianReal' 2 (by simp)).integrable one_le_two
  have h2 : Integrable (fun y ↦ y ^ 2) ν := (memLp_id_gaussianReal' 2 (by simp)).integrable_sq
  have e1 : (∫ y, y ∂ν) = 0 := integral_id_gaussianReal
  have e2 : (∫ y, y ^ 2 ∂ν) = a := by
    have H := variance_fun_id_gaussianReal (μ := 0) (v := a.toNNReal)
    rw [variance_eq_integral measurable_id'.aemeasurable] at H
    simpa [ν,integral_id_gaussianReal,Real.coe_toNNReal _ ha] using H
  have h0 := integrable_const (μ := ν) (gaussianHeat s t)
  change (∫ y, gaussianHeat (s-y) t - gaussianHeat s t - l*y - q*y^2 ∂ν) = _
  have i1 : Integrable (fun y ↦ gaussianHeat (s-y) t - gaussianHeat s t) ν := hi.sub h0
  have i2 : Integrable (fun y ↦ gaussianHeat (s-y) t - gaussianHeat s t - l*y) ν :=
    i1.sub (h1.const_mul l)
  rw [integral_sub i2 (h2.const_mul q),
    integral_sub i1 (h1.const_mul l),integral_sub hi h0,he,integral_const,
    probReal_univ,one_smul,integral_const_mul,integral_const_mul,e1,e2,mul_zero,sub_zero]

end ELU
