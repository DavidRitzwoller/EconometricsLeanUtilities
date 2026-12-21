/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Literature.Haeusler.Clock
public import ELU.Probability.MartingaleIsometry
public import ELU.Probability.GaussianConcentration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Expected localization on the exact predictable clock

The multiplier on each tail is measurable before its first increment.
Only the potential that telescopes uses the terminal sum.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
namespace ELU

universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {X : Fin n → Ω → ℝ} {F : Fin n → MeasurableSpace Ω} {v d : ℝ}

/-- The inverse remaining variance times a weight at the terminal sum.
The potential is evaluated after the increments indexed by u. -/
noncomputable def clockPotential (μ : Measure Ω) (X : Fin n → Ω → ℝ)
    (F : Fin n → MeasurableSpace Ω) (v d x : ℝ) (u : Finset (Fin n)) (w : Ω) :=
  1 / (((v - ∑ j ∈ u, μ[X j ^ 2 | F j] w) / v + 3*d^2) *
    (d^2 + (x - (∑ j, X j w) / Real.sqrt v)^2))

/-- A single deterministic bound works for every segment, including empty
segments and zero jumps. -/
theorem clockPotential_integrable (hv : 0 < v) (hd : 0 < d)
    (row : BoundedDifferences μ X F (d * Real.sqrt v))
    (hq : ∀ᵐ w ∂μ, predictableTotal μ X F w = v) (x : ℝ) (u : Finset (Fin n)) :
    Integrable (clockPotential μ X F v d x u) μ := by
  have ha (i) : Measurable (μ[X i ^ 2 | F i]) :=
    stronglyMeasurable_condExp.measurable.mono (row.history.le i) le_rfl
  have hm : Measurable (clockPotential μ X F v d x u) := by
    unfold clockPotential
    have hx := row.measurable
    fun_prop
  have hn (i) : ∀ᵐ w ∂μ, 0 ≤ μ[X i ^ 2 | F i] w :=
    condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
  apply (integrable_const (1 / (d^2 * d^2))).mono' hm.aestronglyMeasurable
  filter_upwards [hq,ae_all_iff.mpr hn] with w hw hp
  have he : (∑ j ∈ u, μ[X j ^ 2 | F j] w) ≤ v :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ ↦ hp j)).trans_eq hw
  have ht : d^2 ≤ (v - ∑ j ∈ u, μ[X j ^ 2 | F j] w) / v + 3*d^2 := by
    linarith only [div_nonneg (sub_nonneg.mpr he) hv.le,sq_nonneg d]
  have ht' := (sq_pos_of_pos hd).trans_le ht
  rw [Real.norm_eq_abs, clockPotential, abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (mul_le_mul ht (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg d) ht'.le)

/-- One jump of the weighted comparison, integrated over the row. -/
theorem clock_expected_step (hv : 0 < v) (hd : 0 < d)
    (row : BoundedDifferences μ X F (d * Real.sqrt v))
    (hq : ∀ᵐ w ∂μ, predictableTotal μ X F w = v) (x c : ℝ) (i : Fin n) :
    let P := clockPotential μ X F v d x
    c * (∫ w, localizedThird (replacementState μ X F v d x i w) (X i w / Real.sqrt v) ∂μ) ≤
      c^2 / v^2 * (∫ w, (X i w ^ 2)^2 ∂μ) +
      5184 * ((∫ w, P (Iic i) w ∂μ) - ∫ w, P (Iio i) w ∂μ) := by
  intro P
  let a := fun j ↦ μ[X j ^ 2 | F j]
  let z := replacementState μ X F v d x i
  let G := fun w ↦ clockWeight (z w).1 (z w).2
  let H := fun w ↦ G w * (a i w / v / (2*(z w).2))
  have ha (j) : Measurable[F j] (a j) := stronglyMeasurable_condExp.measurable
  have hw : Measurable[F i] z := by
    refine Measurable.prodMk (measurable_const.sub
      ((Finset.measurable_sum _ fun j hj ↦ row.history.observed j i (mem_Iio.mp hj)).div_const _))
      (((measurable_const.sub (Finset.measurable_sum _ fun j hj ↦
        (ha j).mono (row.history.mono (mem_Iic.mp hj)) le_rfl)).div_const _).add measurable_const)
  have gm : Measurable[F i] G := by unfold G clockWeight; fun_prop
  have hm : Measurable[F i] H := by
    exact gm.mul (((ha i).div_const _).div (measurable_const.mul hw.snd))
  have hn : ∀ᵐ w ∂μ, 0 ≤ a i w := condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hu : ∀ᵐ w ∂μ, a i w ≤ d^2*v := by
    have h := condExp_mono (m := F i) ((row.fourth i).integrable one_le_two)
      (integrable_const (d^2*v)) (by
        filter_upwards [row.bound i] with w hw'
        have e := pow_le_pow_left₀ (abs_nonneg _) hw' 2
        rw [sq_abs,mul_pow,Real.sq_sqrt hv.le] at e
        exact e)
    rw [condExp_const (row.history.le i)] at h
    exact h
  have hs : ∀ᵐ w ∂μ, d^2 ≤ (z w).2 ∧ 0 ≤ a i w ∧ a i w / v ≤ (z w).2 := by
    filter_upwards [replacement_scale hv row hq x,hn,hu] with w h hn' hu'
    have ht : d^2 ≤ (z w).2 :=
      (show d^2 ≤ 3*d^2 by linarith [sq_nonneg d]).trans (h i).1
    exact ⟨ht,hn',((div_le_iff₀ hv).mpr hu').trans ht⟩
  let b := 1 / (d^2 * (d^2)^2)
  have hb : ∀ᵐ w ∂μ, ‖G w‖ ≤ b ∧ ‖H w‖ ≤ b := by
    filter_upwards [hs] with w h
    have ht := (sq_pos_of_pos hd).trans_le h.1
    have hp : 0 ≤ G w := by unfold G clockWeight; positivity
    have he : G w ≤ b := div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul h.1 (pow_le_pow_left₀ (sq_nonneg _)
        (h.1.trans (le_add_of_nonneg_right (sq_nonneg _))) 2) (by positivity) ht.le)
    have hq' := div_nonneg h.2.1 hv.le
    rw [Real.norm_eq_abs, abs_of_nonneg hp, Real.norm_eq_abs]
    refine ⟨he,?_⟩
    unfold H
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right hp ((div_le_one (by positivity)).mpr
      (by linarith [h.2.2]))).trans he
  have hi (j) : MemLp (X j) 2 μ :=
    (memLp_two_iff_integrable_sq (row.measurable j).aestronglyMeasurable).mpr
      ((row.fourth j).integrable one_le_two)
  have hG := martingale_weighted_innovation row.history hi row.centered {i}
    (gm.mono (row.history.le i) le_rfl) (by
      intro j hj
      rwa [mem_singleton.mp hj]) (hb.mono fun _ h ↦ h.1)
  simp only [sum_singleton] at hG
  have hH := martingale_weighted_innovation row.history hi row.centered (Ici i)
    (hm.mono (row.history.le i) le_rfl)
    (fun j hj ↦ hm.mono (row.history.mono (mem_Ici.mp hj)) le_rfl) (hb.mono fun _ h ↦ h.2)
  let U := fun w ↦ G w * (X i w ^ 2 - a i w)
  let V := fun w ↦ H w * ((∑ j ∈ Ici i, X j w)^2 - ∑ j ∈ Ici i, a j w)
  have iz : Integrable (fun w ↦ U w + V w) μ := hG.1.add hH.1
  have ez : (∫ w, U w + V w ∂μ) = 0 := by
    rw [integral_add (show Integrable U μ from hG.1) (show Integrable V μ from hH.1)]
    exact (congrArg₂ (· + ·) hG.2 hH.2).trans (add_zero _)
  have ip := clockPotential_integrable hv hd row hq x
  have il := localizedThird_integrable hv hd row hq x i
  have iy : Integrable (fun w ↦ (X i w ^ 2)^2) μ := (row.fourth i).integrable_sq
  have e0 : c^2/v^2 * (∫ w, (X i w ^ 2)^2 ∂μ) =
      c^2/v^2 * (∫ w, (X i w ^ 2)^2 ∂μ) + 144/v * (∫ w, U w + V w ∂μ) := by rw [ez]; ring
  have ij : Integrable (fun w ↦ c^2/v^2 * (X i w ^ 2)^2 + 144/v * (U w + V w)) μ :=
    (iy.const_mul _).add (iz.const_mul _)
  have ik : Integrable (fun w ↦ 5184 * (P (Iic i) w - P (Iio i) w)) μ :=
    ((ip _).sub (ip _)).const_mul _
  rw [e0, ← integral_sub (ip _) (ip _), ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add (iy.const_mul _) (iz.const_mul _),
    ← integral_add ij ik]
  apply integral_mono_ae (il.const_mul _) (ij.add ik)
  filter_upwards [hs,hq] with w h hw'
  have splitSum (f : Fin n → ℝ) : (∑ j ∈ Iio i, f j) + (∑ j ∈ Ici i, f j) = ∑ j, f j := by
    rw [← sum_union (disjoint_left.mpr fun j hj hk ↦
      (not_le_of_gt (mem_Iio.mp hj)) (mem_Ici.mp hk)),
      show Iio i ∪ Ici i = univ by ext j; simp [lt_or_ge]]
  let e := x - (∑ j, X j w) / Real.sqrt v
  have ht : (v - ∑ j ∈ Iio i, a j w) / v + 3*d^2 = (z w).2 + a i w / v := by
    simp only [z,replacementState,a,show Iic i = insert i (Iio i) by ext j; simp [le_iff_eq_or_lt],
      sum_insert (show i ∉ Iio i by simp)]
    ring
  have hR : (∑ j ∈ Ici i, a j w) / v ≤ (z w).2 + a i w / v := by
    rw [← ht, show (∑ j ∈ Ici i, a j w) = v - ∑ j ∈ Iio i, a j w from
      eq_sub_of_add_eq' ((splitSum fun j ↦ a j w).trans hw')]
    exact le_add_of_nonneg_right (by positivity)
  have he : (z w).1 - e = (∑ j ∈ Ici i, X j w) / Real.sqrt v := by
    simp only [z,replacementState,e,← splitSum (fun j ↦ X j w)]
    ring
  have hP : P (Iio i) w = 1 / (((z w).2 + a i w / v) * (d^2 + e^2)) := by
    rw [← ht]
    rfl
  have g := clock_step hv (sq_pos_of_pos hd) h.1 h.2.1 h.2.2 (z w).1 e (X i w) _ _ c he hR
  rw [← hP] at g
  exact g

/-- The terminal weight is concentrated at scale d, while the initial
potential is nonnegative. These bounds also allow an atom at the threshold. -/
theorem clock_endpoints (hv : 0 < v) (hd : 0 < d)
    (row : BoundedDifferences μ X F (d * Real.sqrt v))
    (hq : ∀ᵐ w ∂μ, predictableTotal μ X F w = v) (x : ℝ)
    {D : ℝ} (he : ∀ y, |cdf (μ.map (fun w ↦ (∑ i, X i w) / Real.sqrt v)) y -
      cdf (gaussianReal 0 1) y| ≤ D) :
    let P := clockPotential μ X F v d x
    (∫ w, P univ w ∂μ) - (∫ w, P ∅ w ∂μ) ≤ 1 / (3*d^4) * (3*D + 18*d) := by
  intro P
  let S := fun w ↦ (∑ i, X i w) / Real.sqrt v
  have hm : Measurable S := (Finset.measurable_sum _ fun j _ ↦ row.measurable j).div_const _
  have : IsProbabilityMeasure (μ.map S) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hb := gaussian_inverse_quadratic (ν := μ.map S) he x hd
  rw [integral_map hm.aemeasurable
    (by apply Measurable.aestronglyMeasurable; fun_prop)] at hb
  have h0 : 0 ≤ ∫ w, P ∅ w ∂μ := by
    apply integral_nonneg
    intro w
    simp only [P, clockPotential, sum_empty, sub_zero, div_self hv.ne']
    positivity
  apply le_trans (sub_le_self _ h0)
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1 / (3*d^4)))
  rw [← integral_const_mul]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [hq] with w hw
  change (∑ j, μ[X j ^ 2 | F j] w) = v at hw
  simp only [P,clockPotential,hw,sub_self,zero_div,zero_add,S,div_pow]
  field_simp

/-- Summing over the predictable clock replaces the sum over variance
blocks in (2.26). The scalar c is free for the final optimization. -/
theorem clock_localization (hv : 0 < v) (hd : 0 < d)
    (row : BoundedDifferences μ X F (d * Real.sqrt v))
    (hq : ∀ᵐ w ∂μ, predictableTotal μ X F w = v)
    (cost : incrementFourth μ X ≤ 24 * d ^ 5 * v ^ 2) (x c : ℝ)
    {D : ℝ} (he : ∀ y, |cdf (μ.map (fun w ↦ (∑ i, X i w) / Real.sqrt v)) y -
      cdf (gaussianReal 0 1) y| ≤ D) :
    c * (∑ i, ∫ w, localizedThird (replacementState μ X F v d x i w)
      (X i w / Real.sqrt v) ∂μ) ≤ 24*c^2*d^5 + 31104 / d^4 * (D+d) := by
  let P := clockPotential μ X F v d x
  have h := sum_le_sum (s := univ) fun i _ ↦ clock_expected_step hv hd row hq x c i
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum,
    initial_segment_telescope (fun s ↦ ∫ w, P s w ∂μ)] at h
  apply h.trans
  apply add_le_add
  · apply le_trans (mul_le_mul_of_nonneg_left cost (by positivity : 0 ≤ c^2/v^2))
    exact le_of_eq (by field_simp)
  · apply le_trans (mul_le_mul_of_nonneg_left (clock_endpoints hv hd row hq x he)
      (by norm_num : (0:ℝ) ≤ 5184))
    have hp := (abs_nonneg _).trans (he 0)
    field_simp
    linarith only [hp]

end ELU
