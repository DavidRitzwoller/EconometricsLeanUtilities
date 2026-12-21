/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.QuadraticUpdate
public import ELU.Probability.ConditionalMeanLaw
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Exponential moments of quadratic forms with small row sums

For centered independent coordinates bounded by one, eliminate one
coordinate at a time. Hoeffding's lemma controls the conditional
exponential moment and the update preserves the row constraint.
-/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Finset Real
open scoped ENNReal
namespace ELU

variable {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}


theorem bounded_quad_step {Y : Ω → ℝ} {v : ℝ} (hm : Measurable Y)
    (hb : ∀ᵐ w ∂μ, |Y w| ≤ 1) (hz : (∫ w, Y w ∂μ) = 0)
    (hv : (∫ w, Y w ^ 2 ∂μ) = v) (hl : 0 ≤ v) (hu : v ≤ 1) (d l : ℝ) :
    (∫ w, exp (d * (Y w ^ 2 - v) + 2 * l * Y w) ∂μ) ≤ exp (d ^ 2 + 4 * l ^ 2) := by
  let Z := fun w ↦ d * (Y w ^ 2 - v) + 2 * l * Y w
  let B := |d| + 2 * |l|
  have hm' : Measurable Z := by unfold Z; fun_prop
  have hZ : ∀ᵐ w ∂μ, Z w ∈ Set.Icc (-B) B := by
    filter_upwards [hb] with w h
    apply abs_le.mp
    have h' : Y w ^ 2 ≤ 1 := by nlinarith [sq_abs (Y w),abs_nonneg (Y w)]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr
        ⟨by linarith [sq_nonneg (Y w)],by linarith⟩)
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_of_le_one_right (by positivity) h
  have hi := MemLp.of_bound (p := 2) hm.aestronglyMeasurable 1
    (hb.mono fun w h ↦ (Real.norm_eq_abs _).trans_le h)
  have h0 : (∫ w, Z w ∂μ) = 0 := by
    unfold Z
    have hd : Integrable (fun w ↦ Y w ^ 2 - v) μ := hi.integrable_sq.sub (integrable_const v)
    rw [integral_add (hd.const_mul d)
      ((hi.integrable one_le_two).const_mul _),integral_const_mul,integral_const_mul,
      integral_sub hi.integrable_sq (integrable_const v),hz,hv]
    simp
  have ht := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hm'.aemeasurable hZ h0).mgf_le 1
  change (∫ w, exp (1 * Z w) ∂μ) ≤ _ at ht
  simp only [one_mul,NNReal.coe_pow,NNReal.coe_div,coe_nnNorm,NNReal.coe_ofNat,
    Real.norm_eq_abs,one_pow,mul_one,div_pow,sq_abs] at ht
  refine ht.trans (Real.exp_le_exp.mpr ?_)
  unfold B
  nlinarith only [sq_nonneg (|d| - 2 * |l|),sq_abs d,sq_abs l]

theorem quadCenter_exp_integrable (hm : ∀ j, Measurable (X j))
    (hb : ∀ j, ∀ᵐ w ∂μ, |X j w| ≤ 1) (s : Finset ι) (A : ι → ι → ℝ) (m : ι → ℝ) :
    Integrable (fun w ↦ exp (quadCenter s A m (fun j ↦ X j w))) μ := by
  have h : Measurable (fun w ↦ exp (quadCenter s A m (fun j ↦ X j w))) := by
    unfold quadCenter
    fun_prop
  refine Integrable.mono' (integrable_const
    (exp ((∑ j ∈ s, ∑ k ∈ s, |A j k|) - ∑ j ∈ s, A j j * m j)))
    h.aestronglyMeasurable ?_
  filter_upwards [ae_all_iff.mpr (fun j : ↥s ↦ hb j)] with w hw
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  refine sub_le_sub ?_ le_rfl
  exact sum_le_sum fun j hj ↦ sum_le_sum fun k hk ↦ (le_abs_self _).trans (by
    rw [abs_mul,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _)
      ((mul_le_of_le_one_right (abs_nonneg _) (hw ⟨k,hk⟩)).trans (hw ⟨j,hj⟩)))

theorem quadCenter_mgf (hm : ∀ j, Measurable (X j)) (hi : iIndepFun X μ)
    (hb : ∀ j, ∀ᵐ w ∂μ, |X j w| ≤ 1) (hz : ∀ j, (∫ w, X j w ∂μ) = 0)
    (m : ι → ℝ) (hv : ∀ j, (∫ w, X j w ^ 2 ∂μ) = m j)
    (hu : ∀ j, m j ∈ Set.Icc 0 1) (s : Finset ι) (A : ι → ι → ℝ)
    (hs : ∀ j k, A j k = A k j) (hr : ∀ j ∈ s, ∑ k ∈ s, |A j k| ≤ 1 / 32) :
    (∫ w, exp (quadCenter s A m (fun j ↦ X j w)) ∂μ) ≤ exp (4 * quadMass s A) := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty => simp [quadCenter,quadMass]
  | insert i s hn ih =>
    let T := fun w ↦ fun j : ↥s ↦ X j w
    have ht : Measurable T := Measurable.of_eval fun j ↦ hm j
    let U := fun w ↦ quadCenter s A m (fun j ↦ X j w)
    let V := fun w ↦ ∑ j ∈ s, A i j * X j w
    have hX (j) (hj : j ∈ s) : Measurable[MeasurableSpace.comap T inferInstance] (X j) :=
      (measurable_pi_apply (⟨j,hj⟩ : ↥s)).comp
        (show Measurable[MeasurableSpace.comap T inferInstance] T from
          measurable_iff_comap_le.mpr le_rfl)
    have hU : Measurable[MeasurableSpace.comap T inferInstance] U := by
      unfold U quadCenter
      exact (Finset.measurable_sum _ fun j hj ↦ Finset.measurable_sum _ fun k hk ↦
        ((hX j hj).mul (hX k hk)).const_mul _).sub_const _
    have hV : Measurable[MeasurableSpace.comap T inferInstance] V :=
      Finset.measurable_sum _ fun j hj ↦ (hX j hj).const_mul _
    let Z := fun w ↦ (U w,V w)
    have hmZ : Measurable[MeasurableSpace.comap T inferInstance] Z := hU.prodMk hV
    have hZ : Measurable Z := hmZ.mono ht.comap_le le_rfl
    have hind : IndepFun Z (X i) μ := by
      obtain ⟨g,hg,he⟩ := hmZ.stronglyMeasurable.exists_eq_measurable_comp
      change Z = g ∘ T at he
      rw [he]
      exact (hi.indepFun_finset s {i} (by simp [hn]) hm).comp hg.measurable
        (measurable_pi_apply (⟨i,by simp⟩ : ↥({i} : Finset ι)))
    let f := fun p : (ℝ × ℝ) × ℝ ↦
      exp (p.1.1 + (A i i * (p.2 ^ 2 - m i) + 2 * p.1.2 * p.2))
    have hf : Measurable f := by unfold f; fun_prop
    have he : (fun w ↦ exp (quadCenter (insert i s) A m (fun j ↦ X j w))) =
        fun w ↦ f (Z w,X i w) := by
      funext w
      rw [quadCenter_insert hn hs]
    have hp := quadCenter_exp_integrable hm hb (insert i s) A m
    rw [he] at hp ⊢
    have hc := condExp_independent_input hZ (hm i) hind hf hp
    let c := A i i ^ 2 + 4 * ∑ j ∈ s, A i j ^ 2 * m j
    have ht' := (quadCenter_exp_integrable hm hb s (quadUpdate A i) m).const_mul (exp c)
    rw [← integral_condExp hZ.comap_le]
    refine (integral_mono_ae integrable_condExp ht' ?_).trans ?_
    · filter_upwards [hc] with w hw
      have hm' : Measurable (fun y ↦ f (Z w,y)) :=
        hf.comp ((measurable_const (a := Z w)).prodMk measurable_id)
      rw [hw,integral_map (hm i).aemeasurable hm'.aestronglyMeasurable]
      simp only [f,Z,Real.exp_add (U w),integral_const_mul]
      refine (mul_le_mul_of_nonneg_left (bounded_quad_step (hm i) (hb i) (hz i) (hv i)
        (hu i).1 (hu i).2 (A i i) (V w)) (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add,← Real.exp_add]
      congr 1
      unfold U V c
      linarith only [quadCenter_update s A i m (fun j ↦ X j w)]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (ih _ (quadUpdate_symm hs i)
      (quadUpdate_rows hn hs hr)) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    have hle : (∑ j ∈ s, A i j ^ 2 * m j) ≤ ∑ j ∈ s, A i j ^ 2 :=
      sum_le_sum fun j _ ↦ mul_le_of_le_one_right (sq_nonneg _) (hu j).2
    unfold c
    linarith only [quadUpdate_mass hn hs hr,hle]

end ELU
