/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.MartingaleFourth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A deterministic comparison criterion for exact predictable variation

The second coordinate is remaining variance. The linear and centered quadratic
terms disappear on conditioning. Both fourth-order costs are paid from the
same sum of fourth moments. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
namespace ELU

/-- A one-step inequality in real variables. The coefficients are evaluated
at the sum before the step and the variance remaining after the step. -/
structure VarianceBarrier (U L M : ℝ × ℝ → ℝ) (K : ℝ) : Prop where
  regular : ∀ f ∈ ({U,L,M} : Set (ℝ × ℝ → ℝ)), Measurable f ∧ ∃ b, ∀ z, ‖f z‖ ≤ b
  step : ∀ s t a y : ℝ, 0 ≤ t → 0 ≤ a →
    U (s + y,t) ≤ U (s,t+a) + L (s,t) * y + M (s,t) * (y^2 - a) +
      K * ((y^2)^2 + a^2)

variable {Ω : Type*} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A bounded predictable coefficient times an innovation integrates to zero. -/
theorem predictable_cancel {Z : Ω → ℝ} {f : ℝ × ℝ → ℝ} {W : Ω → ℝ × ℝ}
    (hl : G ≤ m) (hw : Measurable[G] W) (hf : Measurable f ∧ ∃ b, ∀ z, ‖f z‖ ≤ b)
    (hi : MemLp Z 2 μ) (hz : μ[Z | G] =ᵐ[μ] fun _ ↦ 0) :
    Integrable (fun w ↦ f (W w) * Z w) μ ∧ (∫ w, f (W w) * Z w ∂μ) = 0 := by
  obtain ⟨hm,b,hb⟩ := hf
  have ht : MemLp (f ∘ W) 2 μ := MemLp.of_bound
    ((hm.comp hw).mono hl le_rfl).aestronglyMeasurable b (Eventually.of_forall fun w ↦ hb _)
  have hp := ht.integrable_mul hi
  refine ⟨hp,?_⟩
  change (∫ w, ((f ∘ W) * Z) w ∂μ) = 0
  rw [← integral_condExp hl,integral_congr_ae
    (condExp_mul_of_stronglyMeasurable_left (hm.comp hw).stronglyMeasurable hp
      (hi.integrable one_le_two))]
  apply integral_eq_zero_of_ae
  filter_upwards [hz] with w hw'
  rw [Pi.mul_apply,hw',mul_zero,Pi.zero_apply]

/-- Telescope over a finite row. No bound on the increments is required. -/
theorem varianceBarrier_expectation {U L M : ℝ × ℝ → ℝ} {K v : ℝ} (hk : 0 ≤ K)
    (b : VarianceBarrier U L M K) {n : ℕ} {X : Fin n → Ω → ℝ}
    {F : Fin n → MeasurableSpace Ω} (hm : ∀ i, Measurable (X i)) (h : PriorHistory X F)
    (h4 : ∀ i, MemLp (X i ^ 2) 2 μ) (hz : ∀ i, μ[X i | F i] =ᵐ[μ] fun _ ↦ 0)
    (hq : ∀ᵐ w ∂μ, predictableTotal μ X F w = v) :
    (∫ w, U ((∑ i, X i w),0) ∂μ) ≤ U (0,v) + 2 * K * incrementFourth μ X := by
  let a := fun i ↦ μ[X i ^ 2 | F i]
  let S := fun (u : Finset (Fin n)) w ↦ ∑ i ∈ u, X i w
  let T := fun (u : Finset (Fin n)) w ↦ v - ∑ i ∈ u, a i w
  let P := fun (u : Finset (Fin n)) w ↦ U (S u w,T u w)
  have ha (i) : Measurable[F i] (a i) := stronglyMeasurable_condExp.measurable
  have hn (i) : ∀ᵐ w ∂μ, 0 ≤ a i w :=
    condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hp (u) : Integrable (P u) μ := by
    obtain ⟨hu,c,hc⟩ := b.regular U (by simp)
    have hs : Measurable (S u) := Finset.measurable_sum _ fun i _ ↦ hm i
    have ht : Measurable (T u) := measurable_const.sub
      (Finset.measurable_sum _ fun i _ ↦ (ha i).mono (h.le i) le_rfl)
    exact (MemLp.of_bound (p := 1) (hu.comp (hs.prodMk ht)).aestronglyMeasurable c
      (Eventually.of_forall fun _ ↦ hc _)).integrable le_rfl
  have H (u : Finset (Fin n)) : (∫ w, P u w ∂μ) ≤
      U (0,v) + 2 * K * ∑ i ∈ u, ∫ w, (X i w ^ 2) ^ 2 ∂μ := by
    induction u using Finset.induction_on_max with
    | empty => simp [P,S,T]
    | insert i u hu ih =>
      have hnu : i ∉ u := fun e ↦ (hu i e).false
      let W := fun w ↦ (S u w,T (insert i u) w)
      have hs : Measurable[F i] (S u) :=
        Finset.measurable_sum _ fun j hj ↦ h.observed j i (hu j hj)
      have ht : Measurable[F i] (T (insert i u)) := by
        refine measurable_const.sub (Finset.measurable_sum _ fun j hj ↦ ?_)
        rcases mem_insert.mp hj with rfl | hj
        · exact ha _
        · exact (ha j).mono (h.mono (hu j hj).le) le_rfl
      have hw : Measurable[F i] W := hs.prodMk ht
      have hx : MemLp (X i) 2 μ :=
        (memLp_two_iff_integrable_sq (hm i).aestronglyMeasurable).mpr
          ((h4 i).integrable one_le_two)
      obtain ⟨il,el⟩ := predictable_cancel (h.le i) hw (b.regular L (by simp)) hx (hz i)
      have hy : μ[squareInnovation μ X F i | F i] =ᵐ[μ] fun _ ↦ 0 :=
        condexp_sub_condexp (h.le i) _ ((h4 i).integrable one_le_two)
      obtain ⟨im,em⟩ := predictable_cancel (h.le i) hw (b.regular M (by simp))
        (squareInnovation_lp h4 i) hy
      have ix : Integrable (fun w ↦ (X i w ^ 2) ^ 2) μ := (h4 i).integrable_sq
      have ia : Integrable (fun w ↦ a i w ^ 2) μ :=
        ((h4 i).condExp one_le_two).integrable_sq
      have eq : (∫ w, a i w ^ 2 ∂μ) ≤ ∫ w, (X i w ^ 2) ^ 2 ∂μ := by
        have e := integral_sq_sub_eq_condexp_decomposition μ (h.le i) _ (h4 i) 0
        simp only [sub_zero] at e
        exact (le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _)).trans_eq e.symm
      have H := integral_mono_ae (hp (insert i u))
        ((((hp u).add il).add im).add ((ix.add ia).const_mul K)) (by
          filter_upwards [hq,ae_all_iff.mpr hn] with w hv hw'
          have ht' : 0 ≤ T (insert i u) w := sub_nonneg.mpr
            ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ ↦ hw' j)).trans_eq hv)
          have es : S (insert i u) w = S u w + X i w := by simp [S,sum_insert hnu,add_comm]
          have et : T u w = T (insert i u) w + a i w := by
            simp only [T,sum_insert hnu]
            ring
          simp only [Pi.add_apply,P,es,et]
          exact b.step _ _ _ _ ht' (hw' i))
      rw [integral_add' (((hp u).add il).add im) ((ix.add ia).const_mul K),
        integral_add' ((hp u).add il) im,integral_add' (hp u) il,el,em,integral_const_mul,
        integral_add' ix ia] at H
      rw [sum_insert hnu]
      linarith only [H,ih,mul_le_mul_of_nonneg_left eq hk]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (H univ)
  filter_upwards [hq] with w hw
  have he : T univ w = 0 := sub_eq_zero.mpr hw.symm
  simp only [P,he,S]

end ELU
