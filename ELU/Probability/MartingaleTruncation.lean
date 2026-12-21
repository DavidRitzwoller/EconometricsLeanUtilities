/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.MartingaleFourth
import Mathlib.Probability.CondVar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Truncating and recentering finite martingale difference rows -/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
namespace ELU

variable {Ω : Type*} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → ℝ}
    {F : Fin n → MeasurableSpace Ω}

/-- Orthogonality gives the exact second moment, even for a random history. -/
theorem martingale_sum_second (h : PriorHistory X F) (hi : ∀ i, MemLp (X i) 2 μ)
    (hz : ∀ i, μ[X i | F i] =ᵐ[μ] fun _ ↦ 0) :
    (∫ w, (∑ i, X i w)^2 ∂μ) = incrementVariance μ X := by
  have cross (i j) (hij : i < j) : (∫ w, X i w * X j w ∂μ) = 0 := by
    have hp := condExp_mul_of_stronglyMeasurable_left (h.observed i j hij).stronglyMeasurable
      ((hi i).integrable_mul (hi j)) ((hi j).integrable one_le_two)
    change (∫ w, (X i * X j) w ∂μ) = 0
    rw [← integral_condExp (h.le j),integral_congr_ae hp]
    apply integral_eq_zero_of_ae
    filter_upwards [hz j] with w hw
    rw [Pi.mul_apply,hw,mul_zero,Pi.zero_apply]
  have hp (i j) : Integrable (fun w ↦ X i w * X j w) μ := (hi i).integrable_mul (hi j)
  simp only [incrementVariance,sq,sum_mul]
  simp only [mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hp i j]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ ↦ hp i j),sum_eq_single_of_mem i (mem_univ _)]
  intro j _ hji
  rcases lt_or_gt_of_ne hji with e | e
  · simp_rw [mul_comm (X i _)]
    exact cross j i e
  · exact cross i j e

/-- Keep observations at the cutoff, then subtract the predictable mean. -/
noncomputable def recenteredCut (μ : Measure Ω) (G : MeasurableSpace Ω)
    (r : ℝ) (f : Ω → ℝ) : Ω → ℝ :=
  let T := {w | |f w| ≤ r}.indicator f
  T - μ[T | G]

/-- The discarded variance and mean square error together equal twice the tail
second moment. This accounts for the contribution of the conditional mean. -/
theorem recenteredCut_estimates {f : Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hl : G ≤ m) (hm : Measurable f) (h4 : MemLp (f ^ 2) 2 μ)
    (hz : μ[f | G] =ᵐ[μ] fun _ ↦ 0) :
    let Y := recenteredCut μ G r f
    MemLp Y 2 μ ∧ (∀ᵐ w ∂μ, |Y w| ≤ 2*r) ∧
    μ[Y | G] =ᵐ[μ] (fun _ ↦ 0) ∧ μ[Y ^ 2 | G] ≤ᵐ[μ] μ[f ^ 2 | G] ∧
    (∫ w, (f w - Y w)^2 ∂μ) ≤ (∫ w, (f w ^ 2)^2 ∂μ) / r^2 ∧
    (∫ w, f w ^ 2 ∂μ) - (∫ w, Y w ^ 2 ∂μ) ≤ 2 * (∫ w, (f w ^ 2)^2 ∂μ) / r^2 := by
  let A := {w | |f w| ≤ r}
  let T := A.indicator f
  let R := f - T
  let Y := T - μ[T | G]
  have hf : MemLp f 2 μ :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr (h4.integrable one_le_two)
  have ht : MemLp T 2 μ := hf.indicator
    (measurableSet_le hm.norm measurable_const).nullMeasurableSet
  have hi := ht.integrable one_le_two
  have hR : MemLp R 2 μ := hf.sub ht
  have tb (w) : |T w| ≤ r := by
    by_cases e : |f w| ≤ r <;> simp [T,A,e,hr.le]
  refine ⟨ht.sub (ht.condExp one_le_two),?_,condexp_sub_condexp hl T hi,?_,?_⟩
  · have l := condExp_mono (m := G) (integrable_const (-r)) hi
      (Eventually.of_forall fun w ↦ (abs_le.mp (tb w)).1)
    have u := condExp_mono (m := G) hi (integrable_const r)
      (Eventually.of_forall fun w ↦ (abs_le.mp (tb w)).2)
    rw [condExp_const hl] at l u
    filter_upwards [l,u] with w lw uw
    change |T w - μ[T | G] w| ≤ _
    exact (abs_sub _ _).trans (by linarith [tb w,abs_le.mpr ⟨lw,uw⟩])
  · refine (condVar_ae_le_condExp_sq hl ht).trans (condExp_mono ht.integrable_sq
      hf.integrable_sq (Eventually.of_forall ?_))
    intro w
    by_cases e : w ∈ A <;> simp [T,Set.indicator,e,sq_nonneg]
  have ec : μ[R | G] =ᵐ[μ] fun w ↦ -μ[T | G] w := by
    filter_upwards [condExp_sub (hf.integrable one_le_two) hi G,hz] with w hw hw'
    change μ[f - T | G] w = _
    rw [hw,Pi.sub_apply,hw',zero_sub]
  have ex := integral_sq_sub_eq_condexp_decomposition μ hl T ht 0
  have er := integral_sq_sub_eq_condexp_decomposition μ hl R hR 0
  simp only [sub_zero] at er ex
  have e1 : (∫ w, (R w - μ[R | G] w)^2 ∂μ) = ∫ w, (f w - Y w)^2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [ec] with w hw
    simp only [hw,R,Y,Pi.sub_apply]
    ring
  have e2 : (∫ w, μ[R | G] w ^ 2 ∂μ) = ∫ w, μ[T | G] w ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [ec] with w hw
    rw [hw,neg_sq]
  rw [e1,e2] at er
  have e3 : (∫ w, f w ^ 2 ∂μ) = (∫ w, T w ^ 2 ∂μ) + ∫ w, R w ^ 2 ∂μ := by
    rw [← integral_add ht.integrable_sq hR.integrable_sq]
    apply integral_congr_ae
    exact Eventually.of_forall fun w ↦ by
      by_cases e : w ∈ A <;> simp [R,T,Set.indicator,e]
  have tail : (∫ w, R w ^ 2 ∂μ) ≤ (∫ w, (f w ^ 2)^2 ∂μ) / r^2 := by
    rw [le_div_iff₀ (by positivity),← integral_mul_const]
    apply integral_mono (hR.integrable_sq.mul_const _) h4.integrable_sq
    intro w
    by_cases e : |f w| ≤ r
    · simp [R,T,A,Set.indicator,e,sq_nonneg]
    · have hh := pow_le_pow_left₀ hr.le (le_of_not_ge e) 2
      rw [sq_abs] at hh
      simp only [R,T,Pi.sub_apply,Set.indicator_of_notMem (show w ∉ A from e),sub_zero]
      exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq (sq _).symm
  change (∫ w, T w ^ 2 ∂μ) = (∫ w, Y w ^ 2 ∂μ) + _ at ex
  have h0 : 0 ≤ ∫ w, μ[T | G] w ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have h1 : 0 ≤ ∫ w, (f w - Y w)^2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  change (∫ w, (f w - Y w)^2 ∂μ) ≤ _ ∧ (∫ w, f w ^ 2 ∂μ) - (∫ w, Y w ^ 2 ∂μ) ≤ _
  constructor
  · linarith only [tail,er,h0]
  · rw [mul_div_assoc]
    linarith only [tail,er,ex,e3,h1]


/-- Haeusler (1988), p. 280, before (2.4). The truncation radius is r.
The last estimate bounds the expected variance still to be filled. -/
theorem martingale_recenteredCut {r : ℝ} (hr : 0 < r)
    (hm : ∀ i, Measurable (X i)) (h : PriorHistory X F)
    (h4 : ∀ i, MemLp (X i ^ 2) 2 μ) (hz : ∀ i, μ[X i | F i] =ᵐ[μ] fun _ ↦ 0) :
    let Y := fun i ↦ recenteredCut μ (F i) r (X i)
    (∀ i, Measurable (Y i)) ∧ PriorHistory Y F ∧
    (∀ i, ∀ᵐ w ∂μ, |Y i w| ≤ 2*r) ∧ (∀ i, μ[Y i | F i] =ᵐ[μ] fun _ ↦ 0) ∧
    predictableTotal μ Y F ≤ᵐ[μ] predictableTotal μ X F ∧
    (∫ w, ((∑ i, X i w) - ∑ i, Y i w)^2 ∂μ) ≤ incrementFourth μ X / r^2 ∧
    incrementVariance μ X - incrementVariance μ Y ≤ 2 * incrementFourth μ X / r^2 := by
  let Y := fun i ↦ recenteredCut μ (F i) r (X i)
  have e (i) := recenteredCut_estimates hr (h.le i) (hm i) (h4 i) (hz i)
  have ym (i) : Measurable (Y i) :=
    ((hm i).indicator (measurableSet_le (hm i).norm measurable_const)).sub
      (stronglyMeasurable_condExp.mono (h.le i)).measurable
  have yh : PriorHistory Y F := by
    refine ⟨h.le,h.mono,fun i j hij ↦ ?_⟩
    have ho := h.observed i j hij
    have hs : MeasurableSet {x : ℝ | |x| ≤ r} :=
      measurableSet_le measurable_id.norm measurable_const
    exact (ho.indicator (ho hs)).sub
      (stronglyMeasurable_condExp.mono (h.mono hij.le)).measurable
  refine ⟨ym,yh,fun i ↦ (e i).2.1,fun i ↦ (e i).2.2.1,?_,?_,?_⟩
  · filter_upwards [ae_all_iff.mpr fun i ↦ (e i).2.2.2.1] with w hw
    exact sum_le_sum fun i _ ↦ hw i
  · let D := fun i ↦ X i - Y i
    have dh : PriorHistory D F := ⟨h.le,h.mono,
      fun i j hij ↦ (h.observed i j hij).sub (yh.observed i j hij)⟩
    have hx (i) : MemLp (X i) 2 μ :=
      (memLp_two_iff_integrable_sq (hm i).aestronglyMeasurable).mpr ((h4 i).integrable one_le_two)
    have dz (i) : μ[D i | F i] =ᵐ[μ] fun _ ↦ 0 := by
      refine (condExp_sub ((hx i).integrable one_le_two)
        ((e i).1.integrable one_le_two) (F i)).trans ?_
      filter_upwards [hz i,(e i).2.2.1] with w hw hw'
      rw [Pi.sub_apply,hw,hw',sub_zero]
    simp only [← sum_sub_distrib]
    change (∫ w, (∑ i, D i w)^2 ∂μ) ≤ _
    rw [martingale_sum_second dh (fun i ↦ (hx i).sub (e i).1) dz,incrementFourth,sum_div]
    exact sum_le_sum fun i _ ↦ (e i).2.2.2.2.1
  · rw [incrementVariance,incrementVariance,← sum_sub_distrib,incrementFourth,mul_sum,sum_div]
    exact sum_le_sum fun i _ ↦ (e i).2.2.2.2.2


/-- Centered truncation costs at most a factor of sixteen in fourth moment. -/
theorem recenteredCut_fourth {f : Ω → ℝ} {r : ℝ} (hl : G ≤ m) (hm : Measurable f)
    (h4 : MemLp (f ^ 2) 2 μ) :
    MemLp (recenteredCut μ G r f ^ 2) 2 μ ∧
    (∫ w, (recenteredCut μ G r f w ^ 2)^2 ∂μ) ≤ 16 * ∫ w, (f w ^ 2)^2 ∂μ := by
  let A := {w | |f w| ≤ r}
  let T := A.indicator f
  let P := μ[T | G]
  let Q := μ[T ^ 2 | G]
  have ha : MeasurableSet A := measurableSet_le hm.norm measurable_const
  have ht : Measurable T := hm.indicator ha
  have t4 : MemLp (T ^ 2) 2 μ := by
    rw [show T ^ 2 = A.indicator (f ^ 2) by
      ext w; by_cases e : w ∈ A <;> simp [T,Set.indicator,e]]
    exact h4.indicator ha.nullMeasurableSet
  have t2 : MemLp T 2 μ :=
    (memLp_two_iff_integrable_sq ht.aestronglyMeasurable).mpr (t4.integrable one_le_two)
  have hq : MemLp Q 2 μ := t4.condExp one_le_two
  have hv : ∀ᵐ w ∂μ, P w ^ 2 ≤ Q w := by
    have hp : 0 ≤ᵐ[μ] Var[T; μ | G] :=
      condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
    filter_upwards [hp,condVar_ae_eq_condExp_sq_sub_sq_condExp hl t2] with w hw he
    exact sub_nonneg.mp (hw.trans_eq he)
  have hY : Measurable (recenteredCut μ G r f) :=
    ht.sub (stronglyMeasurable_condExp.mono hl).measurable
  have hb : (fun w ↦ (recenteredCut μ G r f w ^ 2)^2) ≤ᵐ[μ]
      fun w ↦ 8 * ((T w ^ 2)^2 + Q w ^ 2) := by
    filter_upwards [hv] with w hw
    change ((T w - P w)^2)^2 ≤ _
    have h : (T w - P w)^2 ≤ 2 * (T w ^ 2 + Q w) := by
      nlinarith only [hw,sq_nonneg (T w + P w)]
    nlinarith only [pow_le_pow_left₀ (sq_nonneg _) h 2,sq_nonneg (T w ^ 2 - Q w)]
  have it : Integrable (fun w ↦ (T w ^ 2)^2) μ := t4.integrable_sq
  have iq := hq.integrable_sq
  have ig := (it.add iq).const_mul (8 : ℝ)
  have iy : Integrable (fun w ↦ (recenteredCut μ G r f w ^ 2)^2) μ :=
    ig.mono' ((hY.pow_const 2).pow_const 2).aestronglyMeasurable (by
      filter_upwards [hb] with w hw
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact hw)
  refine ⟨(memLp_two_iff_integrable_sq (hY.pow_const 2).aestronglyMeasurable).mpr iy,?_⟩
  have hs := integral_mono_ae iy ig hb
  rw [integral_const_mul,integral_add' it iq] at hs
  have hq' : (∫ w, Q w ^ 2 ∂μ) ≤ ∫ w, (T w ^ 2)^2 ∂μ := by
    have e := integral_sq_sub_eq_condexp_decomposition μ hl _ t4 0
    simp only [sub_zero] at e
    exact (le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _)).trans_eq e.symm
  have ht' : (∫ w, (T w ^ 2)^2 ∂μ) ≤ ∫ w, (f w ^ 2)^2 ∂μ := by
    apply integral_mono it h4.integrable_sq
    intro w
    by_cases e : w ∈ A <;> simp [T,e,sq_nonneg]
  linarith only [hs,hq',ht']

end ELU
