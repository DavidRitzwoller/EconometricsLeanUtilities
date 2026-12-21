/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.PredictableVariance
import ELU.Probability.QuadraticForm
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A fourth moment bound for martingale sums
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
namespace ELU

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {X : Fin n → Ω → ℝ} {F : Fin n → MeasurableSpace Ω}

/-- The linear term has conditional mean zero. The remaining mixed terms
are controlled by completing the square in the realized variation. -/
theorem fourth_step (s q x : ℝ) :
    ((s + x) ^ 2) ^ 2 - 8 * (s + x) ^ 2 * (q + x ^ 2) + 4 * (q + x ^ 2) ^ 2 ≤
      (s ^ 2) ^ 2 - 8 * s ^ 2 * q + 4 * q ^ 2 + 15 * (x ^ 2) ^ 2 +
        ((4 * s ^ 2 - 16 * q) * s) * x := by
  nlinarith only [sq_nonneg (s * x + 3 * x ^ 2)]

omit [IsProbabilityMeasure μ] in
theorem sum_square_lp (hm : ∀ i, Measurable (X i)) (h4 : ∀ i, MemLp (X i ^ 2) 2 μ)
    (t : Finset (Fin n)) : MemLp (fun w ↦ (∑ i ∈ t, X i w) ^ 2) 2 μ := by
  have hi (i j) := product_memLp_two hm (fun k ↦ by simpa only [sq] using h4 k) i j
  simp only [sq,sum_mul,mul_sum]
  exact memLp_finsetSum t fun i _ ↦ memLp_finsetSum t fun j _ ↦ hi j i

/-- Integrated polynomial estimate, with no boundedness assumption on the increments. -/
theorem fourth_potential (hm : ∀ i, Measurable (X i)) (h : PriorHistory X F)
    (h4 : ∀ i, MemLp (X i ^ 2) 2 μ) (hz : ∀ i, μ[X i | F i] =ᵐ[μ] fun _ ↦ 0)
    (t : Finset (Fin n)) :
    (∫ w, ((∑ i ∈ t, X i w) ^ 2) ^ 2 - 8 * (∑ i ∈ t, X i w) ^ 2 *
      (∑ i ∈ t, X i w ^ 2) + 4 * (∑ i ∈ t, X i w ^ 2) ^ 2 ∂μ) ≤
      15 * ∑ i ∈ t, ∫ w, (X i w ^ 2) ^ 2 ∂μ := by
  have hq (u : Finset (Fin n)) : MemLp (fun w ↦ ∑ i ∈ u, X i w ^ 2) 2 μ :=
    memLp_finsetSum u fun i _ ↦ h4 i
  let P := fun (u : Finset (Fin n)) (w : Ω) ↦
    ((∑ i ∈ u, X i w) ^ 2) ^ 2 - 8 * (∑ i ∈ u, X i w) ^ 2 *
      (∑ i ∈ u, X i w ^ 2) + 4 * (∑ i ∈ u, X i w ^ 2) ^ 2
  have hp (u) : Integrable (P u) μ := by
    have hs := sum_square_lp hm h4 u
    exact (hs.integrable_sq.sub ((hs.const_mul 8).integrable_mul (hq u))).add
      ((hq u).integrable_sq.const_mul 4)
  induction t using Finset.induction_on_max with
  | empty => simp
  | insert i u hu ih =>
    have hn : i ∉ u := fun hi ↦ (hu i hi).false
    let S := fun w ↦ ∑ j ∈ u, X j w
    let Q := fun w ↦ ∑ j ∈ u, X j w ^ 2
    let D := fun w ↦ 4 * S w ^ 2 - 16 * Q w
    have hs : Measurable[F i] S := Finset.measurable_sum _ fun j hj ↦ h.observed j i (hu j hj)
    have hQ : Measurable[F i] Q :=
      Finset.measurable_sum _ fun j hj ↦ (h.observed j i (hu j hj)).pow_const 2
    have hd : Measurable[F i] D :=
      (measurable_const.mul (hs.pow_const 2)).sub (measurable_const.mul hQ)
    have hl : MemLp D 2 μ :=
      ((sum_square_lp hm h4 u).const_mul 4).sub ((hq u).const_mul 16)
    have hx : MemLp (X i) 2 μ :=
      (memLp_two_iff_integrable_sq (hm i).aestronglyMeasurable).mpr
        ((h4 i).integrable one_le_two)
    have hsx : MemLp (S * X i) 2 μ := by
      apply (memLp_two_iff_integrable_sq
        (((hs.mono (h.le i) le_rfl).mul (hm i)).aestronglyMeasurable)).mpr
      simp only [Pi.mul_apply,mul_pow]
      exact (sum_square_lp hm h4 u).integrable_mul (h4 i)
    have hi : Integrable (D * S * X i) μ := by
      rw [mul_assoc]
      exact hl.integrable_mul hsx
    have he : (∫ w, (D * S * X i) w ∂μ) = 0 := by
      rw [← integral_condExp (h.le i),integral_congr_ae
        (condExp_mul_of_stronglyMeasurable_left (hd.mul hs).stronglyMeasurable hi
          (hx.integrable one_le_two))]
      apply integral_eq_zero_of_ae
      filter_upwards [hz i] with w hw
      rw [Pi.mul_apply,hw,mul_zero,Pi.zero_apply]
    have hb : Integrable (fun w ↦ 15 * (X i w ^ 2) ^ 2) μ :=
      (h4 i).integrable_sq.const_mul 15
    have H := integral_mono (hp (insert i u)) (((hp u).add hb).add hi) (by
      intro w
      simp only [P,Pi.add_apply,Pi.mul_apply,sum_insert hn]
      rw [add_comm (X i w),add_comm (X i w ^ 2)]
      exact fourth_step (S w) (Q w) (X i w))
    rw [integral_add' ((hp u).add hb) hi,he,integral_add' (hp u) hb,integral_const_mul] at H
    rw [sum_insert hn]
    change (∫ w, P u w ∂μ) ≤ _ at ih
    change (∫ w, P (insert i u) w ∂μ) ≤ _
    linarith only [ih,H]


/-- A martingale fourth-moment estimate in terms of realized quadratic variation. -/
theorem martingale_fourth_realized (hm : ∀ i, Measurable (X i)) (h : PriorHistory X F)
    (h4 : ∀ i, MemLp (X i ^ 2) 2 μ) (hz : ∀ i, μ[X i | F i] =ᵐ[μ] fun _ ↦ 0) :
    (∫ w, ((∑ i, X i w) ^ 2) ^ 2 ∂μ) ≤
      30 * incrementFourth μ X + 56 * ∫ w, (∑ i, X i w ^ 2) ^ 2 ∂μ := by
  let T := fun w ↦ (∑ i, X i w) ^ 2
  let Q := fun w ↦ ∑ i, X i w ^ 2
  have ht : MemLp T 2 μ := sum_square_lp hm h4 univ
  have hq : MemLp Q 2 μ := memLp_finsetSum univ fun i _ ↦ h4 i
  have hp := fourth_potential hm h h4 hz univ
  have hi := ((ht.const_mul 8).integrable_mul hq)
  have hP : Integrable (fun w ↦ T w ^ 2 - 8 * T w * Q w + 4 * Q w ^ 2) μ :=
    (ht.integrable_sq.sub hi).add (hq.integrable_sq.const_mul 4)
  have hb : (∫ w, T w ^ 2 ∂μ) ≤
      ∫ w, 2 * (T w ^ 2 - 8 * T w * Q w + 4 * Q w ^ 2) + 56 * Q w ^ 2 ∂μ := by
    apply integral_mono ht.integrable_sq ((hP.const_mul 2).add (hq.integrable_sq.const_mul 56))
    intro w
    simp only [Pi.add_apply]
    nlinarith only [sq_nonneg (T w - 8 * Q w)]
  rw [integral_add (hP.const_mul 2) (hq.integrable_sq.const_mul 56),
    integral_const_mul,integral_const_mul] at hb
  refine hb.trans (add_le_add ?_ le_rfl)
  exact (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
    (by unfold incrementFourth; ring)


/-- A decision made before each increment preserves centering and can only
decrease the sum of fourth moments. -/
theorem predictable_mask (hm : ∀ i, Measurable (X i)) (h : PriorHistory X F)
    (h4 : ∀ i, MemLp (X i ^ 2) 2 μ) (hz : ∀ i, μ[X i | F i] =ᵐ[μ] fun _ ↦ 0)
    {U : Fin n → Set Ω} (hu : ∀ i, MeasurableSet[F i] (U i)) :
    let Y := fun i ↦ (U i).indicator (X i)
    (∀ i, Measurable (Y i)) ∧ PriorHistory Y F ∧ (∀ i, MemLp (Y i ^ 2) 2 μ) ∧
    (∀ i, μ[Y i | F i] =ᵐ[μ] fun _ ↦ 0) ∧ incrementFourth μ Y ≤ incrementFourth μ X ∧
    (∀ i, μ[Y i ^ 2 | F i] =ᵐ[μ] (U i).indicator (μ[X i ^ 2 | F i])) := by
  let Y := fun i ↦ (U i).indicator (X i)
  have he (i) : Y i ^ 2 = (U i).indicator (X i ^ 2) := by
    funext w
    by_cases hw : w ∈ U i <;> simp [Y,Set.indicator,hw]
  have hy (i) : MemLp (Y i ^ 2) 2 μ := by
    rw [he]
    exact (h4 i).indicator (h.le i _ (hu i)).nullMeasurableSet
  refine ⟨fun i ↦ (hm i).indicator (h.le i _ (hu i)),
    ⟨h.le,h.mono,fun i j hij ↦ (h.observed i j hij).indicator (h.mono hij.le _ (hu i))⟩,
    hy,?_,?_,?_⟩
  · intro i
    have hx : MemLp (X i) 2 μ :=
      (memLp_two_iff_integrable_sq (hm i).aestronglyMeasurable).mpr
        ((h4 i).integrable one_le_two)
    refine (condExp_indicator (hx.integrable one_le_two) (hu i)).trans ?_
    filter_upwards [hz i] with w hw
    by_cases hw' : w ∈ U i <;> simp [Set.indicator,hw',hw]
  · apply sum_le_sum
    intro i _
    apply integral_mono (hy i).integrable_sq (h4 i).integrable_sq
    intro w
    by_cases hw : w ∈ U i <;> simp [Y,Set.indicator,hw,sq_nonneg]
  · intro i
    change μ[Y i ^ 2 | F i] =ᵐ[μ] _
    rw [he]
    exact condExp_indicator ((h4 i).integrable one_le_two) (hu i)

/-- Total predictable quadratic variation. -/
noncomputable def predictableTotal (μ : Measure Ω) (X : Fin n → Ω → ℝ)
    (F : Fin n → MeasurableSpace Ω) (w : Ω) := ∑ i, μ[X i ^ 2 | F i] w

/-- A fourth-moment estimate in terms of predictable quadratic variation. -/
theorem martingale_fourth_predictable (hm : ∀ i, Measurable (X i)) (h : PriorHistory X F)
    (h4 : ∀ i, MemLp (X i ^ 2) 2 μ) (hz : ∀ i, μ[X i | F i] =ᵐ[μ] fun _ ↦ 0) :
    (∫ w, ((∑ i, X i w) ^ 2) ^ 2 ∂μ) ≤
      142 * incrementFourth μ X + 112 * ∫ w, predictableTotal μ X F w ^ 2 ∂μ := by
  have ht : MemLp (predictableTotal μ X F) 2 μ :=
    memLp_finsetSum univ fun i _ ↦ (h4 i).condExp one_le_two
  have hj : MemLp (fun w ↦ ∑ i, squareInnovation μ X F i w) 2 μ :=
    memLp_finsetSum univ fun i _ ↦ squareInnovation_lp h4 i
  have hq : MemLp (fun w ↦ ∑ i, X i w ^ 2) 2 μ := memLp_finsetSum univ fun i _ ↦ h4 i
  have H := integral_mono hq.integrable_sq
    ((hj.integrable_sq.add ht.integrable_sq).const_mul 2) (by
      intro w
      simp only [Pi.add_apply,squareInnovation,Pi.sub_apply,Pi.pow_apply,
        sum_sub_distrib,predictableTotal]
      nlinarith only [sq_nonneg ((∑ i, X i w ^ 2) - 2 * ∑ i, μ[X i ^ 2 | F i] w)])
  rw [integral_const_mul,integral_add' hj.integrable_sq ht.integrable_sq] at H
  linarith only [H,squareInnovation_energy h h4,martingale_fourth_realized hm h h4 hz]

end ELU
