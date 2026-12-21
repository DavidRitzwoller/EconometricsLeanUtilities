/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.FirstOrder.Products
public import Mathlib.Probability.ConditionalExpectation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Fourth moments of additive rows

The square of a centered row splits into terms whose one-coordinate projections are constant.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology ENNReal
namespace ELU.FiniteOrder

variable {Ω E ι : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ι → Ω → E}
    {X Y : Ω → ℝ} {i j : ι} {B D T : ℝ} {U Z : ι → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem top_sq (hx : MemLp X ∞ μ) : MemLp (X ^ 2) ∞ μ := by
  rw [sq]
  exact hx.mul hx

theorem mass_cap (hx : MemLp X ∞ μ) (hy : MemLp Y ∞ μ)
    (hb : ∀ᵐ w ∂μ, |X w| ≤ B) : mass μ (X * Y) ≤ B ^ 2 * mass μ Y := by
  unfold mass
  rw [← integral_const_mul]
  refine integral_mono_ae ((hx.mul (r := ∞) hy).mono_exponent
    (by simp : (2 : ℝ≥0∞) ≤ ∞)).integrable_sq
    (((hy.mono_exponent (by simp : (2 : ℝ≥0∞) ≤ ∞)).integrable_sq).const_mul _) ?_
  filter_upwards [hb] with w hw
  rw [Pi.mul_apply, mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq' (neg_le_of_abs_le hw) (le_of_abs_le hw))
    (sq_nonneg _)

theorem mass_factor (h : Sample μ W) (mx : Measurable[info W {i}] X)
    (my : Measurable[others W i] Y) (hx : MemLp X ∞ μ) (hy : MemLp Y ∞ μ) :
    mass μ (X * Y) = mass μ X * mass μ Y := by
  have e := factor_mul h (mx.pow_const 2) (my.pow_const 2) (top_sq hx) (top_sq hy)
  simpa only [mass, Pi.mul_apply, mul_pow, Pi.pow_apply] using e

omit [DecidableEq ι] in
theorem centered_fourth (h : Sample μ W) (hu : ∀ r, Site μ W r D (U r)) :
    mass μ ((∑ r, U r) ^ 2) ≤
      (17 * mass μ (∑ r, U r) + 16 * D ^ 2) * mass μ (∑ r, U r) := by
  classical
  let G := rowSum 0 U
  have eg : (∑ r, U r) = G := (zero_add _).symm
  have tg := row_top h hu 0
  have hf i := local_row_mul h (by simp : ({i} : Finset ι).card ≤ 3)
    (hu i).meas ((hu i).top h) hu 0
  have hv := variance_omitted_const h hf (fun i ↦ ⟨_, project_site_row h (hu i) hu 0⟩)
  rw [← Finset.sum_mul, eg, show G * rowSum 0 U = G ^ 2 from (sq _).symm,
    variance_eq_sub ((top_sq tg).mono_exponent le_top)] at hv
  change mass μ (G ^ 2) - mass μ G ^ 2 ≤ 8 * ∑ i, mass μ (U i * G) at hv
  have ha i : mass μ (U i * G) ≤
      2 * (D ^ 2 + mass μ G) * mass μ (U i) := by
    have ti := (hu i).top h
    have tr := rest_top h hu 0 i
    have er : mass μ (rest 0 U i) ≤ mass μ G := by
      rw [show G = _ from row_split 0 U i, mass_split h (hu i) (rest_meas hu 0 i) tr]
      exact le_add_of_nonneg_left (mass_pos _ _)
    have e : U i * G = U i * U i + U i * rest 0 U i := by
      rw [show G = _ from row_split 0 U i, mul_add]
    rw [e]
    refine (mass_add_bound ((ti.mul (r := ∞) ti).mono_exponent le_top)
      ((ti.mul (r := ∞) tr).mono_exponent le_top)).trans ?_
    rw [mass_factor h (hu i).meas (rest_meas hu 0 i) ti tr]
    linarith only [mass_cap ti ti (hu i).bound, mul_le_mul_of_nonneg_left er (mass_pos μ (U i))]
  have ee : mass μ G = ∑ i, mass μ (U i) := by
    unfold mass
    simp only [sq]
    have e : G * G = ∑ i, U i * G := by rw [← Finset.sum_mul, eg]
    change (∫ w, (G * G) w ∂μ) = _
    rw [e]
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ ↦ (hf i).lp.integrable one_le_two]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← integral_condExp (h.le (univ.erase i)),
      integral_congr_ae (project_site_row h (hu i) hu 0)]
    simp
  have he := sum_le_sum (s := univ) fun i _ ↦ ha i
  rw [← mul_sum, ← ee] at he
  rw [eg]
  linarith only [he, hv]

omit [DecidableEq ι] in
/-- Fourth moment with the baseline and the two fluctuation costs separated. -/
theorem row_fourth (h : Sample μ W) (hu : ∀ r, Site μ W r D (U r)) (c : ℝ)
    (ht : mass μ (∑ r, U r) ≤ T) :
    mass μ (rowSum c U ^ 2) ≤
      8 * (c ^ 4 + (17 * T + 16 * D ^ 2) * mass μ (rowSum c U)) := by
  let G := ∑ r, U r
  have tg : MemLp G ∞ μ := memLp_finsetSum' _ fun i _ ↦ (hu i).top h
  have tm := (mass_pos μ G).trans ht
  have hm : mass μ G ≤ mass μ (rowSum c U) := by
    rw [row_mass h hu]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hk := (centered_fourth h hu).trans (mul_le_mul
    (add_le_add (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 17)) le_rfl)
    hm (mass_pos μ G) (by positivity))
  refine le_trans (b := 8 * (c^4 + mass μ (G ^ 2))) ?_
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hk) (by norm_num))
  unfold mass
  have ti := ((top_sq tg).mono_exponent (by simp : (2 : ℝ≥0∞) ≤ ∞)).integrable_sq
  have tj := ((top_sq (row_top h hu c)).mono_exponent
    (by simp : (2 : ℝ≥0∞) ≤ ∞)).integrable_sq
  have hu' : Integrable (fun w ↦ c^4 + (G ^ 2) w ^ 2) μ := (integrable_const _).add ti
  refine (integral_mono tj (hu'.const_mul 8) ?_).trans_eq ?_
  · intro w
    change ((c + G w)^2)^2 ≤ 8 * (c^4 + (G w^2)^2)
    have e : (c + G w)^2 ≤ 2 * (c^2 + G w^2) := by nlinarith [sq_nonneg (c - G w)]
    nlinarith only [pow_le_pow_left₀ (sq_nonneg _) e 2, sq_nonneg (c^2 - G w^2)]
  · rw [integral_const_mul, integral_add (integrable_const _) ti]
    simp

end ELU.FiniteOrder
