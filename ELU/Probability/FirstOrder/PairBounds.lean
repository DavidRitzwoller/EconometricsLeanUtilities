/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.FirstOrder.Projection
public import ELU.Probability.FirstOrder.Fourth
public import Mathlib.Probability.ConditionalExpectation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Second moments of the projected entries

A projection pays for one coordinate contribution. The residual energy is bounded by row energy.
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
theorem mass_congr_ae (e : X =ᵐ[μ] Y) : mass μ X = mass μ Y :=
  integral_congr_ae (e.fun_comp (fun x ↦ x ^ 2))

omit [DecidableEq ι] [Fintype ι] in
theorem site_coefficient_bound (h : Sample μ W) (hx : Site μ W i B X) (hy : Site μ W i D Y) :
    (∫ w, X w * Y w ∂μ) ^ 2 ≤ B ^ 2 * D ^ 2 := by
  have ty := hy.top h
  have e := mean_sq_le_mass (((hx.top h).mul (r := ∞) ty).mono_exponent le_top)
  refine e.trans ((mass_cap (hx.top h) ty hx.bound).trans
    (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)))
  refine (integral_mono_ae (ty.mono_exponent
    (by simp : (2 : ℝ≥0∞) ≤ ∞)).integrable_sq (integrable_const (D^2)) ?_).trans_eq (by simp)
  filter_upwards [hy.bound] with w hw
  exact sq_le_sq' (neg_le_of_abs_le hw) (le_of_abs_le hw)

theorem scaled_rest_bound (h : Sample μ W) (hx : Site μ W i B X)
    (hu : ∀ r, Site μ W r D (U r)) (hz : ∀ r, Site μ W r D (Z r)) (d : ℝ) :
    mass μ ((∫ w, X w * U i w ∂μ) • rest d Z i) ≤
      B ^ 2 * D ^ 2 * mass μ (rowSum d Z) := by
  rw [mass_smul, row_mass_split h hz d i]
  exact mul_le_mul (site_coefficient_bound h hx (hu i))
    (le_add_of_nonneg_left (mass_pos _ _)) (mass_pos _ _) (by positivity)

omit [DecidableEq ι] in
theorem triple_bound (h : Sample μ W) (hx : Site μ W i B X)
    (hu : ∀ r, Site μ W r D (U r)) (hz : ∀ r, Site μ W r D (Z r)) (c : ℝ) :
    mass μ (fun _ ↦ ∫ w, X w * U i w * Z i w ∂μ) ≤
      B ^ 2 * D ^ 2 * mass μ (rowSum c U) := by
  classical
  have ta : MemLp (X * U i) ∞ μ := (hx.top h).mul ((hu i).top h)
  have he := mean_sq_le_mass ((ta.mul (r := ∞) ((hz i).top h)).mono_exponent le_top)
  have ha := mass_cap ((hz i).top h) ta (hz i).bound
  rw [mul_comm (Z i)] at ha
  have hb := mass_cap (hx.top h) ((hu i).top h) hx.bound
  rw [row_mass_split h hu c i]
  simp only [mass, integral_const, probReal_univ, one_smul]
  refine he.trans (ha.trans ?_)
  exact (mul_le_mul_of_nonneg_left hb (sq_nonneg D)).trans
    (by rw [← mul_assoc, mul_comm (D^2)]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mass_pos _ _)) (by positivity))

theorem projection_bound (h : Sample μ W) (hne : i ≠ j)
    (hx : Site μ W i B X) (hy : Site μ W j B Y)
    (hu : ∀ r, Site μ W r D (U r)) (hz : ∀ r, Site μ W r D (Z r)) (c d : ℝ) :
    mass μ (μ[X * rowSum c U * (Y * rowSum d Z) | others W i]) ≤
      6 * B ^ 4 * D ^ 2 * (mass μ (rowSum c U) + mass μ (rowSum d Z)) := by
  rw [mass_congr_ae (project_pair h hne hx hy hu hz c d)]
  let a := ∫ w, X w * U i w ∂μ
  let b := ∫ w, X w * Z i w ∂μ
  let e := ∫ w, X w * U i w * Z i w ∂μ
  have ta := (rest_top h hz d i).const_smul a
  have tb := (rest_top h hu c i).const_smul b
  have te : MemLp (fun _ : Ω ↦ e) ∞ μ := memLp_const e
  have ha := mass_add_bound (ta.mono_exponent le_top) (tb.mono_exponent le_top)
  have hb := mass_add_bound ((ta.add tb).mono_exponent le_top) (te.mono_exponent le_top)
  have h₁ := scaled_rest_bound h hx hu hz d
  have h₂ := scaled_rest_bound h hx hz hu c
  have h₃ := triple_bound h hx hu hz c
  refine (mass_cap (hy.top h) ((ta.add tb).add te) hy.bound).trans ?_
  rw [show 6 * B ^ 4 * D ^ 2 = B ^ 2 * (6 * B ^ 2 * D ^ 2) by ring, mul_assoc (B^2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simp only [a, b, e] at ha hb
  linarith only [ha, hb, h₁, h₂, h₃, mul_nonneg (mul_nonneg (sq_nonneg B) (sq_nonneg D))
    (mass_pos μ (rowSum d Z))]

omit [DecidableEq ι] in
theorem pair_mass (h : Sample μ W) (hx : Site μ W i B X) (hy : Site μ W j B Y)
    (hu : ∀ r, Site μ W r D (U r)) (hz : ∀ r, Site μ W r D (Z r)) (c d : ℝ) :
    mass μ (X * rowSum c U * (Y * rowSum d Z)) ≤
      B ^ 4 * (mass μ (rowSum c U ^ 2) + mass μ (rowSum d Z ^ 2)) := by
  have tu := row_top h hu c
  have tz := row_top h hz d
  have tp : MemLp (rowSum c U * rowSum d Z) ∞ μ := tu.mul tz
  have ti := ((top_sq tu).mono_exponent (by simp : (2 : ℝ≥0∞) ≤ ∞)).integrable_sq
  have tj := ((top_sq tz).mono_exponent (by simp : (2 : ℝ≥0∞) ≤ ∞)).integrable_sq
  rw [show X * rowSum c U * (Y * rowSum d Z) = X * (Y * (rowSum c U * rowSum d Z)) by ring,
    show B ^ 4 = B ^ 2 * B ^ 2 by ring, mul_assoc]
  refine (mass_cap (hx.top h) ((hy.top h).mul tp) hx.bound).trans
    (mul_le_mul_of_nonneg_left ((mass_cap (hy.top h) tp hy.bound).trans
      (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))) (sq_nonneg _))
  unfold mass
  rw [← integral_add ti tj]
  apply integral_mono (tp.mono_exponent (by simp : (2 : ℝ≥0∞) ≤ ∞)).integrable_sq (ti.add tj)
  intro w
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
  nlinarith only [sq_nonneg (rowSum c U w ^ 2 - rowSum d Z w ^ 2),
    sq_nonneg (rowSum c U w * rowSum d Z w)]

end ELU.FiniteOrder
