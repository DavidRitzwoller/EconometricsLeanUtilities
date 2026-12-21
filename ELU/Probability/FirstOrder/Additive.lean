/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.FirstOrder.ArrayVariance
public import Mathlib.Probability.ConditionalExpectation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Centered coordinate contributions

A first-order row is a constant plus a sum of centered single-coordinate variables.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology ENNReal
namespace ELU.FiniteOrder

variable {Ω E ι : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ι → Ω → E}
    {X Y : Ω → ℝ} {i j : ι} {B D T : ℝ} {U Z : ι → Ω → ℝ}

/-- A centered bounded function of one observation. -/
structure Site (μ : Measure Ω) (W : ι → Ω → E) (i : ι) (D : ℝ) (X : Ω → ℝ) : Prop where
  meas : Measurable[info W {i}] X
  zero : ∫ w, X w ∂μ = 0
  bound : ∀ᵐ w ∂μ, |X w| ≤ D

/-- Additive row with baseline `c`. -/
noncomputable def rowSum (c : ℝ) (U : ι → Ω → ℝ) : Ω → ℝ :=
  (fun _ ↦ c) + ∑ r, U r

/-- The part of the row that omits coordinate `i`. -/
noncomputable def rest (c : ℝ) (U : ι → Ω → ℝ) (i : ι) : Ω → ℝ :=
  (fun _ ↦ c) + ∑ r ∈ univ.erase i, U r

omit [IsProbabilityMeasure μ] in
theorem mass_pos (μ : Measure Ω) (X : Ω → ℝ) : 0 ≤ mass μ X :=
  integral_nonneg fun _ ↦ sq_nonneg _

theorem mean_sq_le_mass (hx : MemLp X 2 μ) : (∫ w, X w ∂μ) ^ 2 ≤ mass μ X := by
  exact sub_nonneg.mp ((variance_eq_sub hx) ▸ (variance_nonneg X μ))

omit [DecidableEq ι] [Fintype ι] in
theorem Site.top (hx : Site μ W i D X) (h : Sample μ W) : MemLp X ∞ μ :=
  MemLp.of_bound (hx.meas.mono (h.le _) le_rfl).aestronglyMeasurable D
    (by simpa only [Real.norm_eq_abs] using hx.bound)

omit [IsProbabilityMeasure μ] in
theorem Site.away (hx : Site μ W i D X) (hne : i ≠ j) :
    Measurable[others W j] X :=
  hx.meas.mono (info_others (by simpa using Ne.symm hne)) le_rfl

omit [DecidableEq ι] in
theorem row_top (h : Sample μ W) (hu : ∀ r, Site μ W r D (U r)) (c : ℝ) :
    MemLp (rowSum c U) ∞ μ :=
  (memLp_const c).add (memLp_finsetSum' _ fun r _ ↦ (hu r).top h)

theorem rest_top (h : Sample μ W) (hu : ∀ r, Site μ W r D (U r)) (c : ℝ) (i : ι) :
    MemLp (rest c U i) ∞ μ :=
  (memLp_const c).add (memLp_finsetSum' _ fun r _ ↦ (hu r).top h)

omit [IsProbabilityMeasure μ] in
theorem rest_meas (hu : ∀ r, Site μ W r D (U r)) (c : ℝ) (i : ι) :
    Measurable[others W i] (rest c U i) := by
  unfold rest
  apply Measurable.add measurable_const
  simp only [show (∑ r ∈ univ.erase i, U r) = fun w ↦ ∑ r ∈ univ.erase i, U r w from
    funext fun _ ↦ Finset.sum_apply _ _ _]
  exact Finset.measurable_sum _ fun r hr ↦ (hu r).away (mem_erase.mp hr).1

omit mΩ in
theorem row_split (c : ℝ) (U : ι → Ω → ℝ) (i : ι) :
    rowSum c U = U i + rest c U i := by
  unfold rowSum rest
  rw [add_left_comm, add_sum_erase _ _ (mem_univ i)]

theorem project_mul (h : Sample μ W) (mx : Measurable[info W {i}] X)
    (my : Measurable[others W i] Y) (hx : MemLp X ∞ μ) (hy : MemLp Y ∞ μ) :
    μ[X * Y | others W i] =ᵐ[μ] (∫ w, X w ∂μ) • Y := by
  have e := condExp_indep_eq (h.le {i}) (h.le (univ.erase i)) mx.stronglyMeasurable
    (h.indep.indepFun_finset {i} (univ.erase i) (by simp) h.meas)
  exact (condExp_mul_of_stronglyMeasurable_right my.stronglyMeasurable
    ((hx.mul (r := ∞) hy).integrable le_top) (hx.integrable le_top)).trans
      (e.mul (EventuallyEq.rfl : Y =ᵐ[μ] Y))

theorem factor_mul (h : Sample μ W) (mx : Measurable[info W {i}] X)
    (my : Measurable[others W i] Y) (hx : MemLp X ∞ μ) (hy : MemLp Y ∞ μ) :
    ∫ w, X w * Y w ∂μ = (∫ w, X w ∂μ) * ∫ w, Y w ∂μ := by
  change ∫ w, (X * Y) w ∂μ = _
  rw [← integral_condExp (h.le (univ.erase i)), integral_congr_ae (project_mul h mx my hx hy)]
  exact integral_const_mul _ _

omit [DecidableEq ι] in
theorem row_mean (h : Sample μ W) (hu : ∀ r, Site μ W r D (U r)) (c : ℝ) :
    ∫ w, rowSum c U w ∂μ = c := by
  simp only [rowSum, Pi.add_apply, Finset.sum_apply]
  have hi r (_ : r ∈ univ) := ((hu r).top h).integrable le_top
  rw [integral_add (integrable_const _) (integrable_finsetSum _ hi), integral_finsetSum _ hi]
  simp [(hu _).zero]

theorem mass_split (h : Sample μ W) (hx : Site μ W i D X)
    (my : Measurable[others W i] Y) (hy : MemLp Y ∞ μ) :
    mass μ (X + Y) = mass μ X + mass μ Y := by
  have tx := hx.top h
  have he := factor_mul h hx.meas my tx hy
  rw [hx.zero, zero_mul] at he
  have hi := (tx.mul (r := ∞) hy).integrable le_top
  have hxx := (tx.mono_exponent (by simp : (2 : ℝ≥0∞) ≤ ∞)).integrable_sq
  have hyy := (hy.mono_exponent (by simp : (2 : ℝ≥0∞) ≤ ∞)).integrable_sq
  unfold mass
  simp only [Pi.add_apply, show ∀ a b : ℝ, (a + b)^2 = a^2 + b^2 + 2 * (a*b) from
    fun a b ↦ by ring]
  have ha : Integrable (fun w ↦ X w ^ 2 + Y w ^ 2) μ := hxx.add hyy
  have hb : Integrable (fun w ↦ 2 * (X w * Y w)) μ := hi.const_mul 2
  rw [integral_add ha hb, integral_add hxx hyy, integral_const_mul, he, mul_zero, add_zero]

theorem row_mass_split (h : Sample μ W) (hu : ∀ r, Site μ W r D (U r)) (c : ℝ) (i : ι) :
    mass μ (rowSum c U) = mass μ (U i) + mass μ (rest c U i) := by
  rw [row_split c U i, mass_split h (hu i) (rest_meas hu c i) (rest_top h hu c i)]

omit [DecidableEq ι] in
theorem row_mass (h : Sample μ W) (hu : ∀ r, Site μ W r D (U r)) (c : ℝ) :
    mass μ (rowSum c U) = c ^ 2 + mass μ (∑ r, U r) := by
  let G := ∑ r, U r
  have tg : MemLp G ∞ μ := memLp_finsetSum' _ fun r _ ↦ (hu r).top h
  have eg : ∫ w, G w ∂μ = 0 := by
    simpa only [rowSum, show (fun _ : Ω ↦ (0 : ℝ)) = 0 from rfl, zero_add] using
      row_mean h hu 0
  have ha : Integrable (fun w ↦ c^2 + G w^2) μ :=
    (integrable_const _).add (tg.mono_exponent (by simp : (2 : ℝ≥0∞) ≤ ∞)).integrable_sq
  have hb := (tg.integrable le_top).const_mul (2*c)
  change (∫ w, (c + G w)^2 ∂μ) = c^2 + ∫ w, G w^2 ∂μ
  simp only [show ∀ a : ℝ, (c + a)^2 = c^2 + a^2 + 2*c*a from fun a ↦ by ring]
  rw [integral_add ha hb, integral_add (integrable_const _)
    (tg.mono_exponent (by simp : (2 : ℝ≥0∞) ≤ ∞)).integrable_sq, integral_const_mul, eg]
  simp

end ELU.FiniteOrder
