/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Asymptotics.ModerateDeviations.CubicCgf
public import ELU.Asymptotics.ModerateDeviations.ScaledCgf
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Scaled cumulants in the moderate deviation range

A uniform cubic error multiplied by a vanishing coefficient gives the
quadratic limit whenever the deviation level times that coefficient
tends to zero.
-/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Real
open scoped Topology
namespace ELU

variable {T : Type*} {Ω : T → Type*} [∀ i, MeasurableSpace (Ω i)]
    {l : Filter T} {μ : (i : T) → Measure (Ω i)} {S : (i : T) → Ω i → ℝ}
    {a u : T → ℝ} {r C : ℝ}

/-- At a fixed slope, rescale the local error by the square of the
deviation level. -/
theorem moderate_cgf_bound {E : Type*} [MeasurableSpace E] {ν : Measure E}
    {X : E → ℝ} {b y t : ℝ} (hy : 0 < y)
    (h : Integrable (fun ω ↦ exp (y * t * X ω)) ν ∧
      |cgf X ν (y * t) - (y * t) ^ 2 / 2| ≤ C * |y * t| ^ 3 * b) :
    Integrable (fun ω ↦ exp (y ^ 2 * t * (X ω / y))) ν ∧
      |cgf (fun ω ↦ X ω / y) ν (y ^ 2 * t) / y ^ 2 - t ^ 2 / 2| ≤
        C * |t| ^ 3 * (y * b) := by
  have he (ω : E) : y ^ 2 * t * (X ω / y) = y * t * X ω := by field_simp
  have hc : cgf (fun ω ↦ X ω / y) ν (y ^ 2 * t) = cgf X ν (y * t) := by
    simp only [cgf, mgf, he]
  simp only [he, hc]
  refine ⟨h.1, ?_⟩
  have hs : cgf X ν (y * t) / y ^ 2 - t ^ 2 / 2 =
      (cgf X ν (y * t) - (y * t) ^ 2 / 2) / y ^ 2 := by field_simp
  rw [hs, abs_div, abs_of_pos (sq_pos_of_pos hy), div_le_iff₀ (sq_pos_of_pos hy)]
  refine h.2.trans (le_of_eq ?_)
  rw [abs_mul, abs_of_pos hy]
  ring

/-- From a uniform local expansion to the quadratic limiting cumulant. -/
theorem scaledCgf_of_cubic (hr : 0 < r) (hu : Tendsto u l atTop)
    (ha : Tendsto (fun i ↦ u i * a i) l (𝓝 0))
    (h : ∀ᶠ i in l, ∀ t : ℝ, a i * |t| ≤ r →
      Integrable (fun ω ↦ exp (t * S i ω)) (μ i) ∧
      |cgf (S i) (μ i) t - t ^ 2 / 2| ≤ C * |t| ^ 3 * a i) :
    ScaledCgf l μ (fun i ω ↦ S i ω / u i) (fun i ↦ u i ^ 2) (fun t ↦ t ^ 2 / 2) := by
  have hb (t : ℝ) : ∀ᶠ i in l,
      Integrable (fun ω ↦ exp (u i ^ 2 * t * (S i ω / u i))) (μ i) ∧
        |cgf (fun ω ↦ S i ω / u i) (μ i) (u i ^ 2 * t) / u i ^ 2 - t ^ 2 / 2| ≤
          C * |t| ^ 3 * (u i * a i) := by
    have ht : Tendsto (fun i ↦ u i * a i * |t|) l (𝓝 0) := by
      simpa only [zero_mul] using ha.mul_const |t|
    filter_upwards [h, hu.eventually (eventually_gt_atTop 0), ht.eventually (gt_mem_nhds hr)]
      with i hi hiu hit
    apply moderate_cgf_bound hiu
    apply hi
    rw [abs_mul, abs_of_pos hiu, ← mul_assoc, mul_comm (a i)]
    exact hit.le
  refine ⟨(tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hu,
    fun t ↦ (hb t).mono fun _ hi ↦ hi.1, ?_⟩
  intro t
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ((hb t).mono fun _ hi ↦ hi.2)
    (by simpa only [mul_zero] using ha.const_mul (C * |t| ^ 3))

/-- Independent summands may have different distributions and belong to
different spaces in different rows. -/
theorem scaledCgf_weighted {J : T → Type*} [∀ i, Fintype (J i)]
    {Z : (i : T) → J i → Ω i → ℝ} {w : (i : T) → J i → ℝ}
    (hr : 0 < r) (hc : 0 ≤ C) (hu : Tendsto u l atTop)
    (ha : Tendsto (fun i ↦ u i * a i) l (𝓝 0))
    (h : ∀ᶠ i in l, iIndepFun (Z i) (μ i) ∧
      (∀ j, AEMeasurable (Z i j) (μ i)) ∧ (∀ j, CubicCgf (μ i) (Z i j) r C) ∧
      (∑ j, w i j ^ 2) = 1 ∧ ∀ j, |w i j| ≤ a i) :
    ScaledCgf l μ (fun i ω ↦ (∑ j, w i j * Z i j ω) / u i)
      (fun i ↦ u i ^ 2) (fun t ↦ t ^ 2 / 2) := by
  refine scaledCgf_of_cubic (S := fun i ω ↦ ∑ j, w i j * Z i j ω) (C := C) hr hu ha ?_
  filter_upwards [h] with i hi t ht
  obtain ⟨hind, hm, hexp, hw, hmax⟩ := hi
  exact cubicCgf_weighted hind hm hc hexp _ hw hmax ht

end ELU
