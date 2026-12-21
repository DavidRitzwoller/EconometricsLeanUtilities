/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.FirstOrder.PairBounds
public import ELU.Probability.FirstOrder.Weighted
public import Mathlib.Probability.ConditionalExpectation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Variance of a first-order weighted quadratic form

The baseline appears through its fourth powers. All other costs multiply the second-moment
energy, so that a zero row contributes zero even with loose uniform bounds.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology ENNReal
namespace ELU.FiniteOrder

variable {Ω E ι : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ι → Ω → E}
    {X Y : Ω → ℝ} {i j : ι} {B D T : ℝ} {U Z : ι → Ω → ℝ}

theorem first_order_collect_cost {m D T A H B : ℝ} (hm : 1 ≤ m) (ha : 0 ≤ A)
    (hh : 0 ≤ H) :
    128 * m * (B ^ 4 * (8 * (A + (17 * T + 16 * D ^ 2) * H))) +
        64 * m ^ 2 * (6 * B ^ 4 * D ^ 2 * H) ≤
      17408 * B ^ 4 * (m * A + (m * T + m ^ 2 * D ^ 2) * H) := by
  have hm' : 0 ≤ m := zero_le_one.trans hm
  have he := mul_le_mul_of_nonneg_right (show m ≤ m^2 by nlinarith)
    (show 0 ≤ B^4 * D^2 * H by positivity)
  linarith only [he, show 0 ≤ B^4 * m * A by positivity,
    show 0 ≤ B^4 * m^2 * D^2 * H by positivity]

omit [DecidableEq ι] in
/-- First-order variance inequality for a symmetric hollow matrix. The centered additive
part of each row has variance at most `T`. The coordinate contributions are bounded by
`D`, and the centered scores are bounded by `B`. No independence of a score from its
own row or from the other rows is assumed. -/
theorem first_order_variance (h : Sample μ W) {K : ι → ι → ℝ} {m : ℝ}
    (hk : Weights K m) (hm : 1 ≤ m) {V : ι → Ω → ℝ}
    (hv : ∀ i, Site μ W i B (V i)) (c : ι → ℝ) {A : ι → ι → Ω → ℝ}
    (hu : ∀ i r, Site μ W r D (A i r))
    (ht' : ∀ i, mass μ (∑ r, A i r) ≤ T) :
    let f := fun i ↦ rowSum (c i) (A i)
    let g := fun i ↦ V i * f i
    Var[form K g g; μ] ≤
      17408 * B ^ 4 * (m * (∑ i, c i ^ 4) + (m * T + m ^ 2 * D ^ 2) * energy μ f) := by
  classical
  intro f g
  let p := fun i ↦ B^4 * mass μ (f i ^ 2)
  let q := fun i ↦ 6 * B^4 * D^2 * mass μ (f i)
  have hp i : 0 ≤ p i := mul_nonneg (by positivity) (mass_pos _ _)
  have hq i : 0 ≤ q i := mul_nonneg (by positivity) (mass_pos _ _)
  have ha i j (_ : i ≠ j) : mass μ (g i * g j) ≤ p i + p j := by
    unfold p
    rw [← mul_add]
    exact pair_mass h (hv i) (hv j) (hu i) (hu j) _ _
  have hb i j (e : i ≠ j) : mass μ (μ[g i * g j | others W i]) ≤ q i + q j := by
    unfold q
    rw [← mul_add]
    exact projection_bound h e (hv i) (hv j) (hu i) (hu j) _ _
  have hf i j : LocalSum μ W 4 (g i * g j) :=
    product_local h (hv i) (hv j) (hu i) (hu j) _ _
  have he := weighted_variance h hk hf (fun i j ↦ mul_comm _ _)
    (fun i j e ↦ pair_constant h e (hv i) (hv j) (hu i) (hu j) (c i) (c j)) p q hp hq ha hb
  have h₁ : (∑ i, p i) ≤ B ^ 4 *
      (8 * ((∑ i, c i ^ 4) + (17 * T + 16 * D ^ 2) * energy μ f)) := by
    unfold p energy
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hs := sum_le_sum (s := univ) fun i _ ↦ row_fourth h (hu i) (c i) (ht' i)
    rw [← mul_sum, sum_add_distrib, ← mul_sum] at hs
    exact hs
  have eq : form K g g = ∑ i, ∑ j, K i j • (g i * g j) := by
    ext w
    simp only [form, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, mul_assoc]
  rw [eq]
  refine he.trans ?_
  unfold q
  rw [← mul_sum _ _ (6 * B ^ 4 * D ^ 2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity)) le_rfl).trans
    (first_order_collect_cost hm (sum_nonneg fun _ _ ↦ by positivity)
      (sum_nonneg fun _ _ ↦ mass_pos _ _))

end ELU.FiniteOrder
