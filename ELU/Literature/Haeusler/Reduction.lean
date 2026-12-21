/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Literature.Haeusler.Stopping
public import ELU.Probability.FourthMomentTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reduction to a deterministic upper bound on predictable variation -/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
namespace ELU

/-- Remaining approximation problem. The deterministic target v can exceed
the sum of second moments, including when the stopped row is zero. -/
def HaeuslerBounded (Ω : Type*) [MeasurableSpace Ω] (C : ℝ) : Prop :=
  ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) (_ : 0 < n)
    (X : Fin n → Ω → ℝ) (F : Fin n → MeasurableSpace Ω),
    (∀ i, Measurable (X i)) → PriorHistory X F → (∀ i, MemLp (X i ^ 2) 2 μ) →
    (∀ i, μ[X i | F i] =ᵐ[μ] fun _ ↦ 0) →
    ∀ v : ℝ, 0 < v → (∀ᵐ w ∂μ, predictableTotal μ X F w ≤ v) → ∀ x : ℝ,
    |cdf (μ.map (fun w ↦ (∑ i, X i w) / Real.sqrt v)) x - cdf (gaussianReal 0 1) x| ^ 5 ≤
      C * (incrementFourth μ X + ∫ w, (v - predictableTotal μ X F w) ^ 2 ∂μ) / v ^ 2

/-- Stopping and smoothing preserve the exponent and uniformity in the law
and row length. No lower bound on the retained variance is needed. -/
theorem haeusler_of_bounded {Ω : Type*} [MeasurableSpace Ω] {C : ℝ} (hc : 0 ≤ C)
    (hb : HaeuslerBounded Ω C) : HaeuslerFourth Ω (3 ^ 5 * (2 * C + 366)) := by
  intro μ hμ n hn X hm h4 hz hv x
  let F := incrementPast X
  let v := incrementVariance μ X
  let U := varianceCrossed μ X F v
  let R := fun i ↦ ((U i)ᶜ).indicator (X i)
  let Y := fun i ↦ (U i).indicator (X i)
  let S := fun (Z : Fin n → Ω → ℝ) w ↦ (∑ i, Z i w) / Real.sqrt v
  have h := incrementPast_history hm
  have hu : ∀ i, MeasurableSet[F i] (U i) := varianceCrossed_measurable h v
  obtain ⟨rm,rh,r4,rz,rB,_⟩ := predictable_mask hm h h4 hz (fun i ↦ MeasurableSet.compl (hu i))
  obtain ⟨ym,_,y4,_,_,_⟩ := predictable_mask hm h h4 hz hu
  obtain ⟨ht,hg,he⟩ := haeusler_stopping hm h h4 hz
  let B := incrementFourth μ X
  let A := predictableEnergy μ X F
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB : 0 ≤ B := sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hs : (fun w ↦ ((S X w - S R w) ^ 2) ^ 2) =
      fun w ↦ ((∑ i, Y i w) ^ 2) ^ 2 / v ^ 2 := by
    funext w
    have hd : (∑ i, X i w) - (∑ i, R i w) = ∑ i, Y i w := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      by_cases e : w ∈ U i <;> simp [Y,R,e]
    unfold S
    rw [← sub_div,hd,div_pow,Real.sq_sqrt hv.le,div_pow]
  have hi : Integrable (fun w ↦ ((S X w - S R w) ^ 2) ^ 2) μ := by
    rw [hs]
    exact (sum_square_lp ym y4 univ).integrable_sq.div_const _
  have mx : Measurable (S X) := (Finset.measurable_sum _ fun i _ ↦ hm i).div_const _
  have mr : Measurable (S R) := (Finset.measurable_sum _ fun i _ ↦ rm i).div_const _
  rw [mul_assoc,mul_div_assoc]
  refine gaussian_transfer_fourth mx mr hi ?_ ?_ x
  · rw [hs,integral_div]
    refine div_le_div_of_nonneg_right (he.trans ?_) (sq_nonneg _)
    change 224 * A + 366 * B ≤ (2 * C + 366) * (B + A)
    nlinarith only [hA,mul_nonneg hc (add_nonneg hB hA)]
  · intro t
    refine (hb μ n hn R F rm rh r4 rz v hv ht t).trans ?_
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have H : incrementFourth μ R + (∫ w, (v - predictableTotal μ R F w) ^ 2 ∂μ) ≤
        2 * (B + A) := by
      exact (add_le_add rB hg).trans (by change B + (A + B) ≤ _; linarith)
    exact (mul_le_mul_of_nonneg_left H hc).trans (by
      change C * (2 * (B + A)) ≤ (2 * C + 366) * (B + A)
      nlinarith only [hA,hB])

end ELU
