/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Analysis.Series.MatchedSeries
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Ring

/-!
# Exponential series averaged over a finite mixture

One factor has a uniform law and the other an arbitrary finite law.
Their independence factors every coefficient into two moments.
-/

@[expose] public section
open MeasureTheory Real Finset
open scoped BigOperators
namespace ELU

variable {I E : Type*} [Fintype E] [Finite I] [MeasurableSpace I] [MeasurableSingletonClass I]

theorem pmf_exp_series (p : PMF I) (x : I → ℝ) (u : ℝ) :
    HasSum (fun j : ℕ ↦ (∫ i, x i ^ j ∂p.toMeasure) * (u ^ j / j.factorial))
      (∫ i, exp (u * x i) ∂p.toMeasure) := by
  let := Fintype.ofFinite I
  have h (i : I) : HasSum (fun j : ℕ ↦ (p i).toReal * ((u * x i) ^ j / j.factorial))
      ((p i).toReal * exp (u * x i)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (u * x i)).mul_left (p i).toReal
  simp only [PMF.integral_eq_sum, smul_eq_mul]
  convert hasSum_sum (s := univ) (fun i _ ↦ h i) using 1
  funext j
  rw [Finset.sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_pow]
  ring

theorem mixed_exp_series (p : PMF I) (x : I → ℝ) (q : E → ℝ) (t : ℝ) :
    HasSum (fun j : ℕ ↦ t ^ j * (∫ i, x i ^ j ∂p.toMeasure) *
      ((𝔼 e, q e ^ j) / j.factorial))
      (𝔼 e, ∫ i, exp (t * x i * q e) ∂p.toMeasure) := by
  have h (e : E) := pmf_exp_series p x (t * q e)
  simp only [Fintype.expect_eq_sum_div_card, mul_right_comm t (x _) (q _)]
  convert (hasSum_sum (s := univ) (fun e _ ↦ h e)).div_const (Fintype.card E : ℝ) using 1
  funext j
  simp only [Finset.sum_div, Finset.mul_sum]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [mul_pow]
  ring

theorem signed_exp_series (p₀ p₁ : PMF I) (x : I → ℝ) (q : E → ℝ) (t : ℝ) :
    HasSum (fun j : ℕ ↦ t ^ j * signedMoment x p₀.toMeasure p₁.toMeasure j *
      ((𝔼 e, q e ^ j) / j.factorial))
      ((𝔼 e, ∫ i, exp (t * x i * q e) ∂p₁.toMeasure) -
       (𝔼 e, ∫ i, exp (t * x i * q e) ∂p₀.toMeasure)) := by
  simpa only [signedMoment, mul_sub, sub_mul] using
    (mixed_exp_series p₁ x q t).sub (mixed_exp_series p₀ x q t)

end ELU
