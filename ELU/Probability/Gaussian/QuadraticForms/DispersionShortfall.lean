/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.Decision.WeightedRMS
public import ELU.Statistics.Regression.SampleMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Shortfall of the empirical variance

Use the first two raw empirical moments around a common center.
The bound is in expectation, including when the population variance
is zero. Dependence enters through the two variance bounds.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset
namespace ELU
variable {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Empirical variance with denominator equal to the sample size. -/
noncomputable def sampleSpread (x : Fin m → ℝ) : ℝ :=
  sampleMean fun i ↦ center x i ^ 2

theorem sampleSpread_nonneg (x : Fin m → ℝ) : 0 ≤ sampleSpread x :=
  div_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)

theorem integral_sampleMean {X : Ω → Fin m → ℝ}
    (hx : ∀ i, Integrable (fun ω ↦ X ω i) μ) :
    (∫ ω, sampleMean (X ω) ∂μ) = sampleMean (fun i ↦ ∫ ω, X ω i ∂μ) := by
  unfold sampleMean
  rw [integral_div, integral_finsetSum _ (fun i _ ↦ hx i)]

theorem sampleSpread_integrable {X : Ω → Fin m → ℝ}
    (hx : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) :
    Integrable (fun ω ↦ sampleSpread (X ω)) μ := by
  unfold sampleSpread sampleMean
  exact (integrable_finsetSum _ fun i _ ↦
    (memLp_center (X := fun j ω ↦ X ω j) hx i).integrable_sq).div_const _

/-- Pointwise control, with no division by zero in the proof. -/
theorem sampleSpread_shortfall (hm : 0 < m) (x : Fin m → ℝ) (a : ℝ)
    {v : ℝ} (hv : 0 < v) :
    max 0 (v / 2 - sampleSpread x) ≤
      (sampleMean x - a) ^ 2 + (sampleMean (fun j ↦ (x j - a) ^ 2) - v) ^ 2 / v := by
  refine max_le (by positivity) ?_
  rw [sampleMean_sq_sub hm, ← neg_sub (sampleMean x), neg_sq]
  unfold sampleSpread
  rw [← sub_le_iff_le_add', le_div_iff₀ hv]
  nlinarith only [sq_nonneg ((a - sampleMean x) ^ 2 +
    sampleMean (fun i ↦ center x i ^ 2) - v / 2), sq_nonneg v]

variable [IsProbabilityMeasure μ]

/-- A mean squared error and a variance shortfall controlled by
variance bounds for the first and second empirical moments. -/
theorem expected_sampleSpread_shortfall (hm : 0 < m) {X : Ω → Fin m → ℝ}
    (hx : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) {a v K L : ℝ} (hv : 0 ≤ v)
    (h1 : ∀ i, (∫ ω, X ω i ∂μ) = a)
    (h2 : ∀ i, (∫ ω, (X ω i - a) ^ 2 ∂μ) = v)
    (hs : ∀ i, MemLp (fun ω ↦ (X ω i - a) ^ 2) 2 μ)
    (hp : Var[fun ω ↦ sampleMean (X ω); μ] ≤ K * v)
    (hq : Var[fun ω ↦ sampleMean (fun j ↦ (X ω j - a) ^ 2); μ] ≤ L * v ^ 2) :
    (∫ ω, (sampleMean (X ω) - a) ^ 2 ∂μ) ≤ K * v ∧
    (∫ ω, max 0 (v / 2 - sampleSpread (X ω)) ∂μ) ≤ (K + L) * v := by
  have hu := memLp_sampleMean (X := fun j ω ↦ X ω j) hx
  have hw := memLp_sampleMean (X := fun j ω ↦ (X ω j - a) ^ 2) hs
  rw [variance_eq_integral hu.aemeasurable, integral_sampleMean
    (X := X) (fun i ↦ (hx i).integrable one_le_two), funext h1, sampleMean_const hm] at hp
  rw [variance_eq_integral hw.aemeasurable, integral_sampleMean
    (X := fun ω j ↦ (X ω j - a) ^ 2) (fun i ↦ (hs i).integrable one_le_two),
    funext h2, sampleMean_const hm] at hq
  refine ⟨hp, ?_⟩
  rcases hv.eq_or_lt with he | ht
  · subst v
    simp [sampleSpread_nonneg]
  have hi := (hu.sub (memLp_const a)).integrable_sq
  have hj := (hw.sub (memLp_const v)).integrable_sq.div_const v
  have hl : Integrable (fun ω ↦ max 0 (v / 2 - sampleSpread (X ω))) μ :=
    (integrable_const (0 : ℝ)).sup
      ((integrable_const (v / 2)).sub (sampleSpread_integrable hx))
  refine (integral_mono hl (hi.add hj) (fun ω ↦ sampleSpread_shortfall hm (X ω) a ht)).trans ?_
  refine (integral_add hi hj).le.trans ?_
  rw [integral_div, add_mul]
  exact add_le_add hp ((div_le_div_of_nonneg_right hq hv).trans_eq (by field_simp))

end ELU
