/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.Covariance.IndependentGramProjection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Projection error at the normalized row operator scale
-/

@[expose] public section
open Matrix MeasureTheory ProbabilityTheory Finset
namespace ELU

variable {Ω E I J : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [Fintype I]
  [Fintype J] {μ : Measure Ω} {X : Ω → J → I → ℝ} {Y : Ω → E}
  {A : Matrix I I ℝ} {B : Matrix J J ℝ} {P : E → Matrix I I ℝ} {W U r : ℝ}

/-- The square of the trace is at most the dimension times the
squared Frobenius norm, without any symmetry hypothesis. -/
theorem trace_sq_le_card_mul (B : Matrix J J ℝ) :
    B.trace ^ 2 ≤ Fintype.card J * ∑ i, ∑ j, B i j ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : J ↦ (1 : ℝ)) (fun i ↦ B i i)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact sum_le_sum fun i _ ↦ single_le_sum (f := fun j ↦ B i j ^ 2)
    (fun _ _ ↦ sq_nonneg _) (mem_univ i)

theorem gramProjection_rate_bound {n d F T : ℝ}
    (hn : 0 < n) (hd : 1 ≤ d) (hw : 0 ≤ W) (hu : 0 ≤ U) (hr : 0 ≤ r)
    (hf : F ≤ d * U) (ht : T ^ 2 ≤ d * F) :
    9 * ((F * n * (n * W) + (T ^ 2 + F) * (n * W) ^ 2) * r) / (d ^ 2 * n ^ 2) ≤
      9 * r * U * (W / d + 2 * W ^ 2) := by
  have hd' : 0 < d := zero_lt_one.trans_le hd
  have ht' : T ^ 2 + F ≤ 2 * (d ^ 2 * U) := by
    have hh : d * U ≤ d * (d * U) := le_mul_of_one_le_left (by positivity) hd
    linarith only [ht.trans (mul_le_mul_of_nonneg_left hf hd'.le), hf, hh]
  calc
    _ ≤ 9 * ((d * U * n * (n * W) + (2 * (d ^ 2 * U)) * (n * W) ^ 2) * r) /
          (d ^ 2 * n ^ 2) := by gcongr
    _ = _ := by field_simp

/-- For a unit diagonal row covariance, take W to be an operator bound
divided by the row count, and U a bound on the mean squared eigenvalue
of the column covariance. -/
theorem GaussianArray.empiricalMSE_projection_rate [DecidableEq I] [Nonempty I] [Nonempty J]
    (h : GaussianArray μ X A B) (hy : AEMeasurable Y μ) (hi : IndepFun Y X μ)
    (hp : ∀ i j, Measurable (fun y ↦ P y i j))
    (ha : EuclideanBound A (Fintype.card I * W)) (hw : 0 ≤ W)
    (ht : ∀ i, A i i = 1) (hu : 0 ≤ U) (hb : (∑ i, ∑ j, B i j ^ 2) ≤ Fintype.card J * U)
    (hr : 0 ≤ r) (hd : ∀ᵐ y ∂μ.map Y, EuclideanBound (1 - P y) 1 ∧
      (∑ i, ∑ j, ((1 : Matrix I I ℝ) - P y) i j ^ 2) ≤ r) :
    Integrable (fun ω ↦ empiricalMSE (meanRowGram (mixRows (P (Y ω)) (X ω)))
      (meanRowGram (X ω))) μ ∧
    (∫ ω, empiricalMSE (meanRowGram (mixRows (P (Y ω)) (X ω))) (meanRowGram (X ω)) ∂μ) ≤
      9 * r * U * (W / Fintype.card J + 2 * W ^ 2) := by
  have he : A.trace = Fintype.card I := by simp [Matrix.trace, ht]
  obtain ⟨hg, hle⟩ := h.empiricalMSE_projection hy hi hp ha (by positivity)
    (by rw [he]; positivity) hd
  rw [he] at hle
  have hn : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  have hj : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos (α := J)
  exact ⟨hg, hle.trans (gramProjection_rate_bound hn hj hw hu hr hb (trace_sq_le_card_mul B))⟩

end ELU
