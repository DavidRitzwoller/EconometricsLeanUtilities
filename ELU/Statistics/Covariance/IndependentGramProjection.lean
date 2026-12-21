/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.GramMatrices.GramProjection
public import ELU.Probability.Moments.IndependentNonnegative
public import ELU.Statistics.EmpiricalDistributions.EmpiricalComparison
import Mathlib.Tactic.Ring

/-!
# Squared error for Gaussian Gram scores under an independent projection
-/

@[expose] public section
open Matrix MeasureTheory ProbabilityTheory Finset
namespace ELU

variable {Ω E I J : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [Fintype I]
  [Fintype J] {μ : Measure Ω} {X : Ω → J → I → ℝ} {Y : Ω → E}
  {A : Matrix I I ℝ} {B : Matrix J J ℝ} {P : E → Matrix I I ℝ} {R r : ℝ}

omit [Fintype I] in
/-- Row inner products averaged over all columns. -/
noncomputable def meanRowGram (z : J → I → ℝ) (p : I × I) :=
  rowGram z p.1 p.2 / Fintype.card J

theorem empiricalMSE_meanRowGram (L : Matrix I I ℝ) (z : J → I → ℝ) :
    empiricalMSE (meanRowGram (mixRows L z)) (meanRowGram z) =
      gramProjectionError L z / ((Fintype.card J : ℝ) ^ 2 * (Fintype.card I : ℝ) ^ 2) := by
  simp only [empiricalMSE, meanRowGram, Fintype.sum_prod_type, Fintype.card_prod,
    Nat.cast_mul, ← sub_div, div_pow, ← sum_div, gramProjectionError]
  ring

theorem measurable_gramProjectionError (hp : ∀ i j, Measurable (fun y ↦ P y i j)) :
    Measurable (fun z : E × (J → I → ℝ) ↦ gramProjectionError (P z.1) z.2) := by
  unfold gramProjectionError rowGram mixRows
  fun_prop

/-- Average the fixed-projection estimate over the independent input,
and divide by the squared numbers of columns and rows. -/
theorem GaussianArray.empiricalMSE_projection [DecidableEq I] (h : GaussianArray μ X A B)
    (hy : AEMeasurable Y μ) (hi : IndepFun Y X μ)
    (hp : ∀ i j, Measurable (fun y ↦ P y i j))
    (ha : EuclideanBound A R) (hr : 0 ≤ R) (ht : 0 ≤ A.trace)
    (hd : ∀ᵐ y ∂μ.map Y, EuclideanBound (1 - P y) 1 ∧
      (∑ i, ∑ j, ((1 : Matrix I I ℝ) - P y) i j ^ 2) ≤ r) :
    Integrable (fun ω ↦ empiricalMSE (meanRowGram (mixRows (P (Y ω)) (X ω)))
      (meanRowGram (X ω))) μ ∧
    (∫ ω, empiricalMSE (meanRowGram (mixRows (P (Y ω)) (X ω))) (meanRowGram (X ω)) ∂μ) ≤
      9 * (((∑ a, ∑ b, B a b ^ 2) * A.trace * R +
      (B.trace ^ 2 + ∑ a, ∑ b, B a b ^ 2) * R ^ 2) * r) /
        ((Fintype.card J : ℝ) ^ 2 * (Fintype.card I : ℝ) ^ 2) := by
  have := h.joint.isProbabilityMeasure
  have hs := indep_nonneg_integral_le (K := 9 * (((∑ a, ∑ b, B a b ^ 2) * A.trace * R +
      (B.trace ^ 2 + ∑ a, ∑ b, B a b ^ 2) * R ^ 2) * r)) hy h.joint.aemeasurable hi
    (measurable_gramProjectionError hp) (fun _ ↦ gramProjectionError_nonneg _ _)
    (hd.mono fun y hh ↦ ⟨h.integrable_gramProjectionError (P y),
      h.integral_gramProjectionError_le (P := P y) (r := r) ha hr ht hh.1 hh.2⟩)
  simp_rw [empiricalMSE_meanRowGram]
  rw [integral_div]
  exact ⟨hs.1.div_const _, div_le_div_of_nonneg_right hs.2 (by positivity)⟩

end ELU
