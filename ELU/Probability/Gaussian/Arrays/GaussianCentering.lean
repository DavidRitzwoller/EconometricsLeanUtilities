/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Arrays.GaussianArray
public import ELU.Statistics.Regression.ResidualProjection

/-!
# Empirical centering of Gaussian arrays

A common column mean need not be zero. Subtracting population means
preserves covariance, then empirical centering acts on the row factor.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix
namespace ELU

variable {Ω I J : Type*} [MeasurableSpace Ω] [Finite J] {μ : Measure Ω}

/-- Subtraction of arbitrary coordinate means preserves separable covariance. -/
theorem gaussianArray_sub_mean [Finite I] {X : Ω → J → I → ℝ}
    {A : Matrix I I ℝ} {B : Matrix J J ℝ} (h : HasGaussianLaw X μ) (m : J → I → ℝ)
    (hm : ∀ j i, (∫ ω, X ω j i ∂μ) = m j i)
    (hc : ∀ j l i k, cov[fun ω ↦ X ω j i, fun ω ↦ X ω l k; μ] = A i k * B j l) :
    GaussianArray μ (fun ω j i ↦ X ω j i - m j i) A B := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  have := h.isProbabilityMeasure
  have hi (j : J) (i : I) : Integrable (fun ω ↦ X ω j i) μ :=
    ((h.eval j).eval i).memLp_two.integrable one_le_two
  refine ⟨?_, ?_, ?_⟩
  · change HasGaussianLaw ((fun x ↦ x - m) ∘ X) μ
    refine ⟨by fun_prop, ?_⟩
    have := h.isGaussian_map
    rw [← AEMeasurable.map_map_of_aemeasurable]
    · infer_instance
    all_goals fun_prop
  · intro j i
    rw [integral_sub (hi j i) (integrable_const _), integral_const, probReal_univ,
      one_smul, hm, sub_self]
  · intro j l i k
    rw [covariance_sub_const_left (hi j i), covariance_sub_const_right (hi l k), hc]

variable {n : ℕ}

/-- The centering projection as a square matrix. -/
noncomputable def centeringMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of centerWeight

/-- The empirical covariance factor of centered columns with shared row factor. -/
theorem gaussianArray_center {X : Ω → J → Fin n → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix J J ℝ}
    (h : HasGaussianLaw X μ) (m : J → ℝ)
    (hm : ∀ j i, (∫ ω, X ω j i ∂μ) = m j)
    (hc : ∀ j l i k, cov[fun ω ↦ X ω j i, fun ω ↦ X ω l k; μ] = A i k * B j l) :
    GaussianArray μ (fun ω j ↦ center (X ω j))
      (centeringMatrix n * A * (centeringMatrix n)ᵀ) B := by
  have hg := (gaussianArray_sub_mean h (fun j _ ↦ m j) hm hc).rows (centeringMatrix n)
  have he : (fun ω ↦ mixRows (centeringMatrix n) (fun j i ↦ X ω j i - m j)) =
      (fun ω j ↦ center (X ω j)) := by
    funext ω j i
    change ∑ k, centerWeight i k * (X ω j k - m j) = _
    rw [sum_centerWeight_mul (fun k ↦ X ω j k - m j)]
    simp only [sub_eq_add_neg, center_add_const (Fin.pos i)]
  rwa [he] at hg

/-- The residual projection acts identically after empirical centering. -/
theorem residualWeight_mul_centeringMatrix (x : Fin n → ℝ) (hx : ∑ i, x i = 0) :
    Matrix.of (residualWeight x) * centeringMatrix n = Matrix.of (residualWeight x) := by
  ext i k
  simp only [Matrix.mul_apply, centeringMatrix, Matrix.of_apply, centerWeight, mul_sub,
    mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, ← Finset.sum_mul, sum_residualWeight x hx, zero_mul, sub_zero]

end ELU
