/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.QuadraticForms.WickTrace
public import ELU.Probability.Gaussian.Concentration.GaussianInnerProduct
public import ELU.Probability.QuadraticForm
public import ELU.Probability.Moments.AllMoments
import ELU.Probability.Gaussian.Perturbation.Derivatives.DiagonalScore
import Mathlib.Tactic.Ring

/-!
# Quadratic functions of a separable Gaussian array

The row covariance may be singular. A common row covariance factors
out of the covariance between two quadratic forms on distinct columns.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Matrix
namespace ELU

variable {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I]
    {μ : Measure Ω} {X : Ω → I → ℝ} {M : Matrix I I ℝ}

theorem GaussianVector.quadratic_moments (h : GaussianVector μ X M) (A : Matrix I I ℝ) :
    AllMoments μ (fun ω ↦ quadraticValue A (X ω)) := by
  refine allMoments_sum _ fun i _ ↦ allMoments_sum _ fun j _ ↦ ?_
  exact ((allMoments_gaussian (h.joint.eval i)).mul
    (allMoments_gaussian (h.joint.eval j))).const_mul _

theorem GaussianVector.quadratic_mean (h : GaussianVector μ X M) (A : Matrix I I ℝ)
    (hm : ∀ i j, M i j = M j i) :
    (∫ ω, quadraticValue A (X ω) ∂μ) = (A * M).trace := by
  have := h.joint.isProbabilityMeasure
  have hi (i j : I) : Integrable (fun ω ↦ A i j * (X ω i * X ω j)) μ :=
    ((h.product_memLp_two i j).integrable one_le_two).const_mul _
  rw [trace_pair A M hm]
  unfold quadraticValue
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ (fun j _ ↦ hi i j)]
  exact sum_congr rfl fun j _ ↦ by rw [integral_const_mul, h.product_mean]

/-- Covariance of two different quadratic forms. Only B must be symmetric. -/
theorem GaussianArray.quadratic_covariance [Finite J] {Y : Ω → J → I → ℝ}
    {G : Matrix J J ℝ} (h : GaussianArray μ Y M G) (A B : Matrix I I ℝ)
    (hb : ∀ i j, B i j = B j i) (hm : ∀ i j, M i j = M j i) (a b : J) :
    cov[fun ω ↦ quadraticValue A (Y ω a), fun ω ↦ quadraticValue B (Y ω b); μ] =
      G a b ^ 2 * (2 * (A * M * B * M).trace) := by
  let := Fintype.ofFinite J
  have := h.joint.isProbabilityMeasure
  let f := fun (D : Matrix I I ℝ) (u : J) (p : I × I) ω ↦
    D p.1 p.2 * (Y ω u p.1 * Y ω u p.2)
  have hf (D u p) : MemLp (f D u p) 2 μ :=
    (h.vector.product_memLp_two (u,p.1) (u,p.2)).const_mul _
  have he (D u) : (fun ω ↦ quadraticValue D (Y ω u)) = fun ω ↦ ∑ p, f D u p ω := by
    funext ω
    simp only [f, quadraticValue, Fintype.sum_prod_type]
  rw [he A a, he B b, covariance_fun_sum_fun_sum (hf A a) (hf B b), ← wick_trace A B M hb hm]
  simp only [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦
    sum_congr rfl fun l _ ↦ ?_
  unfold f
  rw [covariance_const_mul_left, covariance_const_mul_right]
  have hc := h.vector.product_covariance (a,i) (a,j) (b,k) (b,l)
  simp only [Matrix.of_apply] at hc
  rw [hc]
  ring

theorem GaussianVector.quadratic_variance (h : GaussianVector μ X M) (A : Matrix I I ℝ)
    (ha : ∀ i j, A i j = A j i) (hm : ∀ i j, M i j = M j i) :
    Var[fun ω ↦ quadraticValue A (X ω); μ] = 2 * (A * M * A * M).trace := by
  rw [← covariance_self ((h.quadratic_moments A) 2 (by simp)).aemeasurable]
  simpa using h.single_column.quadratic_covariance A A ha hm () ()

end ELU
