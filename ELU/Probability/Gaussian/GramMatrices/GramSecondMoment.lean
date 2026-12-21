/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.Matrices.RowGram
public import ELU.Probability.Gaussian.Concentration.GaussianInnerProduct
import Mathlib.Tactic.Ring

/-!
# Second moment of the row Gram matrix of a Gaussian array

The two covariance factors can be singular. The inner products are
unnormalized, so the identities also hold for empty index types.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Finset
namespace ELU

variable {Ω I J : Type*} [MeasurableSpace Ω] [Fintype J]
  {μ : Measure Ω} {X : Ω → J → I → ℝ} {A : Matrix I I ℝ} {B : Matrix J J ℝ}

theorem GaussianArray.rowGram_memLp [Finite I] (h : GaussianArray μ X A B) (i k : I) :
    MemLp (fun ω ↦ rowGram (X ω) i k) 2 μ :=
  (h.transpose.innerProduct_moments i k).1

/-- The two Wick pairings that connect distinct inner products. -/
theorem GaussianArray.rowGram_cov [Finite I] (h : GaussianArray μ X A B) (i j k l : I) :
    cov[fun ω ↦ rowGram (X ω) i j, fun ω ↦ rowGram (X ω) k l; μ] =
      (A i k * A j l + A i l * A j k) * ∑ a, ∑ b, B a b ^ 2 := by
  have := h.joint.isProbabilityMeasure
  have hm (i j : I) (a : J) : MemLp (fun ω ↦ X ω a i * X ω a j) 2 μ :=
    h.vector.product_memLp_two (a, i) (a, j)
  unfold rowGram
  rw [covariance_fun_sum_fun_sum (hm i j) (hm k l)]
  simp only [mul_sum]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  refine (h.vector.product_covariance (a, i) (a, j) (b, k) (b, l)).trans ?_
  simp only [Matrix.of_apply]
  ring

theorem GaussianArray.rowGram_product [Finite I] (h : GaussianArray μ X A B) (i k j : I) :
    (∫ ω, rowGram (X ω) i k * rowGram (X ω) k j ∂μ) =
      (∑ a, ∑ b, B a b ^ 2) * A k k * A i j +
      (B.trace ^ 2 + ∑ a, ∑ b, B a b ^ 2) * (A i k * A k j) := by
  have := h.joint.isProbabilityMeasure
  have hc := h.rowGram_cov i k k j
  have hm (i j : I) : (∫ ω, rowGram (X ω) i j ∂μ) = B.trace * A i j :=
    (h.transpose.innerProduct_moments i j).2.1
  rw [covariance_eq_sub (h.rowGram_memLp i k) (h.rowGram_memLp k j), hm, hm] at hc
  simp only [Pi.mul_apply] at hc
  rw [sub_eq_iff_eq_add.mp hc]
  ring

/-- Matrix multiplication, not the entrywise square. -/
theorem GaussianArray.rowGram_second_moment [Fintype I] (h : GaussianArray μ X A B) (i j : I) :
    (∫ ω, ∑ k, rowGram (X ω) i k * rowGram (X ω) k j ∂μ) =
      (∑ a, ∑ b, B a b ^ 2) * A.trace * A i j +
      (B.trace ^ 2 + ∑ a, ∑ b, B a b ^ 2) * (A * A) i j := by
  have hi (k : I) : Integrable (fun ω ↦ rowGram (X ω) i k * rowGram (X ω) k j) μ :=
    (h.rowGram_memLp i k).integrable_mul (h.rowGram_memLp k j)
  rw [integral_finsetSum _ (fun k _ ↦ hi k)]
  simp only [h.rowGram_product, sum_add_distrib, ← sum_mul, ← mul_sum, Matrix.mul_apply,
    Matrix.trace, Matrix.diag_apply]

end ELU
