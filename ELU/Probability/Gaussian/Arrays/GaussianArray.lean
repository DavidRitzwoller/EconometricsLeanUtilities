/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Ring

/-!
# Centered Gaussian arrays with separable covariance

Columns are indexed first. The row and column covariance factors need
not be invertible. Deterministic linear combinations along either index
transform just the corresponding covariance factor.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Matrix
open scoped Matrix
namespace ELU

variable {Ω I J K : Type*} [MeasurableSpace Ω]

/-- A centered Gaussian array whose entry covariances factor by rows and columns. -/
structure GaussianArray [Finite I] [Finite J] (μ : Measure Ω) (X : Ω → J → I → ℝ)
    (A : Matrix I I ℝ) (B : Matrix J J ℝ) : Prop where
  joint : HasGaussianLaw X μ
  mean : ∀ j i, (∫ ω, X ω j i ∂μ) = 0
  cov : ∀ j l i k, cov[fun ω ↦ X ω j i, fun ω ↦ X ω l k; μ] = A i k * B j l

/-- Apply the same linear map to each column. -/
noncomputable def mixRows [Fintype I] (L : Matrix K I ℝ) (x : J → I → ℝ) (j : J) (k : K) : ℝ :=
  ∑ i, L k i * x j i

/-- Apply a common linear map to the outcome index at each row. -/
noncomputable def mixCols [Fintype J] (L : Matrix K J ℝ) (x : J → I → ℝ) (k : K) (i : I) : ℝ :=
  ∑ j, L k j * x j i

/-- Entrywise expression for a real covariance transformation. -/
theorem congruence_apply [Fintype I] (L : Matrix K I ℝ) (A : Matrix I I ℝ) (i k : K) :
    (L * A * Lᵀ) i k = ∑ a, ∑ b, L i a * A a b * L k b := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [sum_comm]

variable {μ : Measure Ω} {X : Ω → J → I → ℝ} {A : Matrix I I ℝ} {B : Matrix J J ℝ}

/-- Transposition interchanges the two covariance factors. -/
theorem GaussianArray.transpose [Finite I] [Finite J] (h : GaussianArray μ X A B) :
    GaussianArray μ (fun ω i j ↦ X ω j i) B A := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let L : (J → I → ℝ) →L[ℝ] (I → J → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
      (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.proj j : (J → I → ℝ) →L[ℝ] (I → ℝ))
  exact ⟨h.joint.map L, fun i j ↦ h.mean j i,
    fun i k j l ↦ (h.cov j l i k).trans (mul_comm _ _)⟩

/-- Linear transformation of every column, including rank-deficient maps. -/
theorem GaussianArray.rows [Fintype I] [Finite J] [Finite K]
    (h : GaussianArray μ X A B) (L : Matrix K I ℝ) :
    GaussianArray μ (fun ω ↦ mixRows L (X ω)) (L * A * Lᵀ) B := by
  have := h.joint.isProbabilityMeasure
  let := Fintype.ofFinite J
  let := Fintype.ofFinite K
  let T : (J → I → ℝ) →L[ℝ] (J → K → ℝ) :=
    ContinuousLinearMap.pi fun j ↦
      (LinearMap.toContinuousLinearMap L.mulVecLin).comp (ContinuousLinearMap.proj j)
  have hm (j : J) (i : I) : MemLp (fun ω ↦ X ω j i) 2 μ :=
    ((h.joint.eval j).eval i).memLp_two
  refine ⟨h.joint.map T, ?_, ?_⟩
  · intro j k
    unfold mixRows
    rw [integral_finsetSum _ fun i _ ↦ ((hm j i).const_mul _).integrable one_le_two]
    simp only [integral_const_mul, h.mean, mul_zero, sum_const_zero]
  · intro j l i k
    unfold mixRows
    rw [covariance_fun_sum_fun_sum (fun a ↦ (hm j a).const_mul _)
      (fun b ↦ (hm l b).const_mul _), congruence_apply]
    simp only [covariance_const_mul_left, covariance_const_mul_right, h.cov, sum_mul]
    exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring

/-- Linear transformation of the column index. -/
theorem GaussianArray.cols [Finite I] [Fintype J] [Finite K]
    (h : GaussianArray μ X A B) (L : Matrix K J ℝ) :
    GaussianArray μ (fun ω ↦ mixCols L (X ω)) A (L * B * Lᵀ) :=
  (h.transpose.rows L).transpose

/-- Diagonal column covariance gives independence of entire columns. -/
theorem GaussianArray.indep_of_diagonal [Finite I] [Finite J] [DecidableEq J] {v : J → ℝ}
    (h : GaussianArray μ X A (diagonal v)) :
    iIndepFun (fun j ω i ↦ X ω j i) μ := by
  refine HasGaussianLaw.iIndepFun_of_covariance_eval
    (X := fun j i ω ↦ X ω j i) h.joint ?_
  intro j l hj i k
  rw [h.cov, diagonal_apply_ne _ hj, mul_zero]

end ELU
