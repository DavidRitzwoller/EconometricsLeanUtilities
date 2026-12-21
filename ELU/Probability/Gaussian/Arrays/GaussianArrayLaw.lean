/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Likelihood.DiagonalGaussian
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Identifying the distribution of a Gaussian array
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped Matrix
namespace ELU

variable {I J K Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} {X : Ω → J → I → ℝ} {Y : Ω' → J → I → ℝ}
  {A : Matrix I I ℝ} {B : Matrix J J ℝ}

theorem GaussianArray.vector [Finite I] [Finite J] (h : GaussianArray μ X A B) :
    GaussianVector μ (fun ω (p : J × I) ↦ X ω p.1 p.2)
      (Matrix.of fun (p q : J × I) ↦ A p.2 q.2 * B p.1 q.1) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let L : (J → I → ℝ) →L[ℝ] (J × I → ℝ) := ContinuousLinearMap.pi fun p ↦
    (ContinuousLinearMap.proj p.2 : (I → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj p.1 : (J → I → ℝ) →L[ℝ] (I → ℝ))
  exact ⟨h.joint.map L, fun p ↦ h.mean p.1 p.2, fun p q ↦ h.cov p.1 q.1 p.2 q.2⟩

theorem GaussianArray.identDistrib [Finite I] [Finite J] (h : GaussianArray μ X A B)
    (g : GaussianArray ν Y A B) : IdentDistrib X Y μ ν := by
  exact (h.vector.identDistrib g.vector).comp
    (u := fun (x : J × I → ℝ) j i ↦ x (j,i)) (by fun_prop)

variable [Fintype I] [Fintype J] [DecidableEq J] [DecidableEq I]

/-- Every variance occurs once in each column. -/
theorem gaussianArray_independent (J : Type*) [Fintype J] [DecidableEq J]
    {u : I → ℝ} (hu : ∀ i, 0 ≤ u i) :
    GaussianArray (diagonalNormal (fun p : J × I ↦ u p.2))
      (fun x j i ↦ x (j,i)) (diagonal u) (1 : Matrix J J ℝ) := by
  let L : (J × I → ℝ) →L[ℝ] (J → I → ℝ) :=
    ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (j,i)
  have h := gaussianVector_diagonal (fun p : J × I ↦ hu p.2)
  refine ⟨h.joint.map L, fun j i ↦ h.mean (j,i), fun j l i k ↦ ?_⟩
  have he := h.cov (j,i) (l,k)
  simp only [id_eq, diagonal_apply, Prod.mk.injEq] at he
  rw [he, diagonal_apply, Matrix.one_apply]
  by_cases hj : j = l <;> by_cases hi : i = k <;> simp [hj, hi]

/-- The common map carrying diagonal coordinates to columns with a
specified covariance, with no inverse or nonsingularity condition. -/
noncomputable def arrayFactor (J : Type*) (L : Matrix K I ℝ)
    (x : J × I → ℝ) : J → K → ℝ :=
  mixRows L (fun j i ↦ x (j,i))

omit [DecidableEq I] in
theorem measurable_arrayFactor (J : Type*) (L : Matrix K I ℝ) :
    Measurable (arrayFactor J L) := by unfold arrayFactor mixRows; fun_prop

theorem GaussianArray.factor_law (h : GaussianArray μ X A 1)
    {u : I → ℝ} (hu : ∀ i, 0 ≤ u i) {L : Matrix I I ℝ} (he : L * diagonal u * Lᵀ = A) :
    μ.map X = (diagonalNormal (fun p : J × I ↦ u p.2)).map (arrayFactor J L) := by
  have hl := (gaussianArray_independent J hu).rows L
  rw [he] at hl
  exact (h.identDistrib hl).map_eq

end ELU
