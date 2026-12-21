/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.TensorProducts.RepeatedOperator
public import ELU.Probability.Gaussian.Arrays.GaussianArrayLaw
public import ELU.Probability.Gaussian.Chaos.StandardCoupling

/-!
# Coupling two linear images of Gaussian rows
-/

@[expose] public section
open MeasureTheory Matrix
open scoped Matrix
namespace ELU

variable {Ω I J K D : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [Fintype I] [Fintype J] [Fintype K] [Fintype D] [DecidableEq D]
  {X : Ω → D → I → ℝ} {A : Matrix I I ℝ}

/-- Apply a row map to every column and store the coordinates as a vector. -/
noncomputable def rowVector (L : Matrix J I ℝ) (x : D → I → ℝ)
    (p : D × J) : ℝ := (L *ᵥ x p.1) p.2

omit [Fintype J] in
theorem rowVector_eq (L : Matrix J I ℝ) (x : D → I → ℝ) :
    rowVector L x = repeatMatrix D L *ᵥ (fun p ↦ x p.1 p.2) := by
  ext ⟨d,j⟩
  exact (repeatMatrix_mulVec L (fun p ↦ x p.1 p.2) d j).symm

omit [DecidableEq D] [Fintype J] [Fintype D] in
theorem measurable_rowVector (L : Matrix J I ℝ) :
    Measurable (rowVector (D := D) L) := by
  unfold rowVector mulVec dotProduct
  fun_prop

theorem GaussianArray.rowCoupling [DecidableEq J] [DecidableEq K]
    (h : GaussianArray μ X A 1) (hm : Measurable X) (ha : A.IsHermitian)
    {L : Matrix J I ℝ} {R : Matrix K I ℝ} (hl : L * A * Lᵀ = 1) (hr : R * A * Rᵀ = 1) :
    StandardCoupling μ (fun ω ↦ rowVector L (X ω)) (fun ω ↦ rowVector R (X ω))
      (repeatMatrix D (L * A * Rᵀ)) := by
  refine ⟨(measurable_rowVector L).comp hm, (measurable_rowVector R).comp hm, ?_⟩
  have hv : GaussianVector μ (fun ω (p : D × I) ↦ X ω p.1 p.2) (repeatMatrix D A) :=
    h.vector
  have hp := hv.mulVec (fromRows (repeatMatrix D L) (repeatMatrix D R))
  have ht : R * A * Lᵀ = (L * A * Rᵀ)ᵀ := by
    have he : Aᵀ = A := by simpa [IsHermitian] using ha
    rw [transpose_mul, transpose_mul, transpose_transpose, he, Matrix.mul_assoc]
  rw [transpose_fromRows, fromRows_mul, fromRows_mul_fromCols] at hp
  simp only [fromRows_mulVec, repeatMatrix_transpose, repeatMatrix_mul, hl, hr, ht,
    repeatMatrix_one] at hp
  simp only [rowVector_eq, repeatMatrix_transpose]
  exact hp

end ELU
