/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Moments.AffineProductMoment
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Differentiation of powers of linear forms under an expectation
-/

@[expose] public section
open MeasureTheory Finset
namespace ELU

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Fixed linear combinations preserve all finite moments. -/
theorem allMoments_dotProduct [Fintype I] {U : Ω → I → ℝ}
    (h : ∀ i, AllMoments μ (fun ω ↦ U ω i)) (v : I → ℝ) :
    AllMoments μ (fun ω ↦ v ⬝ᵥ U ω) := by
  intro p hp
  exact memLp_finsetSum _ fun i _ ↦ (h i _ hp).const_mul (v i)

variable [IsFiniteMeasure μ] {X Y g : Ω → ℝ}

/-- All the affine factors have the same coefficients. -/
theorem hasDerivAt_power_moment (hx : AllMoments μ X) (hy : AllMoments μ Y)
    (hg : AllMoments μ g) (n : ℕ) :
    HasDerivAt (fun t : ℝ ↦ ∫ ω, g ω * (X ω + t * Y ω) ^ (n + 1) ∂μ)
      ((n + 1 : ℝ) * ∫ ω, g ω * Y ω * X ω ^ n ∂μ) 0 := by
  simpa [card_erase_of_mem] using hasDerivAt_affine_product_moment
    (U := fun _ : Fin (n + 1) ↦ X) (V := fun _ : Fin (n + 1) ↦ Y)
    (fun _ ↦ hx) (fun _ ↦ hy) hg univ

/-- Derivative in the direction of a coordinate vector. -/
theorem hasDerivAt_dot_moment [Fintype I] [DecidableEq I] {U : Ω → I → ℝ}
    (hu : ∀ i, AllMoments μ (fun ω ↦ U ω i)) (hg : AllMoments μ g)
    (v : I → ℝ) (i : I) (n : ℕ) :
    HasDerivAt (fun t : ℝ ↦ ∫ ω, g ω * ((v + t • Pi.single i 1) ⬝ᵥ U ω) ^ (n + 1) ∂μ)
      ((n + 1 : ℝ) * ∫ ω, g ω * U ω i * (v ⬝ᵥ U ω) ^ n ∂μ) 0 := by
  simp only [add_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul, one_mul]
  exact hasDerivAt_power_moment (allMoments_dotProduct hu v) (hu i) hg n

end ELU
