/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.Projections.ReflectionMatrix
public import ELU.Probability.Moments.AllMoments
import Mathlib.Tactic.Linarith

/-!
# Normalized vectors in real coordinates

The norm here is Euclidean, independently of the norm instance on
the function space. The direction at zero is the zero vector.
-/

@[expose] public section
open MeasureTheory Matrix Finset Real
open scoped Matrix
namespace ELU

variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω] {μ : Measure Ω}

/-- Euclidean direction, set to zero at the origin. -/
noncomputable def unitDirection (x : I → ℝ) : I → ℝ :=
  (√(x ⬝ᵥ x))⁻¹ • x

theorem measurable_unitDirection : Measurable (unitDirection (I := I)) := by
  unfold unitDirection dotProduct
  fun_prop

theorem unitDirection_sq {x : I → ℝ} (hx : x ≠ 0) :
    unitDirection x ⬝ᵥ unitDirection x = 1 := by
  have hp : 0 < x ⬝ᵥ x := by
    exact lt_of_le_of_ne (sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
  rw [unitDirection, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← sq, inv_pow, sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

theorem unitDirection_reflect [DecidableEq I] (w x : I → ℝ) :
    unitDirection (reflectionMatrix w *ᵥ x) = reflectionMatrix w *ᵥ unitDirection x := by
  unfold unitDirection
  rw [reflectionMatrix_norm, mulVec_smul]

/-- Coordinate functions on the unit sphere have all finite moments. -/
theorem allMoments_of_unit [IsFiniteMeasure μ] {U : Ω → I → ℝ}
    (hm : AEMeasurable U μ) (hu : ∀ᵐ ω ∂μ, U ω ⬝ᵥ U ω = 1) (i : I) :
    AllMoments μ (fun ω ↦ U ω i) := by
  intro p _
  apply MemLp.of_bound ((measurable_pi_apply i).comp_aemeasurable hm).aestronglyMeasurable 1
  filter_upwards [hu] with ω hω
  have hi : U ω i * U ω i ≤ (U ω ⬝ᵥ U ω) :=
    single_le_sum (f := fun j ↦ U ω j * U ω j) (fun j _ ↦ mul_self_nonneg _) (mem_univ i)
  rw [norm_eq_abs]
  exact le_of_sq_le_sq (by rw [sq_abs, sq, one_pow]; exact hi.trans_eq hω) zero_le_one

end ELU
