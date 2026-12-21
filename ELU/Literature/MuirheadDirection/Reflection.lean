/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.Projections.ProjectionDirection
public import ELU.Analysis.Differentiation.PowerMomentDerivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A mixed moment from spherical reflection

Reflecting the coordinate factor and changing the sign of an odd power
expresses their joint moment as a multiple of the next even moment.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped Matrix
namespace ELU

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω] {μ : Measure Ω}
  {U : Ω → I → ℝ} {P : Matrix I I ℝ}

theorem ProjectionDirection.mixed [IsProbabilityMeasure μ] (h : ProjectionDirection μ U P)
    (v : I → ℝ) (i : I) (q : ℕ) :
    (v ⬝ᵥ (P *ᵥ v)) * (∫ ω, U ω i * (v ⬝ᵥ U ω) ^ (2 * q + 1) ∂μ) =
      (P *ᵥ v) i * ∫ ω, (v ⬝ᵥ U ω) ^ (2 * q + 2) ∂μ := by
  let w := P *ᵥ v
  have hw : P *ᵥ w = w := by unfold w; rw [mulVec_mulVec, h.idem]
  have hq : w ⬝ᵥ w = v ⬝ᵥ w := projected_dot_eq h.symm hw v
  by_cases hz : w = 0
  · change (v ⬝ᵥ w) * _ = w i * _
    simp [hz]
  have hn : v ⬝ᵥ w ≠ 0 := hq ▸ mt dotProduct_self_eq_zero.mp hz
  let f := fun x : I → ℝ ↦ x i * (v ⬝ᵥ x) ^ (2 * q + 1)
  let g := fun x : I → ℝ ↦ (v ⬝ᵥ x) ^ (2 * q + 2)
  have hm : Measurable f := by unfold f dotProduct; fun_prop
  have hi := ((h.reflect v).comp hm).integral_eq
  have hu := allMoments_of_unit h.meas h.unit
  have hv := allMoments_dotProduct hu v
  have hf : Integrable (fun ω ↦ f (U ω)) μ :=
    ((hu i).mul (hv.pow _)).integrable
  have hg : Integrable (fun ω ↦ g (U ω)) μ := (hv.pow _).integrable
  let a := 2 / (v ⬝ᵥ w) * w i
  have he : (∫ ω, f (reflectionMatrix w *ᵥ U ω) ∂μ) =
      a * (∫ ω, g (U ω) ∂μ) - ∫ ω, f (U ω) ∂μ := by
    rw [← integral_const_mul, ← integral_sub (hg.const_mul a) hf]
    refine integral_congr_ae ?_
    filter_upwards [h.support] with ω hω
    have hx : w ⬝ᵥ U ω = v ⬝ᵥ U ω := projected_dot_eq h.symm hω v
    have hr : v ⬝ᵥ (reflectionMatrix w *ᵥ U ω) = -(v ⬝ᵥ U ω) := by
      rw [reflectionMatrix_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hx, hq]
      field_simp
      ring
    change f (reflectionMatrix w *ᵥ U ω) = a * g (U ω) - f (U ω)
    unfold f g a
    rw [hr, reflectionMatrix_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hx, hq,
      pow_succ (-(v ⬝ᵥ U ω)), pow_mul (-_), neg_sq, ← pow_mul]
    ring
  change (∫ ω, f (reflectionMatrix w *ᵥ U ω) ∂μ) = ∫ ω, f (U ω) ∂μ at hi
  rw [hi] at he
  change (v ⬝ᵥ w) * (∫ ω, f (U ω) ∂μ) = w i * ∫ ω, g (U ω) ∂μ
  unfold a at he
  field_simp at he
  linarith only [he]

end ELU
