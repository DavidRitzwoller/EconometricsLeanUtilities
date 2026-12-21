/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Moments.UnitDirection
public import ELU.Probability.Gaussian.Arrays.GaussianVector
import ELU.Probability.Gaussian.Arrays.GaussianAtomless
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Reflection invariance on a projected sphere

For a Gaussian with orthogonal projector covariance, the support and
invariance properties follow from equality of Gaussian laws.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped Matrix
namespace ELU

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]

/-- A random unit vector in the range of P, invariant under the reflections
with normals in that range. -/
structure ProjectionDirection [DecidableEq I] (μ : Measure Ω) (U : Ω → I → ℝ)
    (P : Matrix I I ℝ) : Prop where
  symm : Pᵀ = P
  idem : P * P = P
  meas : AEMeasurable U μ
  unit : ∀ᵐ ω ∂μ, U ω ⬝ᵥ U ω = 1
  support : ∀ᵐ ω ∂μ, P *ᵥ U ω = U ω
  reflect : ∀ v : I → ℝ, IdentDistrib (fun ω ↦ reflectionMatrix (P *ᵥ v) *ᵥ U ω) U μ μ

variable {μ : Measure Ω} {X : Ω → I → ℝ} {P : Matrix I I ℝ}

theorem GaussianVector.ae_ne_zero (h : GaussianVector μ X P) (ht : 0 < ∑ i, P i i) :
    ∀ᵐ ω ∂μ, X ω ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < P i i := by
    by_contra! hn
    exact ht.not_ge (sum_nonpos fun i _ ↦ hn i)
  have hv : 0 < Var[fun ω ↦ X ω i; μ] := (h.variance i).symm ▸ hi
  filter_upwards [gaussian_ae_ne (h.joint.eval i) hv 0] with ω hn
  exact fun he ↦ hn (congrFun he i)

/-- Applying a projector twice agrees with applying it once, and one
application leaves the original Gaussian law unchanged. -/
theorem GaussianVector.ae_project (h : GaussianVector μ X P)
    (hs : Pᵀ = P) (hp : P * P = P) : ∀ᵐ ω ∂μ, P *ᵥ X ω = X ω := by
  have hg := h.mulVec P
  rw [hs, hp, hp] at hg
  have hm : Measurable (fun x ↦ P *ᵥ x) := P.mulVecLin.toContinuousLinearMap.measurable
  apply (hg.identDistrib h).ae_snd (p := fun x ↦ P *ᵥ x = x)
    (measurableSet_eq_fun hm measurable_id)
  exact Filter.Eventually.of_forall fun ω ↦ by rw [mulVec_mulVec, hp]

/-- The direction of a standard Gaussian in the range of P has the
reflection invariance of the sphere, even for rank one. -/
theorem GaussianVector.direction [DecidableEq I] (h : GaussianVector μ X P)
    (hs : Pᵀ = P) (hp : P * P = P) (ht : 0 < ∑ i, P i i) :
    ProjectionDirection μ (fun ω ↦ unitDirection (X ω)) P := by
  refine ⟨hs, hp, measurable_unitDirection.comp_aemeasurable h.joint.aemeasurable, ?_, ?_, ?_⟩
  · exact (h.ae_ne_zero ht).mono fun _ hx ↦ unitDirection_sq hx
  · filter_upwards [h.ae_project hs hp] with ω he
    unfold unitDirection
    rw [mulVec_smul, he]
  · intro v
    have hw : P *ᵥ (P *ᵥ v) = P *ᵥ v := by rw [mulVec_mulVec, hp]
    have hg := h.mulVec (reflectionMatrix (P *ᵥ v))
    rw [reflectionMatrix_congruence hs hw] at hg
    simpa only [Function.comp_def, unitDirection_reflect] using
      (hg.identDistrib h).comp measurable_unitDirection

end ELU
