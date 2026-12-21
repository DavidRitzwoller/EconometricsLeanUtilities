/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Arrays.GaussianArray
public import ELU.Probability.Gaussian.Arrays.GaussianProduct
public import Mathlib.Probability.IdentDistrib
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Centered Gaussian vectors in finite coordinates

A vector is specified by its covariance matrix. Rectangular linear
images, singular matrices and equality in law across spaces are allowed.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped Matrix
namespace ELU

variable {Ω Ω' I J : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- A centered Gaussian vector with prescribed covariance entries. -/
structure GaussianVector [Finite I] (μ : Measure Ω) (X : Ω → I → ℝ)
    (A : Matrix I I ℝ) : Prop where
  joint : HasGaussianLaw X μ
  mean : ∀ i, (∫ ω, X ω i ∂μ) = 0
  cov : ∀ i j, cov[fun ω ↦ X ω i, fun ω ↦ X ω j; μ] = A i j

variable {μ : Measure Ω} {ν : Measure Ω'} {X : Ω → I → ℝ} {Y : Ω' → I → ℝ}
  {A : Matrix I I ℝ}

/-- Extract one column of a separable array. -/
theorem GaussianArray.column [Finite I] [Finite J] {G : Ω → J → I → ℝ} {B : Matrix J J ℝ}
    (h : GaussianArray μ G A B) (j : J) (hj : B j j = 1) :
    GaussianVector μ (fun ω ↦ G ω j) A := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  exact ⟨h.joint.eval j, h.mean j, fun i k ↦ by rw [h.cov, hj, mul_one]⟩

theorem GaussianVector.single_column [Finite I] (h : GaussianVector μ X A) :
    GaussianArray μ (fun ω (_ : Unit) ↦ X ω) A 1 := by
  let := Fintype.ofFinite I
  refine ⟨h.joint.map (ContinuousLinearMap.pi fun _ : Unit ↦
    ContinuousLinearMap.id ℝ (I → ℝ)), fun _ ↦ h.mean, ?_⟩
  intro j l i k
  rw [h.cov, Subsingleton.elim j l, Matrix.one_apply_eq, mul_one]

theorem GaussianVector.mulVec [Fintype I] [Finite J] (h : GaussianVector μ X A)
    (L : Matrix J I ℝ) :
    GaussianVector μ (fun ω ↦ L *ᵥ X ω) (L * A * Lᵀ) :=
  (h.single_column.rows L).column () (by simp)

theorem GaussianVector.variance [Finite I] (h : GaussianVector μ X A) (i : I) :
    Var[fun ω ↦ X ω i; μ] = A i i := by
  let := Fintype.ofFinite I
  rw [← covariance_self (h.joint.eval i).aemeasurable, h.cov]

/-- The standard vector on the finite product of scalar Gaussian spaces. -/
theorem gaussianVector_pi (I : Type*) [Fintype I] [DecidableEq I] :
    GaussianVector (Measure.pi (fun _ : I ↦ gaussianReal 0 1)) id 1 := by
  have : IsGaussian (Measure.pi (fun _ : I ↦ gaussianReal 0 1)) := isGaussian_pi _
  refine ⟨IsGaussian.hasGaussianLaw_id, ?_, ?_⟩
  · intro i
    simp only [id_eq, integral_eval, integral_id_gaussianReal]
  · intro i j
    simp [covariance_standardGaussian_pi, Matrix.one_apply]

/-- The distribution of every scalar linear combination. -/
theorem GaussianVector.linear_map [Fintype I] (h : GaussianVector μ X A) (u : I → ℝ) :
    μ.map (fun ω ↦ u ⬝ᵥ X ω) = gaussianReal 0 (u ⬝ᵥ (A *ᵥ u)).toNNReal := by
  let L : Matrix Unit I ℝ := Matrix.of fun _ ↦ u
  have ht := h.mulVec L
  have he : (L * A * Lᵀ) () () = u ⬝ᵥ (A *ᵥ u) := by
    rw [congruence_apply]
    simp only [L, Matrix.of_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  change μ.map (fun ω ↦ (L *ᵥ X ω) ()) = _
  rw [(ht.joint.eval ()).map_eq_gaussianReal, ht.mean, ht.variance, he]

/-- The full law is determined by the covariance, without a
positive-definiteness hypothesis. -/
theorem GaussianVector.identDistrib [Finite I] (h : GaussianVector μ X A)
    (h' : GaussianVector ν Y A) : IdentDistrib X Y μ ν := by
  classical
  let := Fintype.ofFinite I
  have := h.joint.isProbabilityMeasure
  have := h'.joint.isProbabilityMeasure
  refine ⟨h.joint.aemeasurable, h'.joint.aemeasurable, Measure.ext_of_charFunDual ?_⟩
  funext L
  let u (i : I) := L (Pi.single i 1)
  have he (x : I → ℝ) : L x = u ⬝ᵥ x := by
    have hx : (∑ i, x i • (Pi.single i 1 : I → ℝ)) = x := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply, mul_ite]
    conv_lhs => rw [← hx, map_sum]
    exact sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    AEMeasurable.map_map_of_aemeasurable L.measurable.aemeasurable h.joint.aemeasurable,
    AEMeasurable.map_map_of_aemeasurable L.measurable.aemeasurable h'.joint.aemeasurable]
  simp only [Function.comp_def, he, h.linear_map, h'.linear_map]

end ELU
