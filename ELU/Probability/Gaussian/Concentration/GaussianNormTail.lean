/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Concentration.IndependentSquares
public import ELU.Algebra.Matrices.SpectralBounds

/-!
# Lower tail for the squared norm of a centered Gaussian column

Orthogonal rotation into the eigenbasis of the row covariance preserves
the squared norm. The probability bound thus depends on the trace and
an upper bound on the eigenvalues.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real Matrix
namespace ELU

variable {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] [Finite J]
    {μ : Measure Ω} {X : Ω → J → I → ℝ} {A : Matrix I I ℝ} {B : Matrix J J ℝ}
    {C : ℝ}

/-- Sum of squares represented on the original space by independent
Gaussian coordinates with variances the eigenvalues, possibly zero. -/
theorem GaussianArray.norm_representation (h : GaussianArray μ X A B)
    (ha : A.IsHermitian) (j : J) (hb : B j j = 1) :
    ∃ Y : I → Ω → ℝ, iIndepFun Y μ ∧ (∀ i, HasGaussianLaw (Y i) μ) ∧
      (∀ i, μ[Y i] = 0) ∧ (∀ i, Var[Y i; μ] = ha.eigenvalues i) ∧
      ∀ ω, (∑ i, X ω j i ^ 2) = ∑ i, Y i ω ^ 2 := by
  let := Fintype.ofFinite J
  obtain ⟨G, hg, hi, he⟩ := h.transpose.rotate ha
  have ht (i : I) : HasGaussianLaw (fun ω ↦ G ω i j) μ := (hg.joint.eval i).eval j
  refine ⟨fun i ω ↦ G ω i j, hi.comp (fun _ z ↦ z j) (fun _ ↦ measurable_pi_apply j),
    ht, fun i ↦ hg.mean i j, ?_, ?_⟩
  · intro i
    rw [← covariance_self (ht i).aemeasurable, hg.cov, hb, one_mul, diagonal_apply_eq]
  · intro ω
    simpa only [sq] using he ω j j

/-- Lower tail at half the trace for an arbitrary singular or nonsingular
Gaussian column. -/
theorem GaussianArray.norm_lower_tail (h : GaussianArray μ X A B)
    (ha : A.IsHermitian) (j : J) (hb : B j j = 1)
    (hc : 0 < C) (hu : ∀ i, ha.eigenvalues i ≤ C) :
    μ.real {ω | (∑ i, X ω j i ^ 2) ≤ (∑ i, A i i) / 2} ≤
      exp (-((∑ i, A i i) / (16 * C))) := by
  obtain ⟨Y, hi, hg, hm, hv, he⟩ := h.norm_representation ha j hb
  simp only [he, ← sum_eigenvalues ha]
  exact independent_squares_lower_tail hi hg hm hv hc hu

end ELU
