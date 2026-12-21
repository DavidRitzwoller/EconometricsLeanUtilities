/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Arrays.GaussianRotation
import ELU.Probability.Gaussian.Arrays.GaussianAtomless

/-!
# Atomless entries of a Gaussian Gram matrix

The column covariance need only have one positive eigenvalue. The two
selected row variances are positive, but the row covariance may be singular.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix
namespace ELU

variable {Ω I J : Type*} [MeasurableSpace Ω] [Finite I] [Fintype J] [DecidableEq J]
    {μ : Measure Ω} {X : Ω → J → I → ℝ} {A : Matrix I I ℝ} {B : Matrix J J ℝ}

/-- Rotation gives independent summands. One positive eigenvalue provides
an atomless summand, hence the full inner product is atomless. -/
theorem GaussianArray.gram_ae_ne (h : GaussianArray μ X A B) (hb : B.IsHermitian)
    (hs : ∃ j, 0 < hb.eigenvalues j) {i k : I} (hi : 0 < A i i) (hk : 0 < A k k)
    (a : ℝ) : ∀ᵐ ω ∂μ, ∑ j, X ω j i * X ω j k ≠ a := by
  let := Fintype.ofFinite I
  have := h.joint.isProbabilityMeasure
  obtain ⟨j, hj⟩ := hs
  obtain ⟨Y, hy, hind, he⟩ := h.rotate hb
  have hp : iIndepFun (fun l ω ↦ Y ω l i * Y ω l k) μ :=
    hind.comp (fun _ z ↦ z i * z k) (by fun_prop)
  have hm (l : J) (r : I) : HasGaussianLaw (fun ω ↦ Y ω l r) μ :=
    (hy.joint.eval l).eval r
  have hv (r : I) (hr : 0 < A r r) : 0 < Var[fun ω ↦ Y ω j r; μ] := by
    rw [← covariance_self (hm j r).aemeasurable, hy.cov, diagonal_apply_eq]
    exact mul_pos hr hj
  have ha := gaussian_ae_mul_ne ((hy.joint.eval j).prodMk i k)
    (hy.mean j i) (hy.mean j k) (hv i hi) (hv k hk)
  have ht := ae_sum_ne_of_indep
    (fun l ↦ (hm l i).aemeasurable.mul (hm l k).aemeasurable) hp j ha a
  filter_upwards [ht] with ω hω
  rwa [he]

end ELU
