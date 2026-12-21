/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.PairedArrays.GaussianFunctional
public import ELU.Probability.Gaussian.Perturbation.Smoothing.CanonicalArray
public import ELU.Probability.Gaussian.Perturbation.PairedArrays.PairedEvents
public import ELU.Probability.Gaussian.Perturbation.PairedArrays.SpectralLower

/-!
# Covariance of functions of two Gaussian row blocks
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix
namespace ELU

variable {I J D : Type*}

/-- Restrict an array to its left block. -/
def leftArray (x : D → I ⊕ J → ℝ) (d : D) (i : I) : ℝ := x d (.inl i)

/-- Restrict an array to its right block. -/
def rightArray (x : D → I ⊕ J → ℝ) (d : D) (j : J) : ℝ := x d (.inr j)

theorem measurable_leftArray : Measurable (leftArray (I := I) (J := J) (D := D)) := by
  unfold leftArray
  fun_prop

theorem measurable_rightArray : Measurable (rightArray (I := I) (J := J) (D := D)) := by
  unfold rightArray
  fun_prop

variable [Fintype I] [Fintype J] [Fintype D] [DecidableEq I] [DecidableEq J]
  {A : Matrix I I ℝ} {B : Matrix J J ℝ} {R : Matrix I J ℝ} {c r a b : ℝ}
  {f : (D → I → ℝ) → ℝ} {g : (D → J → ℝ) → ℝ}

theorem leftArray_law (D : Type*) [Fintype D] (h : (pairedCov A B R).PosSemidef) :
    MeasurePreserving leftArray (centeredArrayLaw D (pairedCov A B R))
      (centeredArrayLaw D A) := by
  classical
  exact ⟨measurable_leftArray,
    ((gaussianArray_id D h).restrictRows Sum.inl).law (h.submatrix Sum.inl)⟩

theorem rightArray_law (D : Type*) [Fintype D] (h : (pairedCov A B R).PosSemidef) :
    MeasurePreserving rightArray (centeredArrayLaw D (pairedCov A B R))
      (centeredArrayLaw D B) := by
  classical
  exact ⟨measurable_rightArray,
    ((gaussianArray_id D h).restrictRows Sum.inr).law (h.submatrix Sum.inr)⟩

/-- The covariance under the full Gaussian law. -/
noncomputable def pairedFunctional (A : Matrix I I ℝ) (B : Matrix J J ℝ) (R : Matrix I J ℝ)
    (f : (D → I → ℝ) → ℝ) (g : (D → J → ℝ) → ℝ) : ℝ :=
  cov[fun z ↦ f (leftArray z), fun z ↦ g (rightArray z); centeredArrayLaw D (pairedCov A B R)]

theorem SpectralLower.functional_bound (h : SpectralLower (pairedCov A B R) c)
    (hc : 0 < c) (hr : 0 ≤ r) (hb : EuclideanBound R r)
    (hf : SecondBound (centeredArrayLaw D A) f a)
    (hg : SecondBound (centeredArrayLaw D B) g b)
    (he : (∀ x, f (-x) = f x) ∨ (∀ y, g (-y) = g y)) :
    |pairedFunctional A B R f g| ≤ (r / c) ^ 2 * a * b := by
  classical
  obtain ⟨P⟩ := h.left.whitening hc
  obtain ⟨Q⟩ := h.right.whitening hc
  have hl := hf.pullback (P.restoreLaw D (h.left.posDef hc).posSemidef)
  have hm := hg.pullback (Q.restoreLaw D (h.right.posDef hc).posSemidef)
  have hx := gaussianArray_id D (h.posDef hc).posSemidef
  have hp := hx.pairedCoupling measurable_id h.left.hermitian h.right.hermitian P Q
  have ht := hp.functional_bound hl hm
    (he.imp (fun e x ↦ by rw [restoreRows_neg, e]) (fun e y ↦ by rw [restoreRows_neg, e]))
    (div_nonneg hr hc.le) (standardCross_bound D P Q hc hb)
  simp only [id_eq, restoreRows_rowVector P.inverse, restoreRows_rowVector Q.inverse] at ht
  exact ht

end ELU
