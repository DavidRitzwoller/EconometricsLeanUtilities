/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.TensorProducts.SignedTensorChange
public import ELU.Probability.Gaussian.Comparison.GaussianEventTransfer

/-!
# Change of a signed interaction for Gaussian event indicators
-/

@[expose] public section
open Matrix MeasureTheory Finset
open scoped RealInnerProductSpace
namespace ELU

variable {I J H K : Type*} [Fintype I] [Fintype J] [Fintype H] [Fintype K] [DecidableEq K]
  {U V : K → Matrix I J ℝ} {S T : H → Matrix I J ℝ} {σ : H → K → ℝ}
  {b c : K → ℝ} {r e p : ℝ} {E : Set (I → ℝ)} {F : Set (J → ℝ)}

theorem SignedComponents.events (h : SignedComponents σ S T U V r e b c)
    (hS : ∀ i, EuclideanBound (S i) 1) (hT : ∀ i, EuclideanBound (T i) 1)
    (hU : ∀ k, EuclideanBound (U k) 1) (hV : ∀ k, EuclideanBound (V k) 1)
    (hm : MeasurableSet E) (hn : MeasurableSet F) (hf : ∀ x, -x ∈ F ↔ x ∈ F)
    (ha : (whiteGaussian I).real E ≤ p) (hb : (whiteGaussian J).real F ≤ p) :
    |∑ i, (eventTransfer hm hn (hS i) - eventTransfer hm hn (hT i) -
      ∑ k, (eventTransfer hm hn (hU k) - eventTransfer hm hn (hV k)))| ≤
      signedChangeCost H r e b c * p := by
  have ho (m) (hodd : Odd m) : eventTensor hn m = 0 :=
    gaussianCoeff_odd (whiteIndicator_even hn hf) hodd
  have hh := eventTensor_inner_le hm hn ha hb h.nonneg
    (h.tensor hS hT hU hV (eventTensor_low hn hf) ho)
  simp only [inner_sum, inner_sub_right] at hh
  exact hh

end ELU
