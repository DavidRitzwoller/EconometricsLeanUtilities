/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.PairedArrays.PairedStandardization
public import ELU.Probability.Gaussian.Comparison.GaussianBlockComparison

/-!
# Paired event covariance in fixed marginal coordinates
-/

@[expose] public section
open Matrix MeasureTheory
namespace ELU

variable {I J D Ω : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype D]
  {A : Matrix I I ℝ} {B : Matrix J J ℝ} {R : Matrix I J ℝ} {c : ℝ}
  {μ : Measure Ω} {X : Ω → D → I ⊕ J → ℝ}
  {E : Set (D → I → ℝ)} {F : Set (D → J → ℝ)}

/-- Each margin supplies its own event. The only connection is the cross block. -/
noncomputable def pairedEventCov (A : Matrix I I ℝ) (B : Matrix J J ℝ) (R : Matrix I J ℝ)
    (E : Set (D → I → ℝ)) (F : Set (D → J → ℝ)) : ℝ :=
  eventCov (centeredArrayLaw D (pairedCov A B R))
    ((fun x d i ↦ x d (.inl i)) ⁻¹' E) ((fun x d j ↦ x d (.inr j)) ⁻¹' F)

theorem weightedGramCov_paired (A : Matrix I I ℝ) (B : Matrix J J ℝ) (R : Matrix I J ℝ)
    (w : D → ℝ) (δ : ℝ) (i j : I) (k l : J) :
    weightedGramCov w δ (pairedCov A B R) (.inl i) (.inl j) (.inr k) (.inr l) =
      pairedEventCov A B R (weightedGramEvent w δ i j) (weightedGramEvent w δ k l) := rfl

theorem GaussianArray.pairedEventCov_eq [DecidableEq D]
    (h : GaussianArray μ X (pairedCov A B R) 1)
    (ha : (pairedCov A B R).PosSemidef) (he : MeasurableSet E) (hf : MeasurableSet F) :
    pairedEventCov A B R E F =
      eventCov μ ((fun ω d i ↦ X ω d (.inl i)) ⁻¹' E)
        ((fun ω d j ↦ X ω d (.inr j)) ⁻¹' F) := by
  classical
  have hl : Measurable (fun (x : D → I ⊕ J → ℝ) d i ↦ x d (.inl i)) := by fun_prop
  have hr : Measurable (fun (x : D → I ⊕ J → ℝ) d j ↦ x d (.inr j)) := by fun_prop
  rw [pairedEventCov, ← h.law ha, eventCov_map h.joint.aemeasurable (hl he) (hr hf)]
  rfl

theorem pairedEventCov_transfer [DecidableEq D] (P : Whitening A c) (Q : Whitening B c)
    (ha : (pairedCov A B R).PosSemidef) (he : MeasurableSet E) (hf : MeasurableSet F) :
    pairedEventCov A B R E F =
      eventTransfer (measurable_restoreRows P.factor he) (measurable_restoreRows Q.factor hf)
        (standardCross_unit D P Q ha) := by
  have hl : A.PosSemidef := ha.submatrix Sum.inl
  have hr : B.PosSemidef := ha.submatrix Sum.inr
  have hx := gaussianArray_sample D ha
  have hc := hx.pairedCoupling (measurable_arrayFactor _ _) hl.isHermitian hr.isHermitian P Q
  have h := hc.eventTransfer_eq (measurable_restoreRows P.factor he)
    (measurable_restoreRows Q.factor hf)
  simp only [Set.preimage_preimage, restoreRows_rowVector P.inverse,
    restoreRows_rowVector Q.inverse] at h
  rw [hx.pairedEventCov_eq ha he hf]
  exact h

end ELU
