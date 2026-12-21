/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.PairedArrays.CrossChange
public import ELU.Probability.Gaussian.Perturbation.PairedArrays.CrossEntries
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Cross-block estimates in terms of the original covariance entries
-/

@[expose] public section
open MeasureTheory Matrix Finset
namespace ELU

variable {I J D : Type*} [Fintype I] [Fintype J] [Fintype D]
  {A : Matrix I I ℝ} {B : Matrix J J ℝ} {R T : Matrix I J ℝ}
  {c t p b e : ℝ} {E : Set (D → I → ℝ)} {F : Set (D → J → ℝ)}

/-- The original covariance has a positive lower bound and remains
admissible when its cross block is multiplied by t. -/
structure CrossDomain (A : Matrix I I ℝ) (B : Matrix J J ℝ) (R : Matrix I J ℝ)
    (c t : ℝ) : Prop where
  lower : SpectralLower (pairedCov A B R) c
  enlarged : (pairedCov A B (t • R)).PosSemidef

theorem SpectralLower.crossDomain (h : SpectralLower (pairedCov A B R) c)
    (ht : 1 ≤ t) (hb : 0 ≤ b) (hr : ∀ i j, |R i j| ≤ b)
    (hc : Fintype.card (I ⊕ J) * ((t - 1) * b) < c) : CrossDomain A B R c t :=
  ⟨h,h.enlarge_cross ht hb hr hc⟩

noncomputable def crossConstant (c t : ℝ) : ℝ := 1 / (1 - t⁻¹) / c ^ 2

theorem crossConstant_nonneg (c : ℝ) (ht : 1 < t) : 0 ≤ crossConstant c t := by
  have := sub_pos.mpr (inv_lt_one_of_one_lt₀ ht)
  unfold crossConstant
  positivity

variable [DecidableEq I] [DecidableEq J]

theorem CrossDomain.change (h : CrossDomain A B R c t) (h' : CrossDomain A B T c t)
    (hc : 0 < c) (ht : 1 < t)
    (hm : MeasurableSet E) (hn : MeasurableSet F) (hf : ∀ x, -x ∈ F ↔ x ∈ F)
    (hu : (centeredArrayLaw D A).real E ≤ p) (hv : (centeredArrayLaw D B).real F ≤ p)
    (hb : 0 ≤ b) (hs : EuclideanBound R b) (hs' : EuclideanBound T b)
    (he : 0 ≤ e) (hd : EuclideanBound (R - T) e) :
    |pairedEventCov A B R E F - pairedEventCov A B T E F| ≤
      2 * crossConstant c t * b * e * p := by
  refine (pairedEventCov_cross_change h.lower hc ht (h'.lower.posDef hc).posSemidef
    h.enlarged h'.enlarged hm hn hf hu hv hb hs hs' he hd).trans_eq ?_
  unfold crossConstant
  ring

theorem CrossDomain.entry_change (h : CrossDomain A B R c t) (h' : CrossDomain A B T c t)
    (hc : 0 < c) (ht : 1 < t)
    (hm : MeasurableSet E) (hn : MeasurableSet F) (hf : ∀ x, -x ∈ F ↔ x ∈ F)
    (hu : (centeredArrayLaw D A).real E ≤ p) (hv : (centeredArrayLaw D B).real F ≤ p)
    (he : ∀ i j, |R i j - T i j| ≤ e) (he' : 0 ≤ e) :
    |pairedEventCov A B R E F - pairedEventCov A B T E F| ≤
      2 * crossConstant c t * (crossSize T + Fintype.card (I × J) * e) *
        (Fintype.card (I × J) * e) * p := by
  have hd := crossSize_of_entry (R := R - T) he
  have hb := crossSize_nonneg T
  have hs := (crossSize_add_bound (R := R) (T := T)).trans (add_le_add le_rfl hd)
  exact h.change h' hc ht hm hn hf hu hv (by positivity)
    ((crossSize_bound R).mono (crossSize_nonneg R) hs)
    ((crossSize_bound T).mono hb (le_add_of_nonneg_right (by positivity)))
    (by positivity) ((crossSize_bound _).mono (crossSize_nonneg _) hd)

theorem CrossDomain.interaction (h : CrossDomain A B R c t)
    (h' : ∀ i j, CrossDomain A B (Matrix.single i j (R i j)) c t)
    (hc : 0 < c) (ht : 1 < t)
    (hm : MeasurableSet E) (hn : MeasurableSet F) (hf : ∀ x, -x ∈ F ↔ x ∈ F)
    (hu : (centeredArrayLaw D A).real E ≤ p) (hv : (centeredArrayLaw D B).real F ≤ p) :
    |pairedEventCov A B R E F -
      ∑ a : I × J, pairedEventCov A B (Matrix.single a.1 a.2 (R a.1 a.2)) E F| ≤
      crossConstant c t * crossInteraction R * p := by
  have hh := pairedEventCov_interaction h.lower hc ht h.enlarged (cross_entry_sum R)
    (fun a ↦ ((h' a.1 a.2).lower.posDef hc).posSemidef)
    (fun a ↦ (h' a.1 a.2).enlarged) hm hn hf hu hv
    (fun a ↦ abs_nonneg (R a.1 a.2)) (fun a ↦ single_euclideanBound _ _ _)
  refine hh.trans_eq ?_
  unfold crossConstant crossInteraction crossSize
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ ↦ by ring

theorem CrossDomain.single_change {i : I} {j : J} {x y : ℝ}
    (h : CrossDomain A B (Matrix.single i j x) c t)
    (h' : CrossDomain A B (Matrix.single i j y) c t) (hc : 0 < c) (ht : 1 < t)
    (hm : MeasurableSet E) (hn : MeasurableSet F) (hf : ∀ z, -z ∈ F ↔ z ∈ F)
    (hu : (centeredArrayLaw D A).real E ≤ p) (hv : (centeredArrayLaw D B).real F ≤ p) :
    |pairedEventCov A B (Matrix.single i j x) E F - pairedEventCov A B (Matrix.single i j y) E F| ≤
      2 * crossConstant c t * (|y| + |x - y|) * |x - y| * p := by
  have hb : |x| ≤ |y| + |x - y| := by
    have h1 := abs_add_le y (x - y)
    rwa [add_comm, sub_add_cancel] at h1
  refine h.change h' hc ht hm hn hf hu hv (by positivity)
    ((single_euclideanBound _ _ _).mono (abs_nonneg _) hb)
    ((single_euclideanBound _ _ _).mono (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg _)))
    (abs_nonneg _) ?_
  rw [single_sub_single]
  exact single_euclideanBound _ _ _

end ELU
