/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.PairedArrays.PairedEvents
public import ELU.Probability.Gaussian.Perturbation.PairedArrays.SpectralLower
import Mathlib.Tactic.Ring

/-!
# Changing a Gaussian cross block with the margins fixed

The covariance estimates below have no factor growing with the
number of independent columns.
-/

@[expose] public section
open MeasureTheory Matrix Finset Real
namespace ELU

variable {I J D K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype D] [Fintype K] {A : Matrix I I ℝ} {B : Matrix J J ℝ} {R T : Matrix I J ℝ}
  {c t p b e : ℝ} {E : Set (D → I → ℝ)} {F : Set (D → J → ℝ)}

theorem pairedEventCov_cross_change (h : SpectralLower (pairedCov A B R) c)
    (hc : 0 < c) (ht : 1 < t)
    (hT : (pairedCov A B T).PosSemidef) (hr : (pairedCov A B (t • R)).PosSemidef)
    (ht' : (pairedCov A B (t • T)).PosSemidef)
    (hm : MeasurableSet E) (hn : MeasurableSet F) (hf : ∀ x, -x ∈ F ↔ x ∈ F)
    (hu : (centeredArrayLaw D A).real E ≤ p) (hv : (centeredArrayLaw D B).real F ≤ p)
    (hb : 0 ≤ b) (hs : EuclideanBound R b) (hs' : EuclideanBound T b)
    (he : 0 ≤ e) (hd : EuclideanBound (R - T) e) :
    |pairedEventCov A B R E F - pairedEventCov A B T E F| ≤
      2 / (1 - t⁻¹) * (b / c) * (e / c) * p := by
  classical
  obtain ⟨P⟩ := h.left.whitening hc
  obtain ⟨Q⟩ := h.right.whitening hc
  have ht0 := zero_lt_one.trans ht
  have ha := (h.left.posDef hc).posSemidef
  have hh := (h.right.posDef hc).posSemidef
  have hu' := ((P.restoreLaw D ha).measureReal_preimage hm.nullMeasurableSet).trans_le hu
  have hv' := ((Q.restoreLaw D hh).measureReal_preimage hn.nullMeasurableSet).trans_le hv
  rw [pairedEventCov_transfer P Q (h.posDef hc).posSemidef hm hn,
    pairedEventCov_transfer P Q hT hm hn]
  refine eventTransfer_change _ _ (fun x ↦ by simp only [Set.mem_preimage, restoreRows_neg, hf])
    hu' hv' _ _ (inv_pos.mpr ht0).le (inv_lt_one_of_one_lt₀ ht)
    (standardCross_strict D P Q ht0 hr) (standardCross_strict D P Q ht0 ht')
    (div_nonneg hb hc.le) (standardCross_bound D P Q hc hs) (standardCross_bound D P Q hc hs')
    (div_nonneg he hc.le) ?_
  rw [← standardCross_sub]
  exact standardCross_bound D P Q hc hd

theorem pairedEventCov_interaction (h : SpectralLower (pairedCov A B R) c)
    (hc : 0 < c) (ht : 1 < t) (hr : (pairedCov A B (t • R)).PosSemidef)
    {U : K → Matrix I J ℝ} (hs : R = ∑ k, U k)
    (hU : ∀ k, (pairedCov A B (U k)).PosSemidef)
    (hU' : ∀ k, (pairedCov A B (t • U k)).PosSemidef)
    (hm : MeasurableSet E) (hn : MeasurableSet F) (hf : ∀ x, -x ∈ F ↔ x ∈ F)
    (hu : (centeredArrayLaw D A).real E ≤ p) (hv : (centeredArrayLaw D B).real F ≤ p)
    {u : K → ℝ} (hb : ∀ k, 0 ≤ u k) (hd : ∀ k, EuclideanBound (U k) (u k)) :
    |pairedEventCov A B R E F - ∑ k, pairedEventCov A B (U k) E F| ≤
      1 / (1 - t⁻¹) * (∑ k, u k / c * (((∑ j, u j) - u k) / c)) * p := by
  classical
  obtain ⟨P⟩ := h.left.whitening hc
  obtain ⟨Q⟩ := h.right.whitening hc
  have ht0 := zero_lt_one.trans ht
  have ha := (h.left.posDef hc).posSemidef
  have hh := (h.right.posDef hc).posSemidef
  have hu' := ((P.restoreLaw D ha).measureReal_preimage hm.nullMeasurableSet).trans_le hu
  have hv' := ((Q.restoreLaw D hh).measureReal_preimage hn.nullMeasurableSet).trans_le hv
  rw [pairedEventCov_transfer P Q (h.posDef hc).posSemidef hm hn]
  simp_rw [fun k ↦ pairedEventCov_transfer P Q (hU k) hm hn]
  refine eventTransfer_interaction _ _
    (fun x ↦ by simp only [Set.mem_preimage, restoreRows_neg, hf]) hu' hv' _ _
    (inv_pos.mpr ht0).le (inv_lt_one_of_one_lt₀ ht) (standardCross_strict D P Q ht0 hr)
    (by rw [hs, standardCross_sum]) (fun k ↦ standardCross_strict D P Q ht0 (hU' k))
    (fun k ↦ div_nonneg (hb k) hc.le) (fun k ↦ standardCross_bound D P Q hc (hd k))
    (fun k ↦ div_nonneg (sub_nonneg.mpr (single_le_sum (fun i _ ↦ hb i) (mem_univ k))) hc.le)
    (fun k ↦ ?_)
  rw [← standardCross_sub]
  exact standardCross_bound D P Q hc (EuclideanBound.omit_component hs hb hd k)

end ELU
