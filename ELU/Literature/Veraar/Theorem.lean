/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module


public import ELU.Literature.Veraar.Statement
public import ELU.Literature.Janson.Theorem
import Mathlib.Tactic.Ring

/-!
# Even contraction by vanishing of degrees zero and one
-/

@[expose] public section
open MeasureTheory
open scoped RealInnerProductSpace
namespace ELU

variable {I J Ω : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → I → ℝ} {Y : Ω → J → ℝ}
  {S : Matrix I J ℝ}

theorem StandardCoupling.even_right (h : StandardCoupling μ X Y S)
    (f : WhiteL2 I) (g : WhiteL2 J) (hg : ⟪wickVector (0 : J → ℝ), g⟫ = 0)
    (he : whiteReflection J g = g) {r : ℝ} (hr : 0 ≤ r) (hb : EuclideanBound S r) :
    |⟪gaussianPullback h.fst f, gaussianPullback h.snd g⟫| ≤ r ^ 2 * ‖f‖ * ‖g‖ := by
  have hm : EuclideanBound S (min r 1) := by
    rcases le_total r 1 with ha|ha
    · rwa [min_eq_left ha]
    rw [min_eq_right ha]
    exact h.bound
  have hx (m : ℕ) (h' : m < 2) : gaussianTransform J g m = 0 := by
    change gaussianCoeff J m g = 0
    rcases (show m = 0 ∨ m = 1 by omega) with rfl|rfl
    · rw [gaussianCoeff_zero, hg, zero_smul]
    exact gaussianCoeff_odd he odd_one
  have hm0 := le_min hr zero_le_one
  have hn := tensorTransfer_norm_le h.bound hm0 (min_le_right _ _) hm hx
  rw [h.pairing]
  refine (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans ?_)
  rw [LinearIsometry.norm_map, LinearIsometry.norm_map, ← mul_assoc, mul_comm ‖f‖]
  have ht : min r 1 ≤ r := min_le_left _ _
  gcongr

/-- Veraar (2009), Corollary 3.5, the even bound. -/
theorem even_gaussian_contraction (Ω I J : Type*) [MeasurableSpace Ω] [Fintype I]
    [Fintype J] [DecidableEq I] [DecidableEq J] : EvenGaussianContraction Ω I J := by
  intro μ X Y S h f g hf hg he r hr hb
  rcases he with he|he
  · rw [real_inner_comm, mul_right_comm]
    exact h.swap.even_right g f hf he hr hb.transpose
  exact h.even_right f g hg he hr hb

end ELU
