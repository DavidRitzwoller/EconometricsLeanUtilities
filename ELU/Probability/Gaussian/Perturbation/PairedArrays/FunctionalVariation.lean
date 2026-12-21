/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.PairedArrays.FunctionalDifference
import Mathlib.Tactic.Ring

/-!
# Combining marginal variations under a fixed Gaussian coupling
-/

@[expose] public section
open MeasureTheory Real Matrix
namespace ELU

variable {I J D : Type*} [Fintype I] [Fintype J] [Fintype D]
  [DecidableEq I] [DecidableEq J]
  {A : Matrix I I ℝ} {B : Matrix J J ℝ} {R : Matrix I J ℝ}
  {f f' h : (D → I → ℝ) → ℝ} {g g' k : (D → J → ℝ) → ℝ}
  {c r u p : ℝ}

noncomputable def marginalChangeConstant (c : ℝ) : ℝ := 8 * exp 1 / c ^ 2

noncomputable def marginalRemainderConstant (c : ℝ) : ℝ :=
  (24 * exp 1 + 16 * (exp 1) ^ 2) / c ^ 2

theorem marginalChangeConstant_nonneg (c : ℝ) : 0 ≤ marginalChangeConstant c := by
  unfold marginalChangeConstant
  positivity

theorem marginalRemainderConstant_nonneg (c : ℝ) : 0 ≤ marginalRemainderConstant c := by
  unfold marginalRemainderConstant
  positivity

theorem SpectralLower.functional_variation (hs : SpectralLower (pairedCov A B R) c)
    (hc : 0 < c) (hr : 0 ≤ r) (hb : EuclideanBound R r) (hp : 0 ≤ p)
    (hl : NoiseVariation (centeredArrayLaw D A) f f' h u p)
    (hm : NoiseVariation (centeredArrayLaw D B) g g' k u p)
    (hf : ∀ x, f (-x) = f x) (hg : ∀ y, g (-y) = g y) (hg' : ∀ y, g' (-y) = g' y) :
    let Δ := pairedFunctional A B R f' g' - pairedFunctional A B R f g
    let T := pairedFunctional A B R h g + pairedFunctional A B R f k
    |Δ| ≤ marginalChangeConstant c * r ^ 2 * u * p ∧
      |Δ - T| ≤ marginalRemainderConstant c * r ^ 2 * u ^ 2 * p := by
  have hps := (hs.posDef hc).posSemidef
  dsimp only
  constructor
  · rw [pairedFunctional_difference hps hl hm]
    refine (abs_add_le _ _).trans ((add_le_add
      (hs.functional_bound hc hr hb hl.change hm.final (.inr hg'))
      (hs.functional_bound hc hr hb hl.initial hm.change (.inl hf))).trans_eq ?_)
    unfold marginalChangeConstant
    calc
      _ = 8 * exp 1 / c ^ 2 * r ^ 2 * u * (√p) ^ 2 := by ring
      _ = _ := by rw [sq_sqrt hp]
  · rw [pairedFunctional_remainder hps hl hm]
    have hd : ∀ y, g' (-y) - g (-y) = g' y - g y := fun y ↦ by rw [hg', hg]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
      (hs.functional_bound hc hr hb hl.remainder hm.initial (.inr hg))
      (hs.functional_bound hc hr hb hl.initial hm.remainder (.inl hf))))
      (hs.functional_bound hc hr hb hl.change hm.change (.inr hd))).trans_eq ?_)
    unfold marginalRemainderConstant
    calc
      _ = (24 * exp 1 + 16 * exp 1 ^ 2) / c ^ 2 * r ^ 2 * u ^ 2 * (√p) ^ 2 := by ring
      _ = _ := by rw [sq_sqrt hp]

end ELU
