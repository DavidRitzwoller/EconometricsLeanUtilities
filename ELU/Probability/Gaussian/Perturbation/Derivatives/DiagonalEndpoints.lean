/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Analysis.Inequalities.EndpointTaylor
public import ELU.Probability.Gaussian.Perturbation.Derivatives.DiagonalCovariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Endpoint estimates for diagonal likelihood changes

Adding an exponential floor to the event probability lets the relative
derivative bound be used even on a null event.
-/

@[expose] public section
open Real MeasureTheory Set
namespace ELU

variable {I : Type*} [Fintype I] {p : I → ℝ} {U : ℝ → I → ℝ}
  {A : Set (I → ℝ)} {M L : ℝ}

theorem diagonalProb_endpoints (hA : MeasurableSet A)
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, 0 < U t i)
    (hp : ∀ y i, HasDerivAt (fun a ↦ U a i) (p i) y) (hm : 0 ≤ M)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, |p i / U t i| ≤ M) (hL : 1 ≤ L) :
    let a := 4 * M * quadraticLevel (Fintype.card I) L
    let P := diagonalProb A (U 0) + diagonalProb A (U 1) + 2 * exp (-L)
    |diagonalProb A (U 1) - diagonalProb A (U 0)| ≤ exp 1 * a * P ∧
    |diagonalProb A (U 1) - diagonalProb A (U 0) - diagonalMean A (U 0) p| ≤
      3 * exp 1 * a ^ 2 * P := by
  let r := quadraticLevel (Fintype.card I) L
  have hl : 0 < r := quadraticLevel_pos _ (by linarith)
  have hpos (t : ℝ) : 0 < diagonalProb A (U t) + exp (-L) :=
    add_pos_of_nonneg_of_pos measureReal_nonneg (exp_pos _)
  have hb : 41 * M ^ 2 * r ^ 2 ≤ 3 * (4 * M * r) ^ 2 := by
    linarith only [sq_nonneg (M * r)]
  have ht := endpoint_taylor (F := fun t ↦ diagonalProb A (U t) + exp (-L))
    (G := fun t ↦ diagonalMean A (U t) p) (H := fun t ↦ diagonalSecond A (U t) p)
    (by positivity : 0 ≤ 4 * M * r)
    (fun t h ↦ (hasDerivAt_diagonalProb (hu t h) hp hA).add_const _)
    (fun t h ↦ hasDerivAt_diagonalMean (hu t h) hp hA) (fun t _ ↦ hpos t)
    (fun t h ↦ diagonalMean_bound A (hu t h) hm (hs t h) hL)
    (fun t h ↦ (diagonalSecond_bound A (hu t h) hm (hs t h) hL).trans
      (mul_le_mul_of_nonneg_right hb (hpos t).le))
  rw [add_sub_add_right_eq_sub, show diagonalProb A (U 0) + exp (-L) +
    (diagonalProb A (U 1) + exp (-L)) =
      diagonalProb A (U 0) + diagonalProb A (U 1) + 2 * exp (-L) by ring] at ht
  exact ht

end ELU
