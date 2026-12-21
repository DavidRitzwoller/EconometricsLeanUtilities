/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.Derivatives.PairSign
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Diagonal score coefficients for two-row blocks
-/

@[expose] public section
open Matrix
namespace ELU

theorem single_variance_hermitian {I : Type*} [DecidableEq I] (i : I) (x : ℝ) :
    (Matrix.single i i x).IsHermitian := by
  rw [← Matrix.diagonal_single]
  exact isHermitian_diagonal _

theorem single_variance_unit {I : Type*} [DecidableEq I] (i j k : I) :
    |Matrix.single i i (1 : ℝ) j k| ≤ 1 := by
  rw [Matrix.single_apply]
  split <;> simp

theorem pair_diagonal_split (H : Matrix (Fin 2) (Fin 2) ℝ) :
    diagonal H.diag = H 0 0 • Matrix.single 0 0 (1 : ℝ) -
      (-H 1 1) • Matrix.single 1 1 (1 : ℝ) := by
  ext j k
  fin_cases j <;> fin_cases k <;> simp

theorem single_variance_smul {I : Type*} [DecidableEq I] (i : I) (t : ℝ) :
    (t • Matrix.single i i (1 : ℝ)).IsHermitian :=
  (single_variance_hermitian i _).smul (star_trivial t)

variable {D I J : Type*} [Fintype D]

theorem leftMarginalScore_components [Fintype J] [DecidableEq J] {u x : ℝ} {i : Fin 2} {j : J}
    {H : Matrix (Fin 2) (Fin 2) ℝ} {B : Matrix J J ℝ}
    {E : Set (D → Fin 2 → ℝ)} {F : Set (D → J → ℝ)}
    (h : (pairedCov (u • 1) B (Matrix.single i j x)).PosSemidef) (a : ℝ)
    (hm : MeasurableSet E) (hn : MeasurableSet F) (he : RowSignInvariant E)
    (hh : H.IsHermitian) :
    leftMarginalScore (u • 1) B (Matrix.single i j x) a E F H =
      ∑ l, H l l * leftMarginalScore (u • 1) B (Matrix.single i j x) a E F
        (Matrix.single l l 1) := by
  rw [leftMarginalScore_diagonal h a hm hn he hh, pair_diagonal_split,
    leftMarginalScore_sub h a hm hn (single_variance_smul _ _) (single_variance_smul _ _),
    leftMarginalScore_smul, leftMarginalScore_smul, Fin.sum_univ_two]
  ring

theorem rightMarginalScore_components [Fintype I] [DecidableEq I] {u x : ℝ} {i : I} {j : Fin 2}
    {A : Matrix I I ℝ} {K : Matrix (Fin 2) (Fin 2) ℝ}
    {E : Set (D → I → ℝ)} {F : Set (D → Fin 2 → ℝ)}
    (h : (pairedCov A (u • 1) (Matrix.single i j x)).PosSemidef) (a : ℝ)
    (hm : MeasurableSet E) (hn : MeasurableSet F) (hf : RowSignInvariant F)
    (hk : K.IsHermitian) :
    rightMarginalScore A (u • 1) (Matrix.single i j x) a E F K =
      ∑ l, K l l * rightMarginalScore A (u • 1) (Matrix.single i j x) a E F
        (Matrix.single l l 1) := by
  rw [rightMarginalScore_diagonal h a hm hn hf hk, pair_diagonal_split,
    rightMarginalScore_sub h a hm hn (single_variance_smul _ _) (single_variance_smul _ _),
    rightMarginalScore_smul, rightMarginalScore_smul, Fin.sum_univ_two]
  ring

end ELU
