/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.Derivatives.PairedReflection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Removing off-diagonal scores when one row carries the cross correlation
-/

@[expose] public section
open MeasureTheory Matrix
namespace ELU

variable {D I J : Type*} [Fintype D]

/-- Fix the selected row and reverse the other row. -/
def pairSign (i k : Fin 2) : ℝ := if i = k then 1 else -1

theorem pairSign_sq (i k : Fin 2) : pairSign i k ^ 2 = 1 := by
  unfold pairSign
  split <;> norm_num

theorem pairSign_cov (i : Fin 2) (u : ℝ) (j k : Fin 2) :
    pairSign i j * (u • (1 : Matrix (Fin 2) (Fin 2) ℝ)) j k * pairSign i k =
      (u • (1 : Matrix (Fin 2) (Fin 2) ℝ)) j k := by
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [mul_left_comm, mul_assoc, signRows_identity (pairSign_sq i)]

theorem pairSign_offDiagonal (i : Fin 2) (H : Matrix (Fin 2) (Fin 2) ℝ) (j k : Fin 2) :
    pairSign i j * (H - diagonal H.diag) j k * pairSign i k = -(H - diagonal H.diag) j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [pairSign]

theorem leftMarginalScore_diagonal [Fintype J] [DecidableEq J] {u x : ℝ} {i : Fin 2} {j : J}
    {H : Matrix (Fin 2) (Fin 2) ℝ} {B : Matrix J J ℝ}
    {E : Set (D → Fin 2 → ℝ)} {F : Set (D → J → ℝ)}
    (h : (pairedCov (u • 1) B (Matrix.single i j x)).PosSemidef) (a : ℝ)
    (hm : MeasurableSet E) (hn : MeasurableSet F) (he : RowSignInvariant E)
    (hh : H.IsHermitian) :
    leftMarginalScore (u • 1) B (Matrix.single i j x) a E F H =
      leftMarginalScore (u • 1) B (Matrix.single i j x) a E F (diagonal H.diag) := by
  have hr (k l) : pairSign i k * Matrix.single i j x k l = Matrix.single i j x k l := by
    by_cases ht : i = k
    · simp [pairSign, ht]
    · simp [ht]
  have hz := leftMarginalScore_zero h (pairSign_cov i u) hr (pairSign_sq i)
    (pairSign_offDiagonal i H) a hm hn he
  rw [leftMarginalScore_sub h a hm hn hh (isHermitian_diagonal _)] at hz
  exact sub_eq_zero.mp hz

theorem rightMarginalScore_diagonal [Fintype I] [DecidableEq I] {u x : ℝ} {i : I} {j : Fin 2}
    {A : Matrix I I ℝ} {K : Matrix (Fin 2) (Fin 2) ℝ}
    {E : Set (D → I → ℝ)} {F : Set (D → Fin 2 → ℝ)}
    (h : (pairedCov A (u • 1) (Matrix.single i j x)).PosSemidef) (a : ℝ)
    (hm : MeasurableSet E) (hn : MeasurableSet F) (hf : RowSignInvariant F)
    (hk : K.IsHermitian) :
    rightMarginalScore A (u • 1) (Matrix.single i j x) a E F K =
      rightMarginalScore A (u • 1) (Matrix.single i j x) a E F (diagonal K.diag) := by
  have hr (k l) : Matrix.single i j x k l * pairSign j l = Matrix.single i j x k l := by
    by_cases ht : j = l
    · simp [pairSign, ht]
    · simp [ht]
  have hz := rightMarginalScore_zero h (pairSign_cov j u) hr (pairSign_sq j)
    (pairSign_offDiagonal j K) a hm hn hf
  rw [rightMarginalScore_sub h a hm hn hk (isHermitian_diagonal _)] at hz
  exact sub_eq_zero.mp hz

end ELU
