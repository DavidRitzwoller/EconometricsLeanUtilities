module

import ELU.Algebra.Centering
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Small examples for reading the centering definitions

These are checked examples, not substitutes for the general theorems.
-/

open scoped BigOperators
open ELU

-- A single observation is its own sample mean.
example (x : Fin 1 → ℝ) : sampleMean x = x 0 := by
  simp [sampleMean]

-- A constant vector becomes the zero vector after centering.
example {n : ℕ} (hn : 0 < n) (c : ℝ) :
    center (fun _ : Fin n ↦ c) = fun _ ↦ 0 := by
  funext i
  simp only [center, sampleMean_const hn, sub_self]

-- The vector (0, 1) has sample mean 1/2 and centered entries (-1/2, 1/2).
example : sampleMean ![0, 1] = (1 / 2 : ℝ) := by
  norm_num [sampleMean, Fin.sum_univ_two]

example : center ![0, 1] = ![(-1 / 2 : ℝ), 1 / 2] := by
  ext i
  fin_cases i <;> norm_num [center, sampleMean, Fin.sum_univ_two]
