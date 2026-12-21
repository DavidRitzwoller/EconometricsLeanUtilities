module

import ELU.Algebra.Residualization
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Residualization examples and boundary checks

These compiled examples witness that the positive-denominator assumptions are
satisfiable, illustrate the actual projection correction, and distinguish
treatment variation from positive residual exposure variation.
-/

open scoped BigOperators
open ELU

-- Binary treatment with two untreated observations and one treated observation.
example : 0 < ∑ i, (center ![(0 : ℝ), 0, 1] i) ^ 2 := by
  norm_num [center, sampleMean, Fin.sum_univ_succ]

-- Exposure (0, 1, 2) loses its mean and a nonzero treatment component.
example : residualize ![(0 : ℝ), 1, 2] ![0, 0, 1] = ![-1 / 2, 1 / 2, 0] := by
  ext i
  fin_cases i <;> norm_num [residualize, center, sampleMean, Fin.sum_univ_succ]

-- This example has positive residual exposure variation as well.
example : ∑ i, (residualize ![(0 : ℝ), 1, 2] ![0, 0, 1] i) ^ 2 = 1 / 2 := by
  norm_num [residualize, center, sampleMean, Fin.sum_univ_succ]

-- Treatment variation alone does not make the residual exposure denominator positive.
-- When the exposure equals treatment, residual exposure is identically zero.
example : residualize ![(0 : ℝ), 0, 1] ![0, 0, 1] = ![0, 0, 0] := by
  ext i
  fin_cases i <;> norm_num [residualize, center, sampleMean, Fin.sum_univ_succ]

-- For constant treatment, Lean's total division convention returns centered exposure.
-- This states the definition's boundary behavior, not uniqueness of a regression fit.
example {n : ℕ} (hn : 0 < n) (d : Fin n → ℝ) (c : ℝ) :
    residualize d (fun _ ↦ c) = center d := by
  funext i
  simp [residualize, center, sampleMean_const hn]
