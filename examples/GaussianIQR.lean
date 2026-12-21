import ELU.Statistics.EmpiricalDistributions.GaussianIQR
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

open ELU

-- With repeated observations the empirical generalized inverse keeps the
-- full mass at each endpoint, even if the level hits a jump exactly.
example : empiricalQuantile ![(0 : ℝ),0,1,1] (1 / 2) = 0 := by
  apply le_antisymm
  · apply empiricalQuantile_le (by norm_num)
    simp only [empiricalCDF, Fin.sum_univ_succ]
    norm_num
  · apply le_csInf (empiricalQuantile_nonempty _ (by norm_num))
    intro x hx
    by_contra! hn
    have h : empiricalCDF ![(0 : ℝ),0,1,1] x = 0 := by
      apply empiricalCDF_zero
      intro i
      fin_cases i <;> simp <;> linarith
    change 1 / 2 ≤ empiricalCDF ![(0 : ℝ),0,1,1] x at hx
    rw [h] at hx
    norm_num at hx
