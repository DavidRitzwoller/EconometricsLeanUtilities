import ELU.Literature.GaussianTV.Theorem

open ELU MeasureTheory Real Matrix

example (I : Type*) [Fintype I] : GaussianTVUpper I := gaussian_tv_upper I

-- A single variance increases by a quarter, with the other held constant.
example (A : Set (Fin 2 → ℝ)) (ha : MeasurableSet A) :
    |(diagonalNormal ![1, 5 / 4]).real A - (diagonalNormal 1).real A| ≤ 3 / 8 := by
  have h := gaussian_tv_upper (Fin 2) ![1, 5 / 4]
    (by intro i; fin_cases i <;> norm_num) A ha
  refine h.trans ?_
  have hs : √(16 : ℝ) = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [Fin.sum_univ_two, Real.sqrt_div, hs]
