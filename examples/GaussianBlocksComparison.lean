import ELU.Probability.Gaussian.Comparison.GaussianBlockComparison
import ELU.Probability.Gaussian.Moments.GaussianFourthSum

open ELU MeasureTheory Matrix

-- Two rows and one column. Both variances increase by a twentieth.
example (δ : ℝ) :
    |weightedGramCov (1 : Unit → ℝ) δ (diagonal (fun _ ↦ 21 / 20)) (0 : Fin 2) 1 0 0 -
      weightedGramCov (1 : Unit → ℝ) δ 1 (0 : Fin 2) 1 0 0| ≤ 9 / 20 := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal (fun _ ↦ 21 / 20)
  have hl (x : Fin 2 → ℝ) :
      1 * (∑ i, x i ^ 2) ≤ ∑ i, ∑ j, x i * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j * x j := by
    simp [Matrix.one_apply, mul_ite, ite_mul, sq]
  have hd (i j : Fin 2) : |B i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 1 / 20 := by
    by_cases h : i = j <;> norm_num [B, diagonal_apply, Matrix.one_apply, h]
  have hb : B.IsHermitian := isHermitian_diagonal _
  have h := centeredArrayLaw_eventCov isHermitian_one hb hl (by norm_num) hd
    (by norm_num) (measurableSet_weightedGramEvent (1 : Unit → ℝ) δ 0 1)
    (measurableSet_weightedGramEvent (1 : Unit → ℝ) δ 0 0)
  exact h.trans (by norm_num)

-- A standard normal product gives a bound of three times dimension squared.
example {I : Type*} [Fintype I] [DecidableEq I] :
    (∑ i : I, ∑ j, ∑ k, ∑ l,
      |∫ x, (x i * x j) * (x k * x l) ∂diagonalNormal 1|) ≤
      3 * (Fintype.card I : ℝ) ^ 2 := by
  have h := gaussianVector_diagonal (v := (1 : I → ℝ)) (fun i ↦ zero_le_one)
  simpa using h.fourth_sum (D := 1) (by intro i; simp [diagonal_apply, apply_ite abs])
