import ELU.Probability.Gaussian.Perturbation.PairedArrays.CrossEstimates
import ELU.Probability.Gaussian.Comparison.GramCovarianceContraction
import ELU.Probability.Gaussian.Perturbation.PairedArrays.PairedLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open ELU Real Matrix MeasureTheory

-- Two identity margins, coupled by a single correlation x. A common
-- probability bound p persists in the quadratic estimate for every d.
example {d : ℕ} (w : Fin d → ℝ) (δ : ℝ) (i j : Fin 2) {x p : ℝ} (hx : |x| ≤ 1 / 4)
    (hp : (centeredArrayLaw (Fin d) (1 : Matrix (Fin 2) (Fin 2) ℝ)).real
      (weightedGramEvent w δ 0 1) ≤ p) :
    let E := weightedGramEvent (I := Fin 2) w δ 0 1
    |pairedEventCov 1 1 (Matrix.single i j x) E E -
      pairedEventCov 1 1 (Matrix.single i j 0) E E| ≤ 16 * x ^ 2 * p := by
  intro E
  have h (y : ℝ) (hy : |y| ≤ 1 / 4) :
      CrossDomain 1 1 (Matrix.single i j y) (1 / 2) 2 := by
    refine ⟨(paired_single_lower i j y).mono (by linarith), ?_⟩
    rw [Matrix.smul_single, smul_eq_mul]
    exact ((paired_single_lower i j (2 * y)).posDef
      (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)).posSemidef
  have hE : MeasurableSet E := measurableSet_weightedGramEvent _ _ _ _
  have ht := (h x hx).single_change (h 0 (by norm_num)) (by norm_num) (by norm_num)
    hE hE (weightedGramEvent_even _ _ _ _) hp hp
  refine ht.trans_eq ?_
  rw [abs_zero, zero_add, sub_zero, mul_assoc _ |x| |x|, ← sq, sq_abs]
  norm_num [crossConstant]
