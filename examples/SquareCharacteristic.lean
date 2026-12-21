import ELU.Probability.Gaussian.CharacteristicFunctions.SquareCharacteristic
import ELU.Probability.Gaussian.CharacteristicFunctions.QuadraticDeterminant
import ELU.Algebra.Matrices.QuadraticSpectrum

open ELU Matrix MeasureTheory ProbabilityTheory

-- Include the zero frequency and all negative frequencies.
example (t : ℝ) :
    (∫ x, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ) ^ 2) ∂gaussianReal 0 1) ≠ 0 := by
  intro h
  have ht := gaussian_square_characteristic t
  simp [h] at ht

-- A variance lower bound supplies decay of the determinant factor.
example {I : Type*} [Fintype I] [DecidableEq I] {A M : Matrix I I ℝ}
    (hm : M.PosSemidef) (ha : A.IsHermitian) {v : ℝ} (hv : v ≤ (M * A * M * A).trace) :
    1 + 4 * v ≤ ‖quadraticDet M A‖ ^ 2 := by
  obtain ⟨_,_,hl,hd,-⟩ := covariance_diagonalization hm ha
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv (by norm_num))).trans
    (quadraticDet_sq_lower hl hd)
