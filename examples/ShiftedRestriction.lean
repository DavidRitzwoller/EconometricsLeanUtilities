import ELU.Probability.Gaussian.Arrays.ShiftedRestriction

open ELU MeasureTheory

-- Under the same mean, ignoring the first row is a
-- deterministic operation on observed data.
example {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (h : A.PosSemidef) (m : Unit → ℝ) {E : Set (Unit → Fin n → ℝ)} (he : MeasurableSet E) :
    (shiftedArrayLaw (A.submatrix Fin.succ Fin.succ) m).real E =
      (shiftedArrayLaw A m).real {y | (fun d i ↦ y d i.succ) ∈ E} :=
  shiftedArrayLaw_restrict_real h m Fin.succ he
