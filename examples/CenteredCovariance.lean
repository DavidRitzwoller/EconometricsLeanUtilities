import ELU.Algebra.Projections.CenteredCovariance
import ELU.Algebra.Projections.SpectralCubic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open ELU Matrix
open scoped Matrix

namespace IndependentCentering

noncomputable def M (n : ℕ) :=
  centeringMatrix n * (1 : Matrix (Fin n) (Fin n) ℝ) * (centeringMatrix n)ᵀ

-- Centering independent coordinates removes exactly one unit of trace.
example (n : ℕ) (hn : 0 < n) : (∑ i, M n i i) = (n : ℝ) - 1 := by
  unfold M
  rw [centered_trace]
  simp [Matrix.one_apply, hn.ne']

-- Distinct coordinates change from zero covariance to -1/n.
example {n : ℕ} (i j : Fin n) (hij : i ≠ j) : M n i j = -1 / n := by
  have he := centered_entry_sub (1 : Matrix (Fin n) (Fin n) ℝ) i j
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  simp [Matrix.one_apply, hij] at he
  unfold M
  rw [Matrix.mul_one, he]
  field_simp
  ring

-- The unit row-sum bound before centering controls the third matrix
-- power evaluated on each coordinate, despite singularity after centering.
example (n : ℕ) (i : Fin n) : (M n * M n * (M n)ᵀ) i i ≤ M n i i := by
  have h : (M n).PosSemidef := centering_posSemidef _ PosSemidef.one
  have hu (j : Fin n) : h.1.eigenvalues j ≤ 1 :=
    centering_eigenvalue_le (1 : Matrix (Fin n) (Fin n) ℝ) PosSemidef.one zero_le_one
      (by simp [Matrix.one_apply, apply_ite abs]) j
  simpa using cubic_diagonal_le h hu i

end IndependentCentering
