import ELU.Analysis.MatchCoefficient
import ELU.Analysis.MatchingTrace

open ELU Real
open scoped BigOperators

-- A single edge. At every order the coefficient is exact.
example (j : ℕ) :
    matchCoeff (Fin 1) j
      (purePower (fun _ : Unit × (Fin 1 ⊕ Fin 1) ↦ 1) (j + j)) =
    1 / (j.factorial : ℝ) := by
  let : Nonempty (Pairing (Fin 1) (Fin 1 ⊕ Fin 1)) := ⟨.refl _⟩
  rw [matchCoeff_pure]
  simp [matchForm]

-- With arbitrary copies of four vertices, a centered signal has
-- expected matching form minus one sixth of its squared norm.
example {D : Type*} [Fintype D] (t : D × (Fin 2 ⊕ Fin 2) → ℝ)
    (ht : ∀ d, ∑ i, t (d, i) = 0) :
    (𝔼 e : Pairing (Fin 2) (Fin 2 ⊕ Fin 2), matchForm e t) = -(∑ p, t p ^ 2) / 6 := by
  let : Nonempty (Pairing (Fin 2) (Fin 2 ⊕ Fin 2)) := ⟨.refl _⟩
  rw [matchForm_center_mean (Fin 2) t ht]
  norm_num
