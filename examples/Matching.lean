import ELU.Algebra.Permutations.UniformMatching

open ELU Real
open scoped BigOperators

-- With arbitrary copies of four vertices, a centered signal has
-- expected matching form minus one sixth of its squared norm.
example {D : Type*} [Fintype D] (t : D × (Fin 2 ⊕ Fin 2) → ℝ)
    (ht : ∀ d, ∑ i, t (d, i) = 0) :
    (𝔼 e : Pairing (Fin 2) (Fin 2 ⊕ Fin 2), matchForm e t) = -(∑ p, t p ^ 2) / 6 := by
  let : Nonempty (Pairing (Fin 2) (Fin 2 ⊕ Fin 2)) := ⟨.refl _⟩
  rw [matchForm_center_mean (Fin 2) t ht]
  norm_num
