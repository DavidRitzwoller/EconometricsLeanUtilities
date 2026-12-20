module

import ELU.Probability.TripleProjection
import Mathlib.Tactic.NormNum

open ELU Finset

example (g : Fin 2 → Fin 2 → ℝ) :
    (∑ p ∈ orderedTriples 2, g p.2.1 p.2.2) = 0 := by
  rw [orderedTriples_pair le_rfl]
  norm_num

example : (∑ p ∈ orderedTriples 4, if p.2.1 = 0 ∧ p.2.2 = 1 then (3 : ℝ) else 0) = 6 := by
  rw [orderedTriples_pair (by decide : 2 ≤ 4)
    (fun j k ↦ if j = 0 ∧ k = 1 then 3 else 0)]
  norm_num [Fin.sum_univ_succ]
