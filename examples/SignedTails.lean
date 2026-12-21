import ELU.Statistics.Selection.SignedTails
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open ELU

-- A signed increment at the smaller level need not be positive.
-- The three tail totals in decreasing order are 1, 1/2 and 1.
example {F : ℝ → ℝ} (hf : MonotoneOn F (Set.Ici 0)) (h0 : F 0 = 0)
    (h1 : ∀ t, 0 ≤ t → F t ≤ 1) :
    1 / 2 * F 1 - 1 / 2 * F 2 + F 3 ∈ Set.Icc (0 : ℝ) 1 := by
  let x (i : Fin 3) : ℝ := i + 1
  let w (i : Fin 3) : ℝ := if i = 1 then -1 / 2 else if i = 0 then 1 / 2 else 1
  have ht (t : ℝ) (_ : 0 ≤ t) :
      (∑ i, if t ≤ x i then w i else 0) ∈ Set.Icc (0 : ℝ) 1 := by
    norm_num [Fin.sum_univ_succ, x, w, Set.mem_Icc]
    split_ifs <;> constructor <;> linarith
  have h := signed_tail_monotone (fun i ↦ (by unfold x; positivity : 0 ≤ x i))
    ht hf h0 h1
  norm_num [Fin.sum_univ_succ, x, w, Set.mem_Icc] at h
  constructor <;> linarith [h.1, h.2]
