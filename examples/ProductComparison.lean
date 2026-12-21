import ELU.Analysis.Inequalities.ProductComparison
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open ELU Finset

-- Perturb a product of signed numbers bounded by one by allowing up to
-- one half of absolute error per coordinate, with no positive lower bound.
example {m : ℕ} (a b : Fin m → ℝ) (hb : ∀ i, |b i| ≤ 1)
    (he : ∀ i, |a i - b i| ≤ 1 / 2) :
    |(∏ i, a i) - ∏ i, b i| ≤ 2 ^ m * (m / 4 : ℝ) := by
  have ha (i : Fin m) : ‖a i‖ ≤ 2 := by
    rw [Real.norm_eq_abs]
    have ht := abs_sub_le (a i) (b i) 0
    rw [sub_zero, sub_zero] at ht
    linarith [he i, hb i]
  have hh := norm_prod_sub_prod_le a b (fun _ ↦ 2) (fun _ ↦ 1 / 4) ha
    (fun i ↦ by rw [Real.norm_eq_abs]; linarith [hb i]) (fun _ ↦ by norm_num)
    (fun i ↦ by rw [Real.norm_eq_abs]; linarith [he i]) univ
  simp only [Real.norm_eq_abs, prod_const, card_univ, Fintype.card_fin, sum_const,
    nsmul_eq_mul] at hh
  exact hh.trans_eq (by ring)
