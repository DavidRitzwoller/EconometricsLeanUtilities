/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Literature.Isserlis.Theorem
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Fourth and sixth moments of centered Gaussian variables

The fourth mixed moment has three pairings. The scalar recursion has
one identical term per choice of partner for the first position.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset
namespace ELU

variable {Ω I : Type*} [MeasurableSpace Ω] [Finite I] {μ : Measure Ω}

/-- Wick's fourth-moment identity, also when labels coincide. -/
theorem gaussian_fourth_mixed {X : Ω → I → ℝ} (h : HasGaussianLaw X μ)
    (hm : ∀ i, (∫ ω, X ω i ∂μ) = 0) (i j k l : I) :
    (∫ ω, X ω i * X ω j * X ω k * X ω l ∂μ) =
      cov[fun ω ↦ X ω i, fun ω ↦ X ω j; μ] * cov[fun ω ↦ X ω k, fun ω ↦ X ω l; μ] +
      cov[fun ω ↦ X ω i, fun ω ↦ X ω k; μ] * cov[fun ω ↦ X ω j, fun ω ↦ X ω l; μ] +
      cov[fun ω ↦ X ω i, fun ω ↦ X ω l; μ] * cov[fun ω ↦ X ω j, fun ω ↦ X ω k; μ] := by
  let := Fintype.ofFinite I
  have := h.isProbabilityMeasure
  have hc (a b : I) : (∫ ω, X ω a * X ω b ∂μ) =
      cov[fun ω ↦ X ω a, fun ω ↦ X ω b; μ] := by
    rw [covariance_eq_sub (h.eval a).memLp_two (h.eval b).memLp_two, hm, zero_mul, sub_zero]
    rfl
  let f : Fin 3 → I := ![j, k, l]
  have he := gaussian_moment_recursion h hm i univ f
  have e0 : univ.erase (0 : Fin 3) = {1, 2} := by decide
  have e1 : univ.erase (1 : Fin 3) = {0, 2} := by decide
  have e2 : univ.erase (2 : Fin 3) = {0, 1} := by decide
  simp only [Fin.sum_univ_three, Fin.prod_univ_three, e0, e1, e2] at he
  simpa [f, mul_assoc, hc] using he

/-- The odd and even moment sequences each satisfy a two-step recursion. -/
theorem gaussian_moment_succ_succ {X : Ω → ℝ} (h : HasGaussianLaw X μ)
    (hm : μ[X] = 0) (n : ℕ) :
    (∫ ω, X ω ^ (n + 2) ∂μ) =
      (n + 1 : ℝ) * Var[X; μ] * ∫ ω, X ω ^ n ∂μ := by
  have hg : HasGaussianLaw (fun ω ↦ fun _ : Unit ↦ X ω) μ :=
    h.map (ContinuousLinearMap.pi fun _ : Unit ↦ ContinuousLinearMap.id ℝ ℝ)
  have he := gaussian_moment_recursion hg (fun _ ↦ hm) () (univ : Finset (Fin (n + 1)))
    (fun _ ↦ ())
  simp only [prod_const, card_univ, Fintype.card_fin, card_erase_of_mem (mem_univ _),
    Nat.add_sub_cancel, covariance_self h.aemeasurable, sum_const, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, ← pow_succ'] at he
  simpa only [mul_assoc] using he

theorem gaussian_fourth {X : Ω → ℝ} (h : HasGaussianLaw X μ) (hm : μ[X] = 0) :
    (∫ ω, X ω ^ 4 ∂μ) = 3 * Var[X; μ] ^ 2 := by
  have := h.isProbabilityMeasure
  rw [gaussian_moment_succ_succ h hm 2, gaussian_moment_succ_succ h hm 0]
  simp
  ring

theorem gaussian_sixth {X : Ω → ℝ} (h : HasGaussianLaw X μ) (hm : μ[X] = 0) :
    (∫ ω, X ω ^ 6 ∂μ) = 15 * Var[X; μ] ^ 3 := by
  rw [gaussian_moment_succ_succ h hm 4, gaussian_fourth h hm]
  norm_num
  ring

end ELU
