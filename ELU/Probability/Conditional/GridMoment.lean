/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Asymptotics.StochasticOrder.StochasticMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous moment bounds on a fixed finite grid
-/

@[expose] public section
open Filter MeasureTheory Real
namespace ELU

variable {T J : Type*} [Nonempty J] {Ω : T → Type*}
  [∀ i, MeasurableSpace (Ω i)] {μ : (i : T) → Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter T}
  {X : (i : T) → J → Ω i → ℝ} {a b : T → J → ℝ} {ε C β : ℝ}

/-- A common multiplier on a positive error scale. A separate scale
with prescribed coefficient can be retained if its expected contribution
is small enough. The grid size is independent of the array index. -/
theorem grid_moment_bound [Fintype J] (he : 0 < ε) (hc : 0 ≤ C) (hb : 0 ≤ β)
    (h : ∀ᶠ i in l, ∀ j, 0 < a i j ∧ 0 ≤ b i j ∧ (∀ ω, 0 ≤ X i j ω) ∧
      Integrable (X i j) (μ i) ∧
      (∫ ω, X i j ω ∂μ i) ≤ ε / Fintype.card J * β ^ 2 * b i j ^ 2 + C * a i j ^ 2) :
    ∃ K : ℝ, 0 < K ∧ EventBound μ l ε (fun i ω ↦ ∀ j,
      X i j ω ≤ (β * b i j + K * a i j) ^ 2) := by
  let u := ε / Fintype.card J
  have hu : 0 < u := div_pos he (by exact_mod_cast Fintype.card_pos)
  let K := √((C + 1) / u)
  have hk : 0 < K := sqrt_pos.mpr (by positivity)
  have hK : C ≤ u * K ^ 2 := by
    unfold K
    rw [sq_sqrt (by positivity), mul_div_cancel₀ _ hu.ne']
    linarith
  refine ⟨K,hk,eventBound_all (P := fun j i ω ↦ X i j ω ≤ (β * b i j + K * a i j) ^ 2) ?_⟩
  intro j
  refine eventBound_markov (a := fun i ↦ (β * b i j + K * a i j) ^ 2) (X := fun i ↦ X i j)
    ?_ ?_ ?_ ?_
  · filter_upwards [h] with i hi
    exact sq_pos_of_pos (add_pos_of_nonneg_of_pos (mul_nonneg hb (hi j).2.1)
      (mul_pos hk (hi j).1))
  · exact h.mono fun i hi ↦ ae_of_all _ (hi j).2.2.1
  · exact h.mono fun i hi ↦ (hi j).2.2.2.1
  filter_upwards [h] with i hi
  obtain ⟨ha,hb',_,_,ht⟩ := hi j
  refine ht.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_right hK (sq_nonneg _))).trans ?_)
  change u * β ^ 2 * b i j ^ 2 + u * K ^ 2 * a i j ^ 2 ≤ u * (β * b i j + K * a i j) ^ 2
  linarith only [show 0 ≤ u * β * b i j * K * a i j by positivity]

theorem grid_square_bound [Finite J] (he : 0 < ε) (hc : 0 ≤ C)
    (h : ∀ᶠ i in l, ∀ j, 0 < a i j ∧ (∀ ω, 0 ≤ X i j ω) ∧
      Integrable (X i j) (μ i) ∧ (∫ ω, X i j ω ∂μ i) ≤ C * a i j ^ 2) :
    ∃ K : ℝ, 0 < K ∧ EventBound μ l ε (fun i ω ↦ ∀ j, X i j ω ≤ (K * a i j) ^ 2) := by
  let := Fintype.ofFinite J
  have ht := grid_moment_bound (X := X) (a := a) (b := fun _ _ ↦ 0) (μ := μ)
    (l := l) he hc (le_refl (0 : ℝ)) (h.mono fun i hi j ↦ by
      simpa using And.intro (hi j).1 (hi j).2)
  simpa only [zero_mul, zero_add] using ht

end ELU
