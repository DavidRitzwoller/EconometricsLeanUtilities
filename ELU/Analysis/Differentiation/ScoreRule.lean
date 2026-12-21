/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

/-!
# A product rule for likelihood differentiation

Separate the score term due to the moving law from the derivative
of the integrand. The integrand may be a finite sum of products of
fixed statistics and smooth coefficients.
-/

@[expose] public section
open MeasureTheory Filter
open scoped Topology
namespace ELU

variable {Ω : Type*} [MeasurableSpace Ω] {μ : ℝ → Measure Ω}
  {S D E : Ω → ℝ} {F G : ℝ → Ω → ℝ} {x a : ℝ} {f : ℝ → ℝ}

/-- Differentiation rule at a point for a moving integral with score
`S` and integrand derivative `D`. -/
def ScoreRule (μ : ℝ → Measure Ω) (S : Ω → ℝ) (x : ℝ) (F : ℝ → Ω → ℝ) (D : Ω → ℝ) : Prop :=
  (∀ᶠ t in 𝓝 x, Integrable (F t) (μ t)) ∧
  Integrable (fun z ↦ S z * F x z + D z) (μ x) ∧
  HasDerivAt (fun t ↦ ∫ z, F t z ∂μ t) (∫ z, S z * F x z + D z ∂μ x) x

theorem ScoreRule.add (h : ScoreRule μ S x F D) (k : ScoreRule μ S x G E) :
    ScoreRule μ S x (fun t z ↦ F t z + G t z) (fun z ↦ D z + E z) := by
  have he (z : Ω) : S z * (F x z + G x z) + (D z + E z) =
      S z * F x z + D z + (S z * G x z + E z) := by ring
  unfold ScoreRule
  simp_rw [he]
  refine ⟨(h.1.and k.1).mono fun _ ht ↦ ht.1.add ht.2, h.2.1.add k.2.1, ?_⟩
  rw [integral_add h.2.1 k.2.1]
  refine (h.2.2.add k.2.2).congr_of_eventuallyEq ?_
  filter_upwards [h.1,k.1] with t ht kt
  exact integral_add ht kt

theorem ScoreRule.mul (h : ScoreRule μ S x F D) (hf : HasDerivAt f a x) :
    ScoreRule μ S x (fun t z ↦ f t * F t z) (fun z ↦ a * F x z + f x * D z) := by
  have he (z : Ω) : S z * (f x * F x z) + (a * F x z + f x * D z) =
      a * F x z + f x * (S z * F x z + D z) := by ring
  have ha := h.1.self_of_nhds.const_mul a
  have hb := h.2.1.const_mul (f x)
  unfold ScoreRule
  simp_rw [he]
  refine ⟨h.1.mono fun t ht ↦ ht.const_mul (f t), ha.add hb, ?_⟩
  rw [integral_add ha hb]
  simp_rw [integral_const_mul]
  exact hf.mul h.2.2

theorem ScoreRule.congr (h : ScoreRule μ S x F D) (he : ∀ t z, F t z = G t z)
    (hd : ∀ z, D z = E z) : ScoreRule μ S x G E := by
  rw [← funext (fun t ↦ funext (he t)), ← funext hd]
  exact h

end ELU
