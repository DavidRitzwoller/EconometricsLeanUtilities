/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.GramMatrices.WeightedGram
import Mathlib.Tactic.Ring

/-!
# Exact Gaussian Gram entry law

The representation by independent standard pairs includes singular
two-coordinate marginal laws and zero variances.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real Finset
namespace ELU

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X Y : Ω → ℝ} {a b c : ℝ} {d : ℕ}

/-- Exact product law, with zero scale interpreted as an atom at zero. -/
theorem GaussianPair.raw_product (h : GaussianPair μ X Y a b c) :
    let s := √(a * b)
    IdentDistrib (fun ω ↦ X ω * Y ω)
      (fun z ↦ s * gaussianProduct (c / s) z) μ standardPair := by
  have := h.gaussian.isProbabilityMeasure
  have ha : 0 ≤ a := h.var_left ▸ variance_nonneg X μ
  have hb : 0 ≤ b := h.var_right ▸ variance_nonneg Y μ
  dsimp only
  rw [Real.sqrt_mul ha]
  by_cases hs : √a * √b = 0
  · have hm := h.gaussian.fst.aemeasurable.mul h.gaussian.snd.aemeasurable
    have he : (fun ω ↦ X ω * Y ω) =ᵐ[μ] (fun _ ↦ (0 : ℝ)) := h.product_zero hs
    apply (IdentDistrib.of_ae_eq hm he).trans
    simp only [hs, zero_mul]
    exact ⟨aemeasurable_const, aemeasurable_const, by simp [Measure.map_const]⟩
  have ha' : 0 < a := lt_of_le_of_ne ha (by rintro rfl; simp at hs)
  have hb' : 0 < b := lt_of_le_of_ne hb (by rintro rfl; simp at hs)
  have he := (h.represent ha' hb' rfl).symm.comp
    (show Measurable (fun z : ℝ × ℝ ↦ z.1 * z.2) by fun_prop)
  have hh : (fun z : ℝ × ℝ ↦ √a * z.1 *
      (√b * (c / (√a * √b) * z.1 + √(1 - (c / (√a * √b)) ^ 2) * z.2))) =
      fun z ↦ √a * √b * gaussianProduct (c / (√a * √b)) z := by
    funext z
    unfold gaussianProduct
    ring
  simp only [Function.comp_def, hh] at he
  exact he

/-- Joint law of a finite independent family from its one-dimensional laws. -/
theorem independent_vector_identDistrib {Ω' J : Type*} [MeasurableSpace Ω'] [Finite J]
    {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {U : J → Ω → ℝ} {V : J → Ω' → ℝ} (hu : iIndepFun U μ) (hv : iIndepFun V ν)
    (he : ∀ j, IdentDistrib (U j) (V j) μ ν) :
    IdentDistrib (fun ω j ↦ U j ω) (fun ω j ↦ V j ω) μ ν := by
  let := Fintype.ofFinite J
  have h1 := fun j ↦ (he j).aemeasurable_fst
  have h2 := fun j ↦ (he j).aemeasurable_snd
  refine ⟨aemeasurable_pi_iff.mpr h1, aemeasurable_pi_iff.mpr h2, ?_⟩
  rw [hu.map_fun_eq_pi_map h1, hv.map_fun_eq_pi_map h2]
  exact congrArg Measure.pi (funext fun j ↦ (he j).map_eq)

/-- Weighted Gaussian product statistic on independent standard pairs. -/
noncomputable def gaussianGram (w : Fin d → ℝ) (a r : ℝ) (z : Fin d → ℝ × ℝ) : ℝ :=
  a / d * ∑ j, w j * gaussianProduct r (z j)

theorem measurable_gaussianGram (w : Fin d → ℝ) :
    Measurable (fun t : (ℝ × ℝ) × (Fin d → ℝ × ℝ) ↦ gaussianGram w t.1.1 t.1.2 t.2) := by
  unfold gaussianGram gaussianProduct
  fun_prop

theorem GaussianArray.gram_identDistrib [Finite I] {G : Ω → Fin d → I → ℝ}
    {A : Matrix I I ℝ} (h : GaussianArray μ G A 1) (w : Fin d → ℝ) (i k : I) :
    let a := √(A i i * A k k)
    IdentDistrib (fun ω ↦ (∑ j, w j * (G ω j i * G ω j k)) / d)
      (gaussianGram w a (A i k / a)) μ (Measure.pi fun _ : Fin d ↦ standardPair) := by
  intro a
  have := h.joint.isProbabilityMeasure
  let f := fun z ↦ a * gaussianProduct (A i k / a) z
  have hf : Measurable f := by unfold f gaussianProduct; fun_prop
  have hi : iIndepFun (fun j ω ↦ G ω j) μ :=
    GaussianArray.indep_of_diagonal (v := fun _ ↦ 1) h
  have hu := hi.comp (fun _ z ↦ z i * z k) (by fun_prop)
  have hv := iIndepFun_pi (μ := fun _ : Fin d ↦ standardPair) (X := fun _ ↦ f)
    (fun _ ↦ hf.aemeasurable)
  have hd := independent_vector_identDistrib hu hv fun j ↦
    (h.pair j i k).raw_product.trans ((HasLaw.id.identDistrib
      (measurePreserving_eval (fun _ : Fin d ↦ standardPair) j).hasLaw).comp hf)
  have he := hd.comp (show Measurable (fun y : Fin d → ℝ ↦ (∑ j, w j * y j) / d) by fun_prop)
  have hh : (fun z : Fin d → ℝ × ℝ ↦ (∑ j, w j * f (z j)) / d) =
      gaussianGram w a (A i k / a) := by
    funext z
    unfold gaussianGram f
    simp only [mul_sum, Finset.sum_div]
    exact sum_congr rfl fun _ _ ↦ by ring
  simp only [Function.comp_def, hh] at he
  exact he

end ELU
