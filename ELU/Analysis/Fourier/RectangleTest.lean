/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Analysis.Fourier.CosineRectangle
import Mathlib.Tactic.Linarith

/-!
# Signed probability comparisons by Fourier inversion
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace ELU

/-- Bounded measurable transform whose rectangular tests converge to a specified number. -/
structure RectangleTest (a : ℝ) (f : ℝ → ℝ → ℝ) (p : ℝ) : Prop where
  measurable : Measurable (Function.uncurry f)
  bounded : ∃ K, ∀ s t, |f s t| ≤ K
  limit : Tendsto (fun T ↦ fejerRectangle a T f) atTop (𝓝 p)

variable {a K : ℝ} {f g : ℝ → ℝ → ℝ} {p q : ℝ}

theorem rectangleTest_cosinePair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hx : Measurable X) (hy : Measurable Y)
    (ha : 0 < a) : RectangleTest a (cosinePair μ X Y) (openSquareProb μ X Y a) :=
  ⟨measurable_cosinePair hx hy, ⟨1, abs_cosinePair_le μ X Y⟩,
    tendsto_fejerRectangle_cosinePair hx hy ha⟩

theorem fejerRectangle_sub (ha : 0 ≤ a) {T : ℝ} (ht : 1 ≤ T)
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    {B D : ℝ} (hb : ∀ s t, |f s t| ≤ B) (hd : ∀ s t, |g s t| ≤ D) :
    fejerRectangle a T (fun s t ↦ f s t - g s t) =
      fejerRectangle a T f - fejerRectangle a T g := by
  unfold fejerRectangle
  simp_rw [mul_sub]
  exact integral_sub (fejerRectangle_integrable ha ht hf hb) (fejerRectangle_integrable ha ht hg hd)

theorem RectangleTest.sub (hf : RectangleTest a f p) (hg : RectangleTest a g q)
    (ha : 0 ≤ a) : RectangleTest a (fun s t ↦ f s t - g s t) (p - q) := by
  obtain ⟨B, hb⟩ := hf.bounded
  obtain ⟨D, hd⟩ := hg.bounded
  refine ⟨hf.measurable.sub hg.measurable, ⟨B + D, fun s t ↦
    (abs_sub _ _).trans (add_le_add (hb _ _) (hd _ _))⟩, ?_⟩
  refine (hf.limit.sub hg.limit).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T ht
  exact (fejerRectangle_sub ha ht hf.measurable hg.measurable hb hd).symm

theorem fejerRectangle_mul (a T z : ℝ) (g : ℝ → ℝ → ℝ) :
    fejerRectangle a T (fun s t ↦ z * g s t) = z * fejerRectangle a T g := by
  unfold fejerRectangle
  simp_rw [mul_left_comm _ z]
  rw [integral_const_mul]

theorem rectangle_aux_bound (hk : 0 ≤ K)
    (hb : ∀ s t, |g s t| ≤ K * (1 + s ^ 2)⁻¹ * (1 + t ^ 2)⁻¹) (z s t : ℝ) :
    |z * g s t| ≤ |z| * K := by
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ((hb _ _).trans ?_) (abs_nonneg _)
  have h1 (u : ℝ) : (1 + u ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg u])
  exact (mul_le_of_le_one_right (by positivity) (h1 t)).trans (mul_le_of_le_one_right hk (h1 s))

/-- A single coefficient works for every signed comparison with the same linear term. -/
theorem rectangle_comparison (ha : 0 ≤ a) (hk : 0 ≤ K)
    (hg : Measurable (Function.uncurry g))
    (hb : ∀ s t, |g s t| ≤ K * (1 + s ^ 2)⁻¹ * (1 + t ^ 2)⁻¹) :
    ∃ χ : ℝ, |χ| ≤ rectangleCost a * K ∧
      ∀ {f : ℝ → ℝ → ℝ} {p z E : ℝ}, RectangleTest a f p → 0 ≤ E →
        (∀ s t, |f s t - z * g s t| ≤ E * (1 + s ^ 2)⁻¹ * (1 + t ^ 2)⁻¹) →
        |p - z * χ| ≤ rectangleCost a * E := by
  let t := fun n : ℕ ↦ (n : ℝ) + 1
  have ht (n) : 1 ≤ t n := le_add_of_nonneg_left (by positivity)
  have hm (n) : fejerRectangle a (t n) g ∈ Icc (-(rectangleCost a * K)) (rectangleCost a * K) :=
    abs_le.mp (fejerRectangle_le ha (ht n) hk hb)
  obtain ⟨χ,hχ,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq hm
  have ht' : Tendsto (t ∘ φ) atTop atTop :=
    (tendsto_atTop_mono (f := fun n : ℕ ↦ (n : ℝ)) (fun _ ↦ le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop).comp hφ.tendsto_atTop
  refine ⟨χ,abs_le.mpr hχ, ?_⟩
  intro f p z E hf he hfz
  obtain ⟨B,hB⟩ := hf.bounded
  refine le_of_tendsto (((hf.limit.comp ht').sub (hlim.const_mul z)).abs) ?_
  refine .of_forall fun n ↦ ?_
  have hi := fejerRectangle_le ha (ht (φ n)) he hfz
  rw [fejerRectangle_sub (g := fun s t ↦ z * g s t) ha (ht (φ n)) hf.measurable
    ((measurable_const (a := z)).mul hg) hB (rectangle_aux_bound hk hb z),
    fejerRectangle_mul] at hi
  exact hi

end ELU
