/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.EfronStein
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixed replacement differences and covariance

A single independent copy supplies all replacements. Each additional
difference doubles the corresponding difference of cross moments.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset
namespace ELU

variable {ι E Ω : Type*} [DecidableEq ι] [MeasurableSpace E]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Iterate the difference between a set function and its value after insertion. -/
def blockDiff (g : Finset ι → ℝ) : List ι → Finset ι → ℝ
  | [], s => g s
  | i :: l, s => blockDiff g l s - blockDiff g l (insert i s)

/-- Mixed differences evaluated after replacing a base block of observations. -/
noncomputable def mixedResample (X : ι → Ω → E) (f : (ι → E) → ℝ)
    (l : List ι) (s : Finset ι) (p : Ω × Ω) :=
  blockDiff (fun t ↦ f (resample X t p)) l s

/-- Cross moment between the original and block-resampled responses. -/
noncomputable def replacementMoment (μ : Measure Ω) (X : ι → Ω → E)
    (f : (ι → E) → ℝ) (s : Finset ι) :=
  ∫ p, f (resample X ∅ p) * f (resample X s p) ∂μ.prod μ

variable [Finite ι] {X : ι → Ω → E} {f : (ι → E) → ℝ}

/-- Mixed differences remain square integrable under a product law. -/
theorem mixedResample_memLp (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hf : Measurable f) (h2 : MemLp (fun ω ↦ f (fun i ↦ X i ω)) 2 μ)
    (l : List ι) (s : Finset ι) : MemLp (mixedResample X f l s) 2 (μ.prod μ) := by
  induction l generalizing s with
  | nil => exact resample_memLp hm hi hf h2 s
  | cons i l ih => exact (ih s).sub (ih (insert i s))

/-- Two resampling sets enter a cross moment only through their symmetric difference. -/
theorem replacementMoment_swap (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hf : Measurable f) (s t u : Finset ι) (hu : ∀ i, i ∈ u ↔ ¬(i ∈ s ↔ i ∈ t)) :
    (∫ p, f (resample X s p) * f (resample X t p) ∂μ.prod μ) = replacementMoment μ X f u := by
  have hr : Measurable (fun z : (ι → E) × (ι → E) ↦ replaceBlock u z.1 z.2) := by
    apply Measurable.of_eval
    intro i
    by_cases h : i ∈ u <;> simp only [replaceBlock, h, ↓reduceIte] <;>
      first | exact (measurable_pi_apply i).comp measurable_fst
            | exact (measurable_pi_apply i).comp measurable_snd
  have he (x y : ι → E) :
      replaceBlock u (replaceBlock s x y) (replaceBlock s y x) = replaceBlock t x y := by
    funext i
    specialize hu i
    unfold replaceBlock
    split_ifs <;> tauto
  have he0 (x y : ι → E) : replaceBlock ∅ x y = x := by
    funext i
    simp [replaceBlock]
  have h := exchangeBlock_integral hm hi s (fun z ↦ f z.1 * f (replaceBlock u z.1 z.2))
    ((hf.comp measurable_fst).mul (hf.comp hr))
  simp only [exchangeBlock, he] at h
  simpa only [replacementMoment, resample, he0] using h

/-- The mixed cross moment equals the corresponding set difference times 2 per index. -/
theorem mixedResample_product (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hf : Measurable f) (h2 : MemLp (fun ω ↦ f (fun i ↦ X i ω)) 2 μ)
    (l : List ι) (hl : l.Nodup) (s t u : Finset ι)
    (hs : ∀ i ∈ l, i ∉ s) (ht : ∀ i ∈ l, i ∉ t)
    (hu : ∀ i, i ∈ u ↔ ¬(i ∈ s ↔ i ∈ t)) :
    (∫ p, mixedResample X f l s p * mixedResample X f l t p ∂μ.prod μ) =
      2 ^ l.length * blockDiff (replacementMoment μ X f) l u := by
  induction l generalizing s t u with
  | nil =>
    rw [List.length_nil, pow_zero, one_mul]
    exact replacementMoment_swap hm hi hf s t u hu
  | cons i l ih =>
    obtain ⟨hil, hnd⟩ := List.nodup_cons.mp hl
    have hsi := hs i (by simp)
    have hti := ht i (by simp)
    have hsl : ∀ j ∈ l, j ∉ s := fun j hj ↦ hs j (List.mem_cons_of_mem _ hj)
    have htl : ∀ j ∈ l, j ∉ t := fun j hj ↦ ht j (List.mem_cons_of_mem _ hj)
    have hsl' : ∀ j ∈ l, j ∉ insert i s := by grind
    have htl' : ∀ j ∈ l, j ∉ insert i t := by grind
    let F := mixedResample X f l
    have hp (a b) : Integrable (F a * F b) (μ.prod μ) :=
      (mixedResample_memLp hm hi hf h2 l a).integrable_mul (mixedResample_memLp hm hi hf h2 l b)
    change (∫ p, (F s p - F (insert i s) p) * (F t p - F (insert i t) p) ∂μ.prod μ) = _
    rw [show (fun p ↦ (F s p - F (insert i s) p) * (F t p - F (insert i t) p)) =
      (F s * F t - F s * F (insert i t)) -
        (F (insert i s) * F t - F (insert i s) * F (insert i t)) by
      ext p; simp only [Pi.sub_apply, Pi.mul_apply]; ring]
    rw [integral_sub' ((hp s t).sub (hp s (insert i t)))
      ((hp (insert i s) t).sub (hp (insert i s) (insert i t))),
      integral_sub' (hp s t) (hp s (insert i t)),
      integral_sub' (hp (insert i s) t) (hp (insert i s) (insert i t))]
    simp only [Pi.mul_apply, F]
    rw [ih hnd s t u hsl htl hu, ih hnd s _ (insert i u) hsl htl' (by grind),
      ih hnd _ t (insert i u) hsl' htl (by grind), ih hnd _ _ u hsl' htl' (by grind),
      blockDiff, List.length_cons, pow_succ]
    ring

/-- Any disjoint additional block can only decrease the mixed cross moment. -/
theorem blockDiff_le_energy (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hf : Measurable f) (h2 : MemLp (fun ω ↦ f (fun i ↦ X i ω)) 2 μ)
    (l : List ι) (hl : l.Nodup) (s : Finset ι) (hs : ∀ i ∈ l, i ∉ s) :
    2 ^ l.length * blockDiff (replacementMoment μ X f) l s ≤
      ∫ p, mixedResample X f l ∅ p ^ 2 ∂μ.prod μ := by
  have he : ∀ i ∈ l, i ∉ (∅ : Finset ι) := by simp
  have ha := mixedResample_memLp hm hi hf h2 l ∅
  have hb := mixedResample_memLp hm hi hf h2 l s
  have h := integral_nonneg (μ := μ.prod μ)
    (fun p ↦ sq_nonneg (mixedResample X f l ∅ p - mixedResample X f l s p))
  have alg (a b : ℝ) : (a - b)^2 = a*a + b*b - 2 * (a*b) := by ring
  simp only [alg] at h
  erw [integral_sub ((ha.integrable_mul ha).add (hb.integrable_mul hb))
    ((ha.integrable_mul hb).const_mul 2), integral_add (ha.integrable_mul ha)
    (hb.integrable_mul hb), integral_const_mul] at h
  simp only [Pi.mul_apply] at h
  have hp := mixedResample_product hm hi hf h2 l hl
  rw [hp ∅ ∅ ∅ he he (by simp), hp s s ∅ hs hs (by simp), hp ∅ s s he hs (by simp)] at h
  simp only [sq]
  rw [hp ∅ ∅ ∅ he he (by simp)]
  linarith

end ELU
