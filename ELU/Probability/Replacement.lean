/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coordinate replacement on two independent copies

Each coordinate may have its own law. The two observation vectors are
realized on the product of the original probability space with itself.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset
namespace ELU

variable {ι E Ω : Type*} [DecidableEq ι] [MeasurableSpace E]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Replace the coordinates in s with those of the second argument. -/
def replaceBlock (s : Finset ι) (x y : ι → E) (i : ι) : E :=
  if i ∈ s then y i else x i

/-- Exchange the selected coordinates between two vectors. -/
def exchangeBlock (s : Finset ι) (p : (ι → E) × (ι → E)) : (ι → E) × (ι → E) :=
  (replaceBlock s p.1 p.2, replaceBlock s p.2 p.1)

/-- Swapping any subset of corresponding coordinates preserves two copies
of a product law. -/
theorem exchangeBlock_preserving [Fintype ι] (ν : ι → Measure E) [∀ i, IsProbabilityMeasure (ν i)]
    (s : Finset ι) :
    MeasurePreserving (exchangeBlock s) ((Measure.pi ν).prod (Measure.pi ν))
      ((Measure.pi ν).prod (Measure.pi ν)) := by
  let g := fun i (p : E × E) ↦ if i ∈ s then p.swap else p
  have hg (i) : MeasurePreserving (g i) ((ν i).prod (ν i)) ((ν i).prod (ν i)) := by
    by_cases h : i ∈ s
    · simp only [g, ite_eq_left h]
      exact Measure.measurePreserving_swap
    · simp only [g, ite_eq_right h]
      exact MeasurePreserving.id _
  have hp := measurePreserving_pi _ _ hg
  have he := measurePreserving_arrowProdEquivProdArrow E E ι ν ν
  let e := MeasurableEquiv.arrowProdEquivProdArrow E E ι
  have eq : exchangeBlock s =
      e ∘ (fun x i ↦ g i (x i)) ∘ e.symm := by
    funext p
    apply Prod.ext <;> funext i
    · change (if i ∈ s then p.2 i else p.1 i) = (g i (p.1 i, p.2 i)).1
      by_cases h : i ∈ s <;> simp [g, h]
    · change (if i ∈ s then p.1 i else p.2 i) = (g i (p.1 i, p.2 i)).2
      by_cases h : i ∈ s <;> simp [g, h]
  rw [eq]
  exact he.comp (hp.comp (he.symm e))

omit [DecidableEq ι] in
/-- Image of both independent copies under the coordinate observations. -/
theorem independent_copies_law [Fintype ι] {X : ι → Ω → E} (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) :
    let V := fun ω i ↦ X i ω
    let Q := Measure.pi (fun i ↦ μ.map (X i))
    MeasurePreserving (Prod.map V V) (μ.prod μ) (Q.prod Q) := by
  have hv : Measurable (fun ω i ↦ X i ω) := Measurable.of_eval hm
  refine ⟨hv.prodMap hv, ?_⟩
  rw [← Measure.map_prod_map μ μ hv hv, hi.map_fun_eq_pi_map (fun i ↦ (hm i).aemeasurable)]

/-- Resampled vector on a pair of independent observations. -/
def resample (X : ι → Ω → E) (s : Finset ι) (p : Ω × Ω) :=
  replaceBlock s (fun i ↦ X i p.1) (fun i ↦ X i p.2)

variable [Finite ι]

theorem resample_law {X : ι → Ω → E} (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (s : Finset ι) :
    MeasurePreserving (resample X s) (μ.prod μ) (μ.map (fun ω i ↦ X i ω)) := by
  let := Fintype.ofFinite ι
  let ν := fun i ↦ μ.map (X i)
  let (i : ι) : IsProbabilityMeasure (ν i) := ⟨by
    unfold ν
    rw [Measure.map_apply (hm i) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [hi.map_fun_eq_pi_map (fun i ↦ (hm i).aemeasurable)]
  exact measurePreserving_fst.comp ((exchangeBlock_preserving ν s).comp
    (independent_copies_law hm hi))

theorem resample_memLp {X : ι → Ω → E} (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) {f : (ι → E) → ℝ} (hf : Measurable f)
    (h2 : MemLp (fun ω ↦ f (fun i ↦ X i ω)) 2 μ) (s : Finset ι) :
    MemLp (fun p ↦ f (resample X s p)) 2 (μ.prod μ) := by
  have hp : MemLp f 2 (μ.map (fun ω i ↦ X i ω)) :=
    (memLp_map_measure_iff hf.aestronglyMeasurable (Measurable.of_eval hm).aemeasurable).mpr h2
  exact hp.comp_measurePreserving (resample_law hm hi s)

/-- Test any measurable function of the exchanged pair. -/
theorem exchangeBlock_integral {X : ι → Ω → E} (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (s : Finset ι) (g : (ι → E) × (ι → E) → ℝ) (hg : Measurable g) :
    let V := fun ω i ↦ X i ω
    (∫ p, g (exchangeBlock s (V p.1, V p.2)) ∂μ.prod μ) =
      ∫ p, g (V p.1, V p.2) ∂μ.prod μ := by
  let := Fintype.ofFinite ι
  let ν := fun i ↦ μ.map (X i)
  let (i : ι) : IsProbabilityMeasure (ν i) := ⟨by
    unfold ν
    rw [Measure.map_apply (hm i) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hp := independent_copies_law hm hi
  have he := (exchangeBlock_preserving ν s).comp hp
  have a := integral_map (μ := μ.prod μ) he.measurable.aemeasurable hg.aestronglyMeasurable
  have b := integral_map (μ := μ.prod μ) hp.measurable.aemeasurable hg.aestronglyMeasurable
  rw [he.map_eq] at a
  rw [hp.map_eq] at b
  exact a.symm.trans b


/-- Expected squared change between two replacement sets. -/
noncomputable def replacementEnergy (μ : Measure Ω) (X : ι → Ω → E)
    (f : (ι → E) → ℝ) (s t : Finset ι) : ℝ :=
  ∫ p, (f (resample X s p) - f (resample X t p)) ^ 2 ∂μ.prod μ

variable {X : ι → Ω → E} {f : (ι → E) → ℝ}

/-- Only the coordinates drawn from different copies affect the energy. -/
theorem replacementEnergy_swap (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hf : Measurable f) (s t u : Finset ι) (hu : ∀ i, i ∈ u ↔ ¬(i ∈ s ↔ i ∈ t)) :
    replacementEnergy μ X f s t = replacementEnergy μ X f ∅ u := by
  have hr : Measurable (fun z : (ι → E) × (ι → E) ↦ replaceBlock u z.1 z.2) := by
    apply Measurable.of_eval
    intro i
    by_cases h : i ∈ u <;> simp only [replaceBlock, h, ↓reduceIte] <;> fun_prop
  have he (x y : ι → E) :
      replaceBlock u (replaceBlock s x y) (replaceBlock s y x) = replaceBlock t x y := by
    funext i
    specialize hu i
    unfold replaceBlock
    split_ifs <;> tauto
  have he0 (x y : ι → E) : replaceBlock ∅ x y = x := by
    funext i
    simp [replaceBlock]
  have h := exchangeBlock_integral hm hi s
    (fun z ↦ (f z.1 - f (replaceBlock u z.1 z.2)) ^ 2)
    (((hf.comp measurable_fst).sub (hf.comp hr)).pow_const 2)
  simp only [exchangeBlock, he] at h
  simpa only [replacementEnergy, resample, he0] using h

/-- Subadditivity on disjoint blocks by the four corners of a swap. -/
theorem replacementEnergy_union_le (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hf : Measurable f) (h2 : MemLp (fun ω ↦ f (fun i ↦ X i ω)) 2 μ)
    {s t : Finset ι} (hd : Disjoint s t) :
    replacementEnergy μ X f ∅ (s ∪ t) ≤
      replacementEnergy μ X f ∅ s + replacementEnergy μ X f ∅ t := by
  let q := fun (a b : Finset ι) (p : Ω × Ω) ↦ (f (resample X a p) - f (resample X b p)) ^ 2
  have h (a b) : Integrable (q a b) (μ.prod μ) :=
    ((resample_memLp hm hi hf h2 a).sub (resample_memLp hm hi hf h2 b)).integrable_sq
  have quad (a b c d : ℝ) :
      (a-d)^2 + (b-c)^2 ≤ (a-b)^2 + (c-d)^2 + ((a-c)^2 + (b-d)^2) := by
    nlinarith only [sq_nonneg (a-b-c+d)]
  have ht := integral_mono ((h ∅ (s ∪ t)).add (h s t))
    (((h ∅ s).add (h t (s ∪ t))).add ((h ∅ t).add (h s (s ∪ t))))
    (fun p ↦ quad (f (resample X ∅ p)) (f (resample X s p))
      (f (resample X t p)) (f (resample X (s ∪ t) p)))
  rw [integral_add' (h _ _) (h _ _), integral_add' ((h _ _).add (h _ _)) ((h _ _).add (h _ _)),
    integral_add' (h _ _) (h _ _), integral_add' (h _ _) (h _ _)] at ht
  let d := replacementEnergy μ X f
  change d ∅ (s ∪ t) + d s t ≤ d ∅ s + d t (s ∪ t) + (d ∅ t + d s (s ∪ t)) at ht
  have hs := replacementEnergy_swap hm hi hf
  have dis := Finset.disjoint_left.mp hd
  unfold d at ht
  rw [hs s t (s ∪ t) (by grind), hs t (s ∪ t) s (by grind),
    hs s (s ∪ t) t (by grind)] at ht
  linarith

/-- Tensorization of the squared difference for a finite set of replacements. -/
theorem replacementEnergy_le_sum (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hf : Measurable f) (h2 : MemLp (fun ω ↦ f (fun i ↦ X i ω)) 2 μ) (s : Finset ι) :
    replacementEnergy μ X f ∅ s ≤ ∑ i ∈ s, replacementEnergy μ X f ∅ {i} := by
  induction s using Finset.induction_on with
  | empty => simp [replacementEnergy]
  | @insert i s h ih =>
    rw [sum_insert h, ← singleton_union]
    exact (replacementEnergy_union_le hm hi hf h2 (disjoint_singleton_left.mpr h)).trans
      (add_le_add le_rfl ih)

end ELU
