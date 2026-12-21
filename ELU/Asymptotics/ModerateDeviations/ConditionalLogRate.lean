/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Asymptotics.ModerateDeviations.SectionBounds
public import ELU.Asymptotics.ModerateDeviations.LogRate
import Mathlib.Tactic.Linarith

/-!
# Removing conditioning in logarithmic probability estimates

A filter on the disjoint union of the good sets encodes uniformity of
the conditional estimate. The exceptional probability is smaller than
the desired exponential scale.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology
namespace ELU

variable {T : Type*} {l : Filter T} {v : T → ℝ} {a : ℝ}

/-- Pulling the limiting filter back along the first projection means
eventual simultaneous validity over all indices in each row. -/
theorem eventually_all_rows {I : T → Type*} {p : (t : T) → I t → Prop} :
    (∀ᶠ z in l.comap (fun z : Σ t, I t ↦ z.1), p z.1 z.2) ↔
      ∀ᶠ t in l, ∀ i, p t i := by
  rw [eventually_comap]
  constructor
  · intro h
    filter_upwards [h] with t ht i
    exact ht ⟨t, i⟩ rfl
  · intro h
    filter_upwards [h] with t ht z hz
    subst t
    exact ht z.2

/-- Integrating uniform conditional rates over independent inputs.
The exceptional probability may be zero. The conditions on it are
eventual to allow arbitrary initial rows. -/
theorem logRate_of_indep_sections
    {Ω E F : T → Type*} [∀ t, MeasurableSpace (Ω t)] [∀ t, MeasurableSpace (E t)]
    [∀ t, MeasurableSpace (F t)] {μ : (t : T) → Measure (Ω t)}
    [∀ t, IsProbabilityMeasure (μ t)]
    {X : (t : T) → Ω t → E t} {Y : (t : T) → Ω t → F t} {G : (t : T) → Set (E t)}
    (hv : Tendsto v l atTop) (hx : ∀ t, AEMeasurable (X t) (μ t))
    (hy : ∀ t, AEMeasurable (Y t) (μ t)) (hi : ∀ t, IndepFun (X t) (Y t) (μ t))
    (p : (t : T) → E t × F t → Prop) (hp : ∀ t, MeasurableSet {z | p t z})
    (hG : ∀ t, MeasurableSet (G t))
    (hb : ∀ᶠ t in l, ((μ t).map (X t)).real (G t)ᶜ ≤ 1 / 2 ∧
      ((μ t).map (X t)).real (G t)ᶜ ≤ exp (-a * v t))
    (h : LogRate (l.comap (fun z : Σ t, G t ↦ z.1))
      (fun z ↦ (μ z.1).real {ω | p z.1 (z.2.val, Y z.1 ω)}) (fun z ↦ v z.1) a) :
    LogRate l (fun t ↦ (μ t).real {ω | p t (X t ω, Y t ω)}) v a := by
  refine logRate_of_sandwich hv fun ε hε ↦ ?_
  have hv' : Tendsto (fun z : Σ t, G t ↦ v z.1) (l.comap Sigma.fst) atTop :=
    hv.comp tendsto_comap
  have he : ∀ᶠ t in l, ∀ x : G t, exp ((-a - ε) * v t) ≤
      (μ t).real {ω | p t (x.val, Y t ω)} ∧
      (μ t).real {ω | p t (x.val, Y t ω)} ≤ exp ((-a + ε) * v t) :=
    eventually_all_rows.mp (h.bounds hv' hε)
  filter_upwards [he, hb, hv.eventually (eventually_gt_atTop 0)] with t ht hb' hv''
  have : IsProbabilityMeasure ((μ t).map (X t)) :=
    (Measure.isProbabilityMeasure_map_iff (hx t)).mpr inferInstance
  have hprob : 1 / 2 ≤ ((μ t).map (X t)).real (G t) := by
    have ha := hb'.1
    rw [probReal_compl_eq_one_sub (hG t)] at ha
    linarith
  obtain ⟨hl, hu⟩ := indep_section_bounds (hx t) (hy t) (hi t) (p t) (hp t)
    (hG t) (exp_pos _).le (fun x hx' ↦ ht ⟨x, hx'⟩)
  refine ⟨?_, ?_⟩
  · rw [div_eq_mul_one_div]
    exact (mul_le_mul_of_nonneg_left hprob (exp_pos _).le).trans hl
  · rw [two_mul]
    have hb'' := hb'.2.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε.le) hv''.le))
    exact hu.trans (add_le_add le_rfl hb'')

end ELU
