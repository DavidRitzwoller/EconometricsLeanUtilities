/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Basic.ENNReal.BigOperators

/-!
# Product of likelihood ratios on a finite product space

Use equality on measurable rectangles and the integral formula for
products of functions of separate coordinates.
-/

@[expose] public section
open MeasureTheory Finset
open scoped ENNReal
namespace ELU

variable {E I : Type*} [MeasurableSpace E] [Fintype I]

/-- A finite target measure gives integrability of its nonnegative density. -/
theorem integrable_of_density {μ ν : Measure E} [IsFiniteMeasure ν] {f : E → ℝ}
    (hf : Measurable f) (hp : ∀ x, 0 ≤ f x)
    (he : ν = μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) : Integrable f μ := by
  apply (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable (.of_forall hp)).mp
  have ht := measure_ne_top ν Set.univ
  rwa [he, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at ht

/-- The density of a finite independent product is the product of the
individual densities with respect to the product reference measure. -/
theorem pi_product_density (μ ν : I → Measure E) [∀ i, SigmaFinite (μ i)]
    [∀ i, IsFiniteMeasure (ν i)] (f : I → E → ℝ) (hf : ∀ i, Measurable (f i))
    (hp : ∀ i x, 0 ≤ f i x)
    (he : ∀ i, ν i = (μ i).withDensity (fun x ↦ ENNReal.ofReal (f i x))) :
    Measure.pi ν = (Measure.pi μ).withDensity
      (fun x ↦ ENNReal.ofReal (∏ i, f i (x i))) := by
  apply Measure.pi_eq
  intro s hs
  have hi (i : I) := integrable_of_density (hf i) (hp i) (he i)
  have hn (x : I → E) : 0 ≤ ∏ i, f i (x i) := prod_nonneg fun i _ ↦ hp i _
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hi).integrableOn
      (.of_forall hn), Measure.restrict_pi_pi, integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ integral_nonneg (hp i))]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [he i, withDensity_apply _ (hs i)]
  exact ofReal_integral_eq_lintegral_ofReal (hi i).integrableOn (.of_forall (hp i))

end ELU
