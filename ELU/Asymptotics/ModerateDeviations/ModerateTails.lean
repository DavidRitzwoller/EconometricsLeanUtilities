/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Asymptotics.ModerateDeviations.ModerateCgf
import ELU.Literature.GartnerEllis.Theorem

/-!
# Moderate deviations of independent weighted sums

At a diverging level, a vanishing product of the level with the largest
weight places every fixed cumulant slope in the local expansion interval.
Apply the quadratic Gärtner–Ellis theorem to both unit half-lines.
-/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Real
open scoped Topology
namespace ELU

variable {T : Type*} {Ω : T → Type*} [∀ i, MeasurableSpace (Ω i)]
    {l : Filter T} {μ : (i : T) → Measure (Ω i)} {X Y : (i : T) → Ω i → ℝ}
    {u v : T → ℝ} {r : ℝ → ℝ}

/-- Both tails are eventually positive with log probability asymptotic
to minus one half the squared level. -/
def ModerateTails (l : Filter T) (μ : (i : T) → Measure (Ω i))
    (X : (i : T) → Ω i → ℝ) (u : T → ℝ) : Prop :=
  (∀ᶠ i in l, 0 < (μ i).real {ω | u i ≤ X i ω} ∧
    0 < (μ i).real {ω | X i ω ≤ -u i}) ∧
  Tendsto (fun i ↦ log ((μ i).real {ω | u i ≤ X i ω}) / u i ^ 2) l (𝓝 (-(1 / 2))) ∧
  Tendsto (fun i ↦ log ((μ i).real {ω | X i ω ≤ -u i}) / u i ^ 2) l (𝓝 (-(1 / 2)))

/-- Replacing each row by an almost surely equal version preserves the scaled limit. -/
theorem ScaledCgf.congr (h : ScaledCgf l μ X v r) (he : ∀ i, X i =ᵐ[μ i] Y i) :
    ScaledCgf l μ Y v r := by
  refine ⟨h.speed, fun t ↦ ?_, fun t ↦ ?_⟩
  · filter_upwards [h.finite t] with i hi
    exact hi.congr (by filter_upwards [he i] with ω hω; rw [hω])
  · refine (h.limit t).congr' (Eventually.of_forall fun i ↦ ?_)
    simp only [cgf, mgf_congr (he i)]

variable [∀ i, IsProbabilityMeasure (μ i)]

/-- Apply Gärtner–Ellis to the normalized variable, allowing almost surely
measurable input and an arbitrary diverging positive level. -/
theorem moderateTails_of_scaled (hu : Tendsto u l atTop)
    (hm : ∀ i, AEMeasurable (X i) (μ i))
    (h : ScaledCgf l μ (fun i ω ↦ X i ω / u i) (fun i ↦ u i ^ 2)
      (fun t ↦ t ^ 2 / 2)) : ModerateTails l μ X u := by
  let Z := fun i ↦ (hm i).mk (X i)
  let W := fun i ω ↦ Z i ω / u i
  have he (i : T) : X i =ᵐ[μ i] Z i := (hm i).ae_eq_mk
  have hw : ∀ i, Measurable (W i) := fun i ↦ (hm i).measurable_mk.div_const _
  have h' := h.congr (Y := W) (fun i ↦ by
    filter_upwards [he i] with ω hω
    exact congrArg (fun z ↦ z / u i) hω)
  obtain ⟨hp, hr, hl⟩ := quadraticGartnerEllis T Ω l μ W _ hw h'
  have heq : ∀ᶠ i in l,
      (μ i).real {ω | 1 ≤ W i ω} = (μ i).real {ω | u i ≤ X i ω} ∧
      (μ i).real {ω | W i ω ≤ -1} = (μ i).real {ω | X i ω ≤ -u i} := by
    filter_upwards [hu.eventually (eventually_gt_atTop 0)] with i hi
    constructor <;> apply measureReal_congr <;> filter_upwards [he i] with ω hω
    · change (1 ≤ Z i ω / u i) ↔ (u i ≤ X i ω)
      rw [le_div_iff₀ hi, one_mul, hω]
    · change (Z i ω / u i ≤ -1) ↔ (X i ω ≤ -u i)
      rw [div_le_iff₀ hi, neg_one_mul, hω]
  refine ⟨?_, hr.congr' ?_, hl.congr' ?_⟩
  · filter_upwards [hp, heq] with i hi hi'
    rwa [← hi'.1, ← hi'.2]
  · filter_upwards [heq] with i hi
    rw [hi.1]
  · filter_upwards [heq] with i hi
    rw [hi.2]

/-- Independent weighted variables with a common cubic cumulant estimate.
The condition on the largest coefficient is imposed only asymptotically. -/
theorem moderateTails_weighted {J : T → Type*} [∀ i, Fintype (J i)]
    {Z : (i : T) → J i → Ω i → ℝ} {w : (i : T) → J i → ℝ} {a : T → ℝ} {R C : ℝ}
    (hr : 0 < R) (hc : 0 ≤ C) (hu : Tendsto u l atTop)
    (ha : Tendsto (fun i ↦ u i * a i) l (𝓝 0))
    (hm : ∀ i j, AEMeasurable (Z i j) (μ i))
    (h : ∀ᶠ i in l, iIndepFun (Z i) (μ i) ∧ (∀ j, CubicCgf (μ i) (Z i j) R C) ∧
      (∑ j, w i j ^ 2) = 1 ∧ ∀ j, |w i j| ≤ a i) :
    ModerateTails l μ (fun i ω ↦ ∑ j, w i j * Z i j ω) u := by
  refine moderateTails_of_scaled hu (by fun_prop) ?_
  refine scaledCgf_weighted (Z := Z) (w := w) hr hc hu ha ?_
  exact h.mono fun i hi ↦ ⟨hi.1, hm i, hi.2⟩

end ELU
