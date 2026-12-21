import ELU.Probability.Conditional.PairVariance
import ELU.Probability.Conditional.SelectedGaussianProducts
import ELU.Probability.Gaussian.Arrays.GaussianBlocks
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory ELU

-- Retaining a standard Gaussian square on an independent event of
-- probability p gives variance 3p - p², including both endpoints.
example {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F] {μ : Measure Ω}
    {X : Ω → Unit → ℝ} {Y : Ω → F} {S : Set F}
    (h : GaussianVector μ X 1) (hi : IndepFun X Y μ)
    (hy : Measurable Y) (hs : MeasurableSet S) :
    Var[(Y ⁻¹' S).indicator (fun ω ↦ X ω () ^ 2); μ] =
      3 * μ.real (Y ⁻¹' S) - μ.real (Y ⁻¹' S) ^ 2 := by
  have he := h.selected_product_covariance hi hy hs hs () () () ()
  have hm := (h.joint.eval ()).aemeasurable
  have hz : AEMeasurable ((Y ⁻¹' S).indicator (fun ω ↦ X ω () * X ω ())) μ :=
    (hm.mul hm).indicator (hy hs)
  rw [covariance_self hz, eventCov, Set.inter_self] at he
  simp only [sq, he, Matrix.one_apply_eq]
  ring

-- With a diagonal row factor the row energies are independent, even
-- under arbitrary correlation among the columns.
example {Ω I J : Type*} [MeasurableSpace Ω] [Finite I] [DecidableEq I] [Fintype J]
    {μ : Measure Ω} {X : Ω → J → I → ℝ} {B : Matrix J J ℝ}
    (h : GaussianArray μ X 1 B) {i k : I} (hne : i ≠ k) :
    IndepFun (fun ω ↦ ∑ a, X ω a i ^ 2) (fun ω ↦ ∑ a, X ω a k ^ 2) μ := by
  have hz : (1 : Matrix I I ℝ) i k = 0 := Matrix.one_apply_ne hne
  simpa only [sq] using h.indep_gram i i k k hz hz hz hz

-- A perfectly shared array has the same variance as its one entry.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hx : MemLp X 2 μ) :
    Var[fun ω ↦ (∑ _ : Fin 2, ∑ _ : Fin 2, X ω) / (2 : ℝ) ^ 2; μ] = Var[X; μ] := by
  have h := variance_pair_average (I := Fin 2) (X := fun _ _ ↦ X) (fun _ _ ↦ hx)
  rw [Fintype.card_fin, Nat.cast_ofNat] at h
  rw [h]
  simp only [Fin.sum_univ_two, covariance_self hx.aemeasurable]
  ring
