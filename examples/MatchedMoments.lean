import ELU.Analysis.Interpolation.MatchedSeparation

open ELU MeasureTheory

-- At order three, both the second and third moments agree even
-- though the means differ by a ninth.
example : ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
    μ (Set.Icc 0 1) = 1 ∧ ν (Set.Icc 0 1) = 1 ∧
    (∫ x, x ∂ν) - (∫ x, x ∂μ) = 1 / 9 ∧
    (∫ x, x ^ 2 ∂ν) = (∫ x, x ^ 2 ∂μ) ∧ (∫ x, x ^ 3 ∂ν) = ∫ x, x ^ 3 ∂μ := by
  obtain ⟨μ,ν,hu,hv,ha,hb,hg,he⟩ := positive_moment_pair (L := 3) (by decide)
  exact ⟨μ,ν,hu,hv,ha,hb,by norm_num at hg; exact hg,
    he 2 le_rfl (by decide), he 3 (by decide) le_rfl⟩

-- The leading signed moment is visible already at the smallest order.
example : ∃ p q : PMF (Fin 3),
    (∫ i, lobatto 2 (i : Fin 3) ∂q.toMeasure) -
    (∫ i, lobatto 2 (i : Fin 3) ∂p.toMeasure) = 1 / 4 := by
  obtain ⟨p,q,h⟩ := lobatto_pair (L := 2) (by decide)
  exact ⟨p,q,h.gap.trans (by norm_num)⟩

-- For the order-two pair, 512 independent draws place the sample
-- means on opposite sides of an interval of width 1/8 with at least
-- one-half probability under each of the respective laws.
example :
    let x := fun i : Fin 3 ↦ lobatto 2 i
    ∃ p q : PMF (Fin 3), ∃ z : ℝ,
      1 / 2 ≤ (Measure.pi fun _ : Fin 512 ↦ p.toMeasure).real
        {u | (∑ j, x (u j)) / 512 ≤ z - 1 / 16} ∧
      1 / 2 ≤ (Measure.pi fun _ : Fin 512 ↦ q.toMeasure).real
        {u | z + 1 / 16 ≤ (∑ j, x (u j)) / 512} := by
  obtain ⟨p,q,h⟩ := lobatto_pair (L := 2) (by decide)
  have hs := h.separation (r := 512) (by decide) (by decide)
  let x := fun i : Fin 3 ↦ lobatto 2 i
  refine ⟨p,q,((∫ i, x i ∂p.toMeasure) + ∫ i, x i ∂q.toMeasure) / 2,?_⟩
  norm_num at hs
  exact hs
