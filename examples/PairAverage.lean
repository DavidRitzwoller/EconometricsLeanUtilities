import ELU.Probability.Conditional.PairAverageSupport

open ELU MeasureTheory Finset

-- Only the diagonal is present, so a uniform second moment norm
-- gives one inverse power of the number of indices.
example {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [Nonempty I] [DecidableEq I]
    {μ : Measure Ω} {X : I → I → Ω → ℝ} {C : ℝ}
    (h : ∀ i j, MemLp (X i j) 2 μ) (hz : ∀ i j, i ≠ j → X i j = 0)
    (hd : ∀ i, lpNorm (X i i) 2 μ ≤ C) :
    lpNorm (pairAverage X) 2 μ ≤ C / Fintype.card I := by
  let a (i j : I) : ℝ := if i = j then 1 else 0
  have hs (i : I) : #{j | j ≠ i ∧ a i j ≠ 0} ≤ 0 := by simp [a, eq_comm (a := i)]
  have ht := lpNorm_pairAverage_diagonal a h one_le_two hs (by simpa [a] using hz)
    (le_refl (0 : ℝ)) (fun i j hij ↦ by rw [hz i j hij, lpNorm_zero]) hd
  simpa using ht

-- Conditionally centered contributions remain centered after averaging.
example {Ω I : Type*} {m m₀ : MeasurableSpace Ω} [Fintype I] {μ : Measure Ω}
    {X : I → I → Ω → ℝ} (h : ∀ i j, Integrable (X i j) μ)
    (hz : ∀ i j, μ[X i j | m] =ᵐ[μ] 0) :
    μ[pairAverage X | m] =ᵐ[μ] 0 := by
  have he := condExp_pairAverage (Y := fun _ _ ↦ 0) h hz
  simpa [pairAverage_smul] using he
