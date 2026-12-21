import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import ELU.Probability.Conditional.VarianceComponents

open MeasureTheory ProbabilityTheory ELU Real

-- An oracle with the same conditional mean bounds the first component
-- by its unconditional standard deviation.
example {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hm : m ≤ m₀) (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ)
    (he : μ[X | m] =ᵐ[μ] μ[Y | m]) :
    √(Var[X; μ]) ≤ √(Var[Y; μ]) + √(μ[Var[X; μ | m]]) := by
  have hz : μ[X | m] - μ[Y | m] =ᵐ[μ] 0 := by
    filter_upwards [he] with ω hω
    simp only [Pi.sub_apply, Pi.zero_apply, hω, sub_self]
  have hi : MemLp (μ[X | m] - μ[Y | m]) 2 μ :=
    (hx.condExp one_le_two).sub (hy.condExp one_le_two)
  have ht := (lpNorm_eq_zero hi (by norm_num)).mpr hz
  simpa only [ht, add_zero] using sqrt_variance_components hm hx hy
