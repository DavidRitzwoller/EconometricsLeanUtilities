/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Quadratic forms in independent centered observations

The variance formula counts both orientations of each off-diagonal pair.
Fourth moments are needed only for the diagonal products.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset
namespace ELU

variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
/-- Square integrability of all pair products from fourth moments. -/
theorem product_memLp_two (hm : ∀ i, Measurable (X i))
    (h4 : ∀ i, MemLp (X i * X i) 2 μ) (i j : ι) : MemLp (X i * X j) 2 μ := by
  apply (memLp_two_iff_integrable_sq ((hm i).mul (hm j)).aestronglyMeasurable).mpr
  simp only [Pi.mul_apply, mul_pow]
  simp only [pow_two]
  exact (h4 i).integrable_mul (h4 j)

/-- A single occurrence of an independent centered variable kills a mixed covariance. -/
theorem covariance_shared_product (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hz : ∀ i, ∫ ω, X i ω ∂μ = 0) (h4 : ∀ i, MemLp (X i * X i) 2 μ)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) :
    covariance (X i * X j) (X j * X k) μ = 0 := by
  let g := fun z : ℝ × ℝ ↦ z.1 * (z.1 * z.2)
  have h : IndepFun (X i) (X j * (X j * X k)) μ :=
    (hi.indepFun_prodMk hm j k i hij.symm hik.symm).symm.comp measurable_id
      (show Measurable g by unfold g; fun_prop)
  rw [covariance_eq_sub (product_memLp_two hm h4 i j) (product_memLp_two hm h4 j k),
    mul_assoc (X i) (X j) (X j * X k),
    h.integral_mul_eq_mul_integral (hm i).aestronglyMeasurable
      ((hm j).mul ((hm j).mul (hm k))).aestronglyMeasurable,
    (hi.indepFun hij).integral_mul_eq_mul_integral (hm i).aestronglyMeasurable
      (hm j).aestronglyMeasurable, hz i, zero_mul, zero_mul, zero_mul, sub_zero]

/-- Distinct unordered multisets give uncorrelated products, including squares. -/
theorem covariance_product_zero (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hz : ∀ i, ∫ ω, X i ω ∂μ = 0) (h4 : ∀ i, MemLp (X i * X i) 2 μ)
    (i j k l : ι) (h : ¬(i = k ∧ j = l)) (h' : ¬(i = l ∧ j = k)) :
    covariance (X i * X j) (X k * X l) μ = 0 := by
  have aux (a b c : ι) (hac : a ≠ c) : covariance (X a * X b) (X b * X c) μ = 0 := by
    by_cases hab : a = b
    · subst a
      rw [covariance_comm, mul_comm (X b) (X c)]
      exact covariance_shared_product hm hi hz h4 hac.symm hac.symm
    exact covariance_shared_product hm hi hz h4 hab hac
  by_cases hjk : j = k
  · subst k
    exact aux i j l (by grind)
  by_cases hjl : j = l
  · subst l
    rw [mul_comm (X k) (X j)]
    exact aux i j k (by grind)
  by_cases hik : i = k
  · subst k
    rw [mul_comm (X i) (X j)]
    exact aux j i l hjl
  by_cases hil : i = l
  · subst l
    rw [mul_comm (X i) (X j), mul_comm (X k) (X i)]
    exact aux j i k hjk
  exact (hi.indepFun_mul_mul hm i j k l hik hil hjk hjl).covariance_eq_zero
    (product_memLp_two hm h4 i j) (product_memLp_two hm h4 k l)

/-- Off-diagonal product variance factors without a common-law assumption. -/
theorem variance_product_centered (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hz : ∀ i, ∫ ω, X i ω ∂μ = 0) (h4 : ∀ i, MemLp (X i * X i) 2 μ)
    {i j : ι} (hij : i ≠ j) :
    variance (X i * X j) μ = (∫ ω, X i ω ^ 2 ∂μ) * ∫ ω, X j ω ^ 2 ∂μ := by
  have h : IndepFun (X i ^ 2) (X j ^ 2) μ :=
    by
      simpa only [Function.comp_def, id_eq, Pi.pow_def] using
        (hi.indepFun hij).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  rw [variance_eq_sub (product_memLp_two hm h4 i j), mul_pow,
    h.integral_mul_eq_mul_integral (hm i |>.pow_const 2).aestronglyMeasurable
      (hm j |>.pow_const 2).aestronglyMeasurable,
    (hi.indepFun hij).integral_mul_eq_mul_integral (hm i).aestronglyMeasurable
      (hm j).aestronglyMeasurable, hz i]
  simp [Pi.pow_apply]


variable [Fintype ι]

/-- Ordered-pair convention for a real quadratic form. -/
noncomputable def quadraticValue (A : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * (x i * x j)

/-- Exact first two moments for symmetric coefficients and independent centered
inputs with common second moment v. The variances of the squares may differ. -/
theorem quadraticValue_moments [DecidableEq ι] (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hz : ∀ i, ∫ ω, X i ω ∂μ = 0) (h4 : ∀ i, MemLp (X i * X i) 2 μ)
    {v : ℝ} (hv : ∀ i, (∫ ω, X i ω ^ 2 ∂μ) = v)
    (A : ι → ι → ℝ) (hs : ∀ i j, A i j = A j i) :
    let Q := fun ω ↦ quadraticValue A (fun i ↦ X i ω)
    MemLp Q 2 μ ∧ (∫ ω, Q ω ∂μ) = v * ∑ i, A i i ∧
      variance Q μ = ∑ i, ∑ j, A i j ^ 2 *
        (if i = j then variance (X i * X i) μ else 2 * v ^ 2) := by
  let Y := fun (p : ι × ι) ω ↦ A p.1 p.2 * (X p.1 * X p.2) ω
  have hy (p) : MemLp (Y p) 2 μ := (product_memLp_two hm h4 p.1 p.2).const_mul _
  have he : (fun ω ↦ quadraticValue A (fun i ↦ X i ω)) = ∑ p, Y p := by
    funext ω
    simp only [quadraticValue, Fintype.sum_prod_type, Finset.sum_apply, Y, Pi.mul_apply]
  have zero (i j k l) (h : ¬(i = k ∧ j = l)) (h' : ¬(i = l ∧ j = k)) :
      covariance (Y (i,j)) (Y (k,l)) μ = 0 := by
    unfold Y
    rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_product_zero hm hi hz h4 i j k l h h', mul_zero, mul_zero]
  dsimp only
  rw [he]
  refine ⟨memLp_finsetSum' _ (fun p _ ↦ hy p), ?_, ?_⟩
  · change (∫ ω, (∑ p, Y p) ω ∂μ) = _
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun p _ ↦ (hy p).integrable one_le_two),
      Fintype.sum_prod_type, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp only [Y, integral_const_mul, Pi.mul_apply, ← pow_two, hv, mul_comm]
    · intro j _ h
      unfold Y
      rw [integral_const_mul, (hi.indepFun h.symm).integral_mul_eq_mul_integral
        (hm i).aestronglyMeasurable (hm j).aestronglyMeasurable, hz i, zero_mul, mul_zero]
  · rw [variance_sum hy, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases hij : i = j
    · subst j
      rw [sum_eq_single_of_mem (i,i) (mem_univ _), covariance_self (hy _).aemeasurable,
        ite_eq_left rfl]
      · exact variance_const_mul _ _ _
      · rintro ⟨k,l⟩ _ h
        exact zero i i k l (by grind) (by grind)
    · rw [← add_sum_erase _ _ (mem_univ (i,j)),
        sum_eq_single_of_mem (j,i) (mem_erase.mpr ⟨by grind, mem_univ _⟩), ite_eq_right hij]
      · have sym : Y (j,i) = Y (i,j) := by
          funext ω
          simp only [Y, hs j i, mul_comm (X j) (X i)]
        rw [sym, covariance_self (hy _).aemeasurable]
        have eq : variance (Y (i,j)) μ = A i j ^ 2 * (v * v) := by
          unfold Y
          rw [variance_const_mul, variance_product_centered hm hi hz h4 hij, hv, hv]
        rw [eq]
        ring
      · rintro ⟨k,l⟩ hk h
        have hne := (mem_erase.mp hk).1
        exact zero i j k l (by grind) (by grind)


/-- Sum of squared linear forms as a quadratic form in the column Gram matrix. -/
theorem quadraticValue_gram {κ : Type*} [Fintype κ] (a : κ → ι → ℝ) (x : ι → ℝ) :
    quadraticValue (fun j k ↦ ∑ i, a i j * a i k) x =
      ∑ i, (∑ j, a i j * x j) ^ 2 := by
  unfold quadraticValue
  simp only [sum_mul, pow_two, mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  ring

/-- Chebyshev bound controlled by the squared Frobenius norm. -/
theorem quadraticValue_tail (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hz : ∀ i, ∫ ω, X i ω ∂μ = 0) (h4 : ∀ i, MemLp (X i * X i) 2 μ)
    {v : ℝ} (hv : ∀ i, (∫ ω, X i ω ^ 2 ∂μ) = v)
    (A : ι → ι → ℝ) (hs : ∀ i j, A i j = A j i) {B t : ℝ}
    (hd : ∀ i, variance (X i * X i) μ ≤ B) (ho : 2 * v ^ 2 ≤ B) (ht : 0 < t) :
    μ {ω | t ≤ |quadraticValue A (fun i ↦ X i ω) - v * ∑ i, A i i|} ≤
      ENNReal.ofReal (B * (∑ i, ∑ j, A i j ^ 2) / t ^ 2) := by
  classical
  obtain ⟨hl, he, hvar⟩ := quadraticValue_moments hm hi hz h4 hv A hs
  have h := meas_ge_le_variance_div_sq hl ht
  rw [he, hvar] at h
  refine h.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (sq_nonneg _)))
  simp only [mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rw [mul_comm B]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  split
  · exact hd i
  · exact ho

/-- Transfer a uniform section bound through independence. Outside the good
set of environments the probability is charged at most once. -/
theorem independent_event_le {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {T : Ω → E} {U : Ω → F} (hT : Measurable T) (hU : Measurable U)
    (hi : IndepFun T U μ) {G : Set E} (hg : MeasurableSet G)
    {S : Set (E × F)} (hs : MeasurableSet S) {b : ENNReal}
    (hb : ∀ e ∈ G, μ {ω | (e, U ω) ∈ S} ≤ b) :
    μ {ω | (T ω, U ω) ∈ S} ≤ μ {ω | T ω ∉ G} + b := by
  let A := (Prod.fst ⁻¹' G) ∩ S
  have ha : MeasurableSet A := (hg.preimage measurable_fst).inter hs
  have sub : {ω | (T ω, U ω) ∈ S} ⊆
      {ω | T ω ∉ G} ∪ (fun ω ↦ (T ω, U ω)) ⁻¹' A := by
    intro ω h
    by_cases he : T ω ∈ G
    · exact Or.inr ⟨he, h⟩
    · exact Or.inl he
  refine (measure_mono sub).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
  rw [← Measure.map_apply (hT.prodMk hU) ha,
    hi.map_prod_eq_prod_map_map hT.aemeasurable hU.aemeasurable, Measure.prod_apply ha]
  calc
    _ ≤ ∫⁻ _e, b ∂μ.map T := by
      apply lintegral_mono
      intro e
      change μ.map U (Prod.mk e ⁻¹' A) ≤ b
      rw [Measure.map_apply hU (ha.preimage measurable_prodMk_left)]
      by_cases he : e ∈ G
      · refine le_trans (measure_mono ?_) (hb e he)
        intro ω h
        exact h.2
      · have hempty : U ⁻¹' (Prod.mk e ⁻¹' A) = ∅ := by
          ext ω
          simp [A, he]
        rw [hempty, measure_empty]
        exact bot_le
    _ = b := by simp [Measure.map_apply hT]

end ELU
