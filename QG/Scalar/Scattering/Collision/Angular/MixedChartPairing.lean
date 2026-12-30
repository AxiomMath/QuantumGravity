import QG.Scalar.Scattering.Collision.Angular.MixedChartPackets

/-! The canonical ordered mixed pair entry at a common boosted total. -/

noncomputable section
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

theorem sum_scalarTensor_slots {E : Type*} [AddCommMonoid E]
    (f : Spins 2 → E) (h : ∀ i, (∀ a : Hel, i ≠ ![sc, Sum.inl a]) → f i = 0) :
    (∑ i, f i) = ∑ a : Hel, f ![sc, Sum.inl a] := by
  let e := piFinTwoEquiv (fun _ => Component)
  have he (a b : Component) : e.symm (a,b) = ![a,b] := by
    funext j
    fin_cases j <;> rfl
  have h₀ (a : Hel) (b : Component) : f ![Sum.inl a,b] = 0 := by
    apply h
    intro j hn
    have := congrFun hn 0
    simp [sc] at this
  have h₁ (a b : Unit) : f ![Sum.inr a, Sum.inr b] = 0 := by
    apply h
    intro j hn
    have := congrFun hn 1
    simp at this
  calc
    _ = ∑ p : Component × Component, f (e.symm p) := (e.symm.sum_comp f).symm
    _ = _ := by
      simp [Fintype.sum_prod_type, Fintype.sum_sum_type, he, h₀, h₁, sc]

private theorem mixedTest_zero_off_orderedSlot (m δ : ℝ) (u : Angular) (p : Shell 2)
    (i : Spins 2) (hi : ∀ a : Hel, i ≠ ![sc, Sum.inl a]) : mixedTest m δ u p i = 0 := by
  cases h₀ : i 0 with
  | inl a => simp [mixedTest, h₀]
  | inr a =>
    cases h₁ : i 1 with
    | inr b => simp [mixedTest, h₀, h₁]
    | inl b =>
      exfalso
      apply hi b
      funext j
      fin_cases j
      · cases a
        exact h₀
      · exact h₁

/-- Twice the scalar-first entry of the actual boosted pair kernel. The
factor of two is the one in the canonical ordered angular generator. -/
def boostedOrderedSG (c : Constants) (A : CollisionData) (adjusted : Bool)
    (P : Four) : AngularKernel :=
  fun b a j i => 2 * pairKernel A c adjusted (boostedRestPair P a) (boostedRestPair P b)
    ![sc, Sum.inl i] ![sc, Sum.inl j]

theorem boostedOrderedSG_at_rest (c : Constants) (A : CollisionData) {t : ℝ}
    (ht : 0 < t) : boostedOrderedSG c A false (c.mass * Real.sqrt t, 0) = orderedSG c A t := by
  have hm : 0 < c.mass * Real.sqrt t :=
    mul_pos (Real.sqrt_pos.2 (div_pos c.quantum c.gravity)) (Real.sqrt_pos.2 ht)
  funext b a j i
  simp only [boostedOrderedSG, boostedRestPair_at_rest hm, orderedSG]

/-- Both normalized packet factors produce precisely the ordered angular
contraction on the common-total chart. -/
theorem mixedTest_contraction_boostedRestPair (c : Constants) (A : CollisionData)
    (adjusted : Bool) (m δ : ℝ) (u v : Angular) {P : Four} (hP : P ∈ futureCone)
    (a b : Angle) :
    contraction (pairKernel A c adjusted) (mixedTest m δ u) (mixedTest m δ v)
      (boostedRestPair P a, boostedRestPair P b) =
    (restWeight m δ P ^ 2 : ℝ) * ∑ j : Hel, ∑ i : Hel,
      conj (mixedChartSpin v P b j) * boostedOrderedSG c A adjusted P b a j i *
        mixedChartSpin u P a i := by
  unfold contraction
  let p := boostedRestPair P a
  let q := boostedRestPair P b
  let F (i j : Spins 2) := conj (mixedTest m δ v q j) * pairKernel A c adjusted p q i j *
    mixedTest m δ u p i
  change (∑ i, ∑ j, F i j) = _
  have hleft (i : Spins 2) (hi : ∀ n : Hel, i ≠ ![sc, Sum.inl n]) : ∑ j, F i j = 0 := by
    simp [F, mixedTest_zero_off_orderedSlot _ _ _ _ _ hi]
  have hright (i j : Spins 2) (hj : ∀ n : Hel, j ≠ ![sc, Sum.inl n]) : F i j = 0 := by
    simp [F, mixedTest_zero_off_orderedSlot _ _ _ _ _ hj]
  rw [sum_scalarTensor_slots _ hleft]
  simp_rw [sum_scalarTensor_slots _ (hright _)]
  rw [Finset.sum_comm]
  simp only [F, p, q, mixedTest_boostedRestPair_slot hP, map_mul, Complex.conj_ofReal,
    boostedOrderedSG, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  push_cast
  have hsqrt : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  linear_combination
    ((restWeight m δ P : ℂ) ^ 2 * conj (mixedChartSpin v P b j) *
      pairKernel A c adjusted (boostedRestPair P a) (boostedRestPair P b)
        ![sc, Sum.inl i] ![sc, Sum.inl j] * mixedChartSpin u P a i) * hsqrt

end QG.Scalar.Scattering
