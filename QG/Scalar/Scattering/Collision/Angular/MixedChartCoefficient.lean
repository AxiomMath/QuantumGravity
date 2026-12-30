import QG.Scalar.Scattering.Collision.Angular.MixedChartInjection

/-! The auxiliary compression pairing in the physical angular chart. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c}

private theorem mixedChartLabel_spin_zero (f : Four → Angular) (k : Shell 2) (i : Spins 2)
    (hi : ¬mixedPairOccupation i) : mixedChartLabel f k i = 0 := by
  apply mixedChartLabel_zero_off_slot
  rintro a rfl
  apply hi
  rw [mixedPairOccupation_two]
  exact Or.inl ⟨rfl, by simp [sc]⟩

private theorem symmetrize_mixedChartLabel_spin_zero (f : Four → Angular) (k : Shell 2)
    (i : Spins 2) (hi : ¬mixedPair i) : symmetrize (mixedChartLabel f) k i = 0 := by
  unfold symmetrize
  rw [Finset.sum_eq_zero fun σ _ => ?_, zero_div]
  exact mixedChartLabel_spin_zero f _ _ (fun h =>
    hi ((mixedPair_perm i σ).mp ((mixedPairOccupation_two _).mp h)))

private theorem contraction_mixedChartLabel (A : CollisionData) (full : Bool)
    (f g : Four → Angular) {P : Four} (hP : P ∈ futureCone) (a b : Angle) :
    contraction (mixedPairKernel A c full) (mixedChartLabel f) (mixedChartLabel g)
      (boostedRestPair P a, boostedRestPair P b) =
    ∑ j : Hel, ∑ i : Hel, conj (g P b j) * boostedOrderedSG c A full P b a j i * f P a i := by
  let p := boostedRestPair P a
  let q := boostedRestPair P b
  let F (i j : Spins 2) := conj (mixedChartLabel g q j) * mixedPairKernel A c full p q i j *
    mixedChartLabel f p i
  change (∑ i, ∑ j, F i j) = _
  have hleft (i : Spins 2) (hi : ∀ n : Hel, i ≠ ![sc, Sum.inl n]) : ∑ j, F i j = 0 := by
    simp [F, mixedChartLabel_zero_off_slot f _ _ hi]
  have hright (i j : Spins 2) (hj : ∀ n : Hel, j ≠ ![sc, Sum.inl n]) : F i j = 0 := by
    simp [F, mixedChartLabel_zero_off_slot g _ _ hj]
  rw [sum_scalarTensor_slots _ hleft]
  simp_rw [sum_scalarTensor_slots _ (hright _)]
  rw [Finset.sum_comm]
  have hm (j : Hel) : mixedPair ![sc, Sum.inl j] := Or.inl ⟨rfl, by simp [sc]⟩
  simp only [F, p, q, mixedChartLabel_boosted _ hP, map_mul, Complex.conj_ofReal,
    boostedOrderedSG, mixedPairKernel, hm, and_self, ite_true]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hsqrt : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  linear_combination (conj (g P b j) * pairKernel A c full p q ![sc, Sum.inl i]
    ![sc, Sum.inl j] * f P a i) * hsqrt

/-- The mixed lift on two chart columns is the integral of the prescribed
angular matrix coefficients over their common physical total. -/
theorem liftElement_mixedChartLabel (p : Packets x) (A : CollisionData) (full : Bool)
    {N : ℕ} (hN : 2 ≤ N) {f g : Four → Angular}
    (hf : Ordered (cartesian c (mixedChartLabel f)))
    (hg : Ordered (cartesian c (mixedChartLabel g)))
    (hi : Integrable (contraction (mixedPairKernel A c full) (mixedChartLabel f)
      (mixedChartLabel g)) (p.measure 2 2)) :
    liftElement p (prescribedBlock A c full) N (p.inject 2 (mixedChartLabel f))
      (p.inject 2 (mixedChartLabel g)) =
    ((((2 * Real.pi)^4)⁻¹) : ℝ) • ∫ P in futureCone,
      angularPair (boostedOrderedSG c A full P) (f P) (g P) := by
  rw [liftElement_two_two p _ hN hf hg]
  change (∫ z, contraction (pairKernel A c full) (symmetrize (mixedChartLabel f))
    (symmetrize (mixedChartLabel g)) z ∂p.measure 2 2) = _
  have he (z) : contraction (pairKernel A c full) (symmetrize (mixedChartLabel f))
      (symmetrize (mixedChartLabel g)) z =
      contraction (mixedPairKernel A c full) (symmetrize (mixedChartLabel f))
        (symmetrize (mixedChartLabel g)) z := by
    unfold contraction
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases ha : mixedPair i <;> by_cases hb : mixedPair j
    · simp [mixedPairKernel, ha, hb]
    · simp [symmetrize_mixedChartLabel_spin_zero _ _ _ hb]
    · simp [symmetrize_mixedChartLabel_spin_zero _ _ _ ha]
    · simp [symmetrize_mixedChartLabel_spin_zero _ _ _ ha]
  simp_rw [he]
  rw [(symmetrize_integrable (p.coarea 2 2 (by decide) (by decide))
    (mixedPairKernel_permutation A c full) _ _ hi).2, integral_pairConserving_chart p hi]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem isOpen_futureCone.measurableSet] with P hP
  simp_rw [contraction_mixedChartLabel A full f g hP]
  rfl

end QG.Scalar.Scattering
