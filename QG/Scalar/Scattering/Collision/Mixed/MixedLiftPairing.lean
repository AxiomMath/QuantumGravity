import QG.Scalar.Scattering.Collision.Angular.MixedChartPairing
import QG.Scalar.Scattering.Collision.Angular.MixedPairRelabel
import QG.Scalar.Scattering.Collision.Angular.MixedPairPackets
import QG.Scalar.Scattering.Clustering.NoSpectators
import QG.Scalar.Scattering.PhaseSpace.Integrated

/-! The exact two-body entry of the physical generator on narrowing tests. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace QG.Scalar.Scattering
open ScalarModel
variable {c : Constants} {x : Realized c}

theorem liftElement_two_two (p : Packets x) (M : BlockLaw) {N : ℕ} (hN : 2 ≤ N)
    {u v : Sector 2} (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v)) :
    liftElement p M N (p.inject 2 u) (p.inject 2 v) =
      ∫ z, contraction (M 2 2) (symmetrize u) (symmetrize v) z ∂p.measure 2 2 := by
  rw [liftElement_inject p M N hN hN hu hv,
    Finset.sum_eq_single_of_mem 0 (by decide)]
  · exact lifted_no_spectators p M (by decide) (by decide) hu hv
  · intro n _ hn
    have h : ¬ 2 ≤ 2 - n := by omega
    simp [lifted, h]

private theorem symmetrize_mixedTest_spin_zero (m δ : ℝ) (u : Angular) (k : Shell 2)
    (i : Spins 2) (hi : ¬mixedPair i) : symmetrize (mixedTest m δ u) k i = 0 := by
  classical
  unfold symmetrize
  rw [Finset.sum_eq_zero fun σ _ => ?_, zero_div]
  exact mixedTest_spin_zero _ _ _ _ _ (fun h => hi ((mixedPair_perm i σ).mp
    ((mixedPairOccupation_two _).mp h)))

theorem contraction_mixedPairKernel_symmetrize (A : CollisionData) (c : Constants)
    (full : Bool) (m δ : ℝ) (u v : Angular) (z : Shell 2 × Shell 2) :
    contraction (pairKernel A c full) (symmetrize (mixedTest m δ u))
      (symmetrize (mixedTest m δ v)) z =
    contraction (mixedPairKernel A c full) (symmetrize (mixedTest m δ u))
      (symmetrize (mixedTest m δ v)) z := by
  classical
  unfold contraction
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : mixedPair i <;> by_cases hj : mixedPair j
  · simp [mixedPairKernel, hi, hj]
  · simp [symmetrize_mixedTest_spin_zero _ _ _ _ _ hj]
  · simp [symmetrize_mixedTest_spin_zero _ _ _ _ _ hi]
  · simp [symmetrize_mixedTest_spin_zero _ _ _ _ _ hi]

/-- The exact mixed pair element equals its ordered representative for both
prescriptions. The statement uses the physical mixed kernel before taking
its exponential. -/
theorem liftElement_mixedTest_ordered (p : Packets x) (A : CollisionData) (full : Bool)
    {N : ℕ} (hN : 2 ≤ N) {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδm : δ < m/4)
    {u v : Angular} (hu : AngularTest u) (hv : AngularTest v)
    (hi : Integrable (contraction (mixedPairKernel A c full) (mixedTest m δ u)
      (mixedTest m δ v)) (p.measure 2 2)) :
    liftElement p (prescribedBlock A c full) N (p.inject 2 (mixedTest m δ u))
      (p.inject 2 (mixedTest m δ v)) =
        ∫ z, contraction (mixedPairKernel A c full) (mixedTest m δ u)
          (mixedTest m δ v) z ∂p.measure 2 2 := by
  rw [liftElement_two_two p _ hN (mixedTest_ordered c hm hδ hδm hu)
    (mixedTest_ordered c hm hδ hδm hv)]
  change (∫ z, contraction (pairKernel A c full) (symmetrize (mixedTest m δ u))
    (symmetrize (mixedTest m δ v)) z ∂p.measure 2 2) = _
  simp_rw [contraction_mixedPairKernel_symmetrize]
  exact (symmetrize_integrable (p.coarea 2 2 (by decide) (by decide))
    (mixedPairKernel_permutation A c full) _ _ hi).2

end QG.Scalar.Scattering
