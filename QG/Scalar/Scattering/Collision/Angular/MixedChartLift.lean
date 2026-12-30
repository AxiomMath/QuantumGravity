import QG.Scalar.Scattering.Collision.Angular.MixedChartPairing
import QG.Scalar.Scattering.Collision.Mixed.MixedLiftPairing

/-! Conserving pairings of the narrowing packets in the common-total chart. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c}

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

/-- The packet's conserving measure gives the exact common-total normalizing
factor, with the outgoing angular integral on the outside. -/
theorem integral_pairConserving_chart (p : Packets x) {f : Shell 2 × Shell 2 → ℂ}
    (hf : Integrable f (p.measure 2 2)) :
    (∫ z, f z ∂p.measure 2 2) = (((2 * Real.pi)^4)⁻¹ : ℝ) •
      ∫ P in futureCone, ∫ b, ∫ a,
        f (boostedRestPair P a, boostedRestPair P b) ∂phaseTwo ∂phaseTwo := by
  let ν := (volume.restrict futureCone).prod (phaseTwo.prod phaseTwo)
  let k : ℝ := ((2 * Real.pi)^4)⁻¹
  have hk : 0 < k := by dsimp [k]; positivity
  have hμ : p.measure 2 2 = ENNReal.ofReal k • Measure.map pairConservationMap ν := by
    exact conservation_unique (p.coarea 2 2 (by decide) (by decide)) pairRestConservingMeasure_spec
  have hmap : Integrable f (Measure.map pairConservationMap ν) := by
    rw [hμ] at hf
    exact (integrable_smul_measure (ENNReal.ofReal_pos.mpr hk).ne'
      ENNReal.ofReal_ne_top).mp hf
  have hcomp : Integrable (f ∘ pairConservationMap) ν :=
    hmap.comp_measurable measurable_pairConservationMap
  rw [hμ, integral_smul_measure, ENNReal.toReal_ofReal hk.le,
    integral_map measurable_pairConservationMap.aemeasurable hmap.aestronglyMeasurable]
  change k • (∫ z, (f ∘ pairConservationMap) z ∂ν) = _
  rw [integral_prod _ hcomp]
  congr 1
  apply integral_congr_ae
  filter_upwards [hcomp.prod_right_ae] with P hP
  exact integral_prod_symm _ hP

/-- The lifted matrix coefficient has the actual narrow-envelope average
of the angular pairings at the varying physical totals. -/
theorem liftElement_mixedTest_chart (p : Packets x) (A : CollisionData) (full : Bool)
    {N : ℕ} (hN : 2 ≤ N) {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδm : δ < m/4)
    {u v : Angular} (hu : AngularTest u) (hv : AngularTest v)
    (hi : Integrable (contraction (mixedPairKernel A c full) (mixedTest m δ u)
      (mixedTest m δ v)) (p.measure 2 2)) :
    liftElement p (prescribedBlock A c full) N (p.inject 2 (mixedTest m δ u))
      (p.inject 2 (mixedTest m δ v)) =
        ∫ P in futureCone, ((((2 * Real.pi)^4)⁻¹) * restWeight m δ P ^ 2 : ℝ) •
          angularPair (boostedOrderedSG c A full P) (mixedChartSpin u P) (mixedChartSpin v P) := by
  rw [liftElement_mixedTest_ordered p A full hN hm hδ hδm hu hv hi,
    integral_pairConserving_chart p hi, ← integral_smul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem isOpen_futureCone.measurableSet] with P hP
  have he (a b : Angle) :
      contraction (mixedPairKernel A c full) (mixedTest m δ u) (mixedTest m δ v)
        (boostedRestPair P a, boostedRestPair P b) =
      contraction (pairKernel A c full) (mixedTest m δ u) (mixedTest m δ v)
        (boostedRestPair P a, boostedRestPair P b) := by
    classical
    unfold contraction
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h₁ : mixedPair i <;> by_cases h₂ : mixedPair j
    · simp [mixedPairKernel, h₁, h₂]
    · rw [mixedTest_spin_zero _ _ _ _ _ (fun h => h₂ ((mixedPairOccupation_two _).mp h))]
      simp
    · rw [mixedTest_spin_zero _ _ _ _ _ (fun h => h₁ ((mixedPairOccupation_two _).mp h))]
      simp
    · rw [mixedTest_spin_zero _ _ _ _ _ (fun h => h₁ ((mixedPairOccupation_two _).mp h))]
      simp
  simp_rw [he, mixedTest_contraction_boostedRestPair c A full m δ u v hP, integral_const_mul]
  rw [angularPair, mul_smul]
  rfl

end QG.Scalar.Scattering
