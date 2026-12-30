import QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleSupport
import QG.Scalar.Scattering.PhaseSpace.PairConservation

/-! The three-body rest measure in last-leg momentum and pair-rest direction
coordinates, and its positivity on open patches hit by these coordinates. -/

noncomputable section
open Filter MeasureTheory Set Function
open scoped ENNReal Topology InnerProductSpace

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel

set_option maxHeartbeats 350000

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

/-- In the unit-rest frame the residual pair is timelike iff the last leg
has energy below one half. Its null boundary contributes no measure. -/
def tripleLastLegDomain : Set Space3 := {k | ‖k‖ < 1/2}

theorem isOpen_tripleLastLegDomain : IsOpen tripleLastLegDomain :=
  isOpen_lt continuous_norm continuous_const

private theorem tripleLastLegDomain_iff (k : Space3) :
    (1, 0) - nullVec k ∈ futureCone ↔ k ∈ tripleLastLegDomain := by
  change ‖(0 : Space3) - k‖ < 1 - ‖k‖ ↔ ‖k‖ < 1/2
  rw [zero_sub, norm_neg]
  constructor <;> intro h <;> linarith

/-- The first two momenta of a three-particle unit-rest tuple come from the
residual pair of total `(1, 0) - nullVec k`; the last momentum is `k`. -/
def triplePairCoordinates (z : Space3 × Angle) : Shell 3 :=
  Fin.snoc (boostedRestPair ((1, 0) - nullVec z.1) z.2) z.1

theorem measurable_triplePairCoordinates : Measurable triplePairCoordinates := by
  have hP : Measurable (fun k : Space3 => (1, 0) - nullVec k) := by unfold nullVec; fun_prop
  have hpair := measurable_boostedRestPair.comp ((hP.comp measurable_fst).prodMk measurable_snd)
  exact (measurable_shell_snoc 2).comp (hpair.prodMk measurable_fst)

private theorem continuousAt_triplePairCoordinates {z : Space3 × Angle}
    (hz : z.1 ∈ tripleLastLegDomain) : ContinuousAt triplePairCoordinates z := by
  have hP : Continuous (fun k : Space3 => (1, 0) - nullVec k) := by unfold nullVec; fun_prop
  let G (p : Space3 × Angle) : Four × Angle := ((1, 0) - nullVec p.1, p.2)
  have hG : Continuous G := (hP.comp continuous_fst).prodMk continuous_snd
  have htimelike : (G z).1 ∈ futureCone := (tripleLastLegDomain_iff z.1).mpr hz
  have hpair : ContinuousAt ((fun p : Four × Angle => boostedRestPair p.1 p.2) ∘ G) z :=
    (continuousAt_boostedRestPair htimelike).comp hG.continuousAt
  refine continuousAt_pi.mpr fun i => ?_
  fin_cases i
  · exact (continuous_apply (0 : Fin 2)).continuousAt.comp hpair
  · exact (continuous_apply (1 : Fin 2)).continuousAt.comp hpair
  · exact continuous_fst.continuousAt

theorem triplePairCoordinates_total (z : Space3 × Angle) (hz : z.1 ∈ tripleLastLegDomain) :
    total (triplePairCoordinates z) = (1, 0) := by
  rw [triplePairCoordinates, total_shell_snoc,
    total_boostedRestPair _ ((tripleLastLegDomain_iff z.1).mpr hz), sub_add_cancel]

/-- This is the exact product formula for the physical unit-rest
three-particle measure. -/
theorem measurePreserving_triplePairCoordinates :
    MeasurePreserving triplePairCoordinates
      ((occupationLegMeasure.restrict tripleLastLegDomain).prod phaseTwo)
      (occupationRestMeasure 1) := by
  refine ⟨measurable_triplePairCoordinates, ?_⟩
  apply Measure.ext_of_lintegral
  intro F hF
  have h := hF.comp measurable_triplePairCoordinates
  rw [lintegral_map hF measurable_triplePairCoordinates]
  change (∫⁻ p, (F ∘ triplePairCoordinates) p
    ∂(occupationLegMeasure.restrict tripleLastLegDomain).prod phaseTwo) = _
  rw [lintegral_prod _ h.aemeasurable, lintegral_occupationRestMeasure 1 hF, occupationFibreIntegral]
  simp only [occupationFibreIntegral]
  rw [← lintegral_indicator isOpen_tripleLastLegDomain.measurableSet]
  apply lintegral_congr
  intro k
  by_cases hk : k ∈ tripleLastLegDomain
  · rw [indicator_of_mem hk, ite_eq_left ((tripleLastLegDomain_iff k).mpr hk)]
    rfl
  · rw [indicator_of_notMem hk, ite_eq_right (fun hP => hk ((tripleLastLegDomain_iff k).mp hP))]

private theorem volume_ac_occupationLegMeasure : (volume : Measure Space3) ≪ occupationLegMeasure := by
  unfold occupationLegMeasure
  apply withDensity_absolutelyContinuous' measurable_occupationLegWeight.aemeasurable
  have hne : ∀ᵐ k ∂(volume : Measure Space3), k ≠ 0 := by simp [ae_iff, measure_singleton]
  filter_upwards [hne] with k hk
  have hnorm : 0 < ‖k‖ := norm_pos_iff.mpr hk
  exact (ENNReal.ofReal_pos.mpr (by unfold legMeasure; positivity [Real.pi_pos])).ne'

/-- Any open triple patch hit by a timelike residual pair has positive
physical rest measure. The complementary open patches use the same law. -/
theorem occupationRestMeasure_one_pos_of_open {U : Set (Shell 3)} (hU : IsOpen U)
    {z : Space3 × Angle} (hz : z.1 ∈ tripleLastLegDomain)
    (hUq : triplePairCoordinates z ∈ U) :
    0 < occupationRestMeasure 1 U := by
  let V : Set (Space3 × Angle) := triplePairCoordinates ⁻¹' U ∩ (tripleLastLegDomain ×ˢ univ)
  have hpre := (continuousAt_triplePairCoordinates hz).preimage_mem_nhds (hU.mem_nhds hUq)
  have hdom : tripleLastLegDomain ×ˢ (univ : Set Angle) ∈ 𝓝 z :=
    prod_mem_nhds_iff.mpr ⟨isOpen_tripleLastLegDomain.mem_nhds hz, univ_mem⟩
  obtain ⟨K, A, hK, hk, hA, ha, hsub⟩ := mem_nhds_prod_iff'.mp
    (show V ∈ 𝓝 (z.1,z.2) from inter_mem hpre hdom)
  have hKD : K ⊆ tripleLastLegDomain := fun k hKk => (hsub (mk_mem_prod hKk ha)).2.1
  have hKpos : 0 < occupationLegMeasure K := by
    apply pos_iff_ne_zero.mpr
    exact fun h0 => hK.measure_ne_zero volume ⟨z.1, hk⟩ (volume_ac_occupationLegMeasure h0)
  have hApos : 0 < phaseTwo A := by
    let _ : Measure.IsOpenPosMeasure solid := by unfold solid; infer_instance
    unfold phaseTwo
    rw [Measure.smul_apply, smul_eq_mul]
    apply pos_iff_ne_zero.mpr
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity [Real.pi_pos])).ne'
      (hA.measure_ne_zero solid ⟨z.2, ha⟩)
  rw [← measurePreserving_triplePairCoordinates.map_eq,
    Measure.map_apply measurable_triplePairCoordinates hU.measurableSet]
  apply lt_of_lt_of_le _ (measure_mono (fun p hp => (hsub hp).1))
  rw [Measure.prod_prod, Measure.restrict_apply hK.measurableSet, inter_eq_left.mpr hKD]
  exact pos_iff_ne_zero.mpr (mul_ne_zero hKpos.ne' hApos.ne')

end QG.Scalar.Scattering.AnnularFrame
