import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatFlux
import QG.Scalar.Measurements.Area.Traces.ScalarTrace
import QG.Scalar.Measurements.Area.Traces.TensorMaster
import QG.Scalar.Measurements.Area.Traces.TensorOpticalFourier

/-! Continuity of the optical trace derivative on the positive ray. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Scalar.Laboratory QG.Scalar.Barriers
open Area.Cone
open private fourierFactor annularScalar_cutoff from QG.Scalar.Measurements.Area.Modular.AreaFlux
open private raySlope rayPhase rayDerivative momentumAngleMeasure scalarRayKernelD scalarRayWeight
  scalarRayWeight_continuous from QG.Scalar.Measurements.Area.Traces.ScalarTrace
open private tensorMaster tensorMasterSpeed tensorMaster_hasDeriv tensorMasterSpeed_hasDeriv
  from QG.Scalar.Measurements.Area.Traces.TensorMaster
open private tensorAnnularWeight tensorAnnularWeight_data
  from QG.Scalar.Measurements.Area.Traces.TensorOpticalFourier

set_option autoImplicit false

private theorem stationRayTrace_scalar (c : Constants) (I : Band) {z : Amp} (hz : Annular z)
    (j : ModeIndex) : Continuous (deriv (flatScalarModeTrace c modes I z j)) := by
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  obtain ⟨_, b, _, hb⟩ := annularScalar_cutoff c hz
  let F := scalarRayKernelD c I z j
  let K : Set (Space3 × Angle) := closedBall (0 : Space3) b ×ˢ univ
  let : IsFiniteMeasureOnCompacts momentumAngleMeasure :=
    Measure.prod.instIsFiniteMeasureOnCompacts _ _
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_univ
  have hF : Continuous (Function.uncurry F) := by
    have hPhase : Continuous (fun q : ℝ × (Space3 × Angle) => rayDerivative q.2.1 q.2.2 q.1) := by
      unfold rayDerivative rayPhase raySlope cis
      fun_prop
    exact hPhase.mul ((scalarRayWeight_continuous c I hz j).comp continuous_snd)
  have hRestrict (r : ℝ) : (∫ p in K, F r p ∂momentumAngleMeasure) =
      ∫ p, F r p ∂momentumAngleMeasure := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    have hpB : b < ‖p.1‖ := lt_of_not_ge fun h =>
      hp ⟨by simpa only [mem_closedBall, dist_zero_right] using h, mem_univ _⟩
    simp [F, scalarRayKernelD, scalarRayWeight, hb p.1 hpB]
  have hIntegral : Continuous (fun r => ∫ p, F r p ∂momentumAngleMeasure) := by
    simpa only [hRestrict] using
      continuous_parametric_integral_of_continuous (μ := momentumAngleMeasure) hF hK
  have hDerivative : deriv (flatScalarModeTrace c modes I z j) =
      fun r => fourierFactor * (∫ p, F r p ∂momentumAngleMeasure).re :=
    funext fun r => (flatScalarTrace_hasDeriv c I hz j r).deriv
  rw [hDerivative]
  exact continuous_const.mul (Complex.continuous_re.comp hIntegral)

theorem stationRayTrace (c : Constants) (I : Band) {z : Amp} (hz : Annular z)
    {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U) (j : ModeIndex) :
    ContinuousOn (deriv (Canonical.FlatCone.profile c modes z U j)) (Ioi (0:ℝ)) := by
  by_cases hj : j.type = .scalar
  · refine (stationRayTrace_scalar c I hz j).continuousOn.congr ?_
    intro r hr
    apply EventuallyEq.deriv_eq
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact flatScalarModeTrace_eq_profile hz hU hj hs
  · let w := tensorAnnularWeight c I z j
    obtain ⟨hw, a, b, ha, hab, hW⟩ := tensorAnnularWeight_data c I hz j
    have hb : 0 ≤ b := (ha.trans hab).le
    have hwB (k : Space3) (hk : b < ‖k‖) : w k = 0 := hW k fun hm => hk.not_ge hm.2
    have hwI : Integrable w := hw.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall (0 : Space3) b)
        (fun k hk => hwB k (by simpa only [mem_closedBall, dist_zero_right, not_le] using hk)))
    have hDeg : 0 < j.degree := (by decide : 0 < 2).trans_le (j.high hj)
    have hSpeed : Continuous (tensorMasterSpeed j.degree w) :=
      continuous_iff_continuousAt.mpr fun r =>
        (tensorMasterSpeed_hasDeriv hDeg hwI hb hwB r).continuousAt
    refine hSpeed.continuousOn.congr ?_
    intro r hr
    rw [← (tensorMaster_hasDeriv hDeg hwI hb hwB r).deriv]
    apply EventuallyEq.deriv_eq
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact tensorProfile_eq_master c I hz hU j hj hs

end QG.Scalar.Measurements.Stations
