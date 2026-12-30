import QG.Scalar.Measurements.Stations.Optics.StationOpticalRegistered
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm

noncomputable section

open Filter MeasureTheory Metric
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Laboratory.PilotGrazingAmbient QG.Scalar.Laboratory.PilotGrazingNewtonMargin QG.Scalar.Geometry
open Canonical.BH.RegularFlow Canonical.BH.FractionSymbol
open private singletonConformal singletonPsi singletonLapse singletonShift
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube
open private rimSignedSeedLabel rimStrengthToAmplitude rimSignedSeedLabel_eq
  rimSignedFlowSlot rimSignedFlowSpeed from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm

set_option autoImplicit false

theorem flight_frame_time_vacuum {c : Constants} {x : Realized c}
    {e : Canonical.Background x} (F : EinsteinFlow c) (χ : Test)
    (hFlow : e.flow = F.flow) (hLift : e.lift = F.base.lift) :
    ∃ d > (0:ℝ), ∀ θ : Param, ‖θ‖ < d →
      ∀ t r : ℝ, |t| < d → |r| < d →
      let z := seedLabel c χ θ
      1/2 ≤ seedUpper_speed (singletonPsi e z) (singletonLapse e z)
        (singletonShift e z) (t,r) := by
  have hDynamics := F.dynamics (y := 0) (δ := F.size) x_zero
    (by simpa only [xNorm_zero] using F.sizes.1.le) ⟨F.sizes.1, le_rfl⟩
  have hTime : 0 ≤ F.time / F.size := (div_pos F.sizes.2.1 F.sizes.1).le
  obtain ⟨hBall, hSmooth, _⟩ := hDynamics.1.2 0 ⟨neg_nonpos.mpr hTime, hTime⟩
  have hAuxZero : F.base.lift (F.flow 0 0) = 0 :=
    (F.base.constrained _ ⟨hBall.1, hBall.2.trans_le (F.subset.trans F.gradient.subset)⟩
      hSmooth).2.2.2 hDynamics.1.1
  have hSpeedZero : rimSignedFlowSpeed F χ (0 : Param × Param) = 1 := by
    have hSeedZero : energyData c (rimSignedSeedLabel χ (0 : Param)) = 0 := by
      simp [rimSignedSeedLabel]
    have hSlotZero (i : AuxiliarySlot) : rimSignedFlowSlot F χ i (0 : Param × Param) = 0 := by
      change auxiliarySlot (F.base.lift (F.flow (energyData c (rimSignedSeedLabel χ 0)) 0))
        i (radialPoint 0) = 0
      rw [hSeedZero, hAuxZero]
      rcases i with ⟨(_ | _), (_ | _)⟩ <;> rfl
    simp only [rimSignedFlowSpeed, hSlotZero, add_zero, Real.one_rpow, one_pow, div_one]
  let reparam (q : Param × Param) := (rimStrengthToAmplitude c q.1, q.2)
  have hReparam : Continuous reparam := by
    unfold reparam rimStrengthToAmplitude
    fun_prop
  have hReparamZero : reparam 0 = 0 := by simp [reparam, rimStrengthToAmplitude]
  let speed (q : Param × Param) := rimSignedFlowSpeed F χ (reparam q)
  have hValue : speed 0 = 1 := by
    dsimp only [speed]
    rw [hReparamZero, hSpeedZero]
  have hSpeed : ContinuousAt (rimSignedFlowSpeed F χ) (reparam 0) := by
    rw [hReparamZero]
    exact (rimSignedFlowSpeed_contDiffAt F χ 0 0).continuousAt
  have hNear : ∀ᶠ q in 𝓝 (0 : Param × Param), 1 / 2 < speed q :=
    continuousAt_const.eventually_lt (hSpeed.comp hReparam.continuousAt) (by
      change (1 : ℝ) / 2 < speed 0
      rw [hValue]
      norm_num)
  obtain ⟨d, hd, hSmall⟩ := Metric.eventually_nhds_iff.mp hNear
  refine ⟨d, hd, ?_⟩
  intro θ hθ t r ht hr z
  have hIn : (θ,t,r) ∈ ball (0 : Param × Param) d := by
    rw [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
    refine ⟨hθ, ?_⟩
    rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
    exact ⟨ht, hr⟩
  have hSegment : Canonical.segment e [(z,0)] 0 t =
      F.flow (energyData c (rimSignedSeedLabel χ (rimStrengthToAmplitude c θ))) t := by
    simp [z, Canonical.segment, Canonical.restart, Canonical.follow, hFlow, rimSignedSeedLabel_eq]
  have hMatch : speed (θ,t,r) =
      seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z) (t,r) := by
    simp only [speed, reparam, rimSignedFlowSpeed, rimSignedFlowSlot, seedUpper_speed,
      singletonPsi, singletonConformal, singletonLapse, singletonShift, hSegment, hLift,
      auxiliarySlot]
  rw [← hMatch]
  exact (hSmall hIn).le

end QG.Scalar.Fields
