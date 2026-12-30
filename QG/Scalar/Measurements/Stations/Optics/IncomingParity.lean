import QG.Scalar.Measurements.NullFaces.Charts.SeedVacuumFace
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimSeedBranch

/-! Scalar reflection does not change the lapse, conformal factor or shift
on a qualified singleton. This is reflection in the seed amplitude at a
fixed signed date. -/

noncomputable section
open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null
open scoped Topology ContDiff

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory QG.Scalar.Laboratory.PilotGrazingAmbient QG.Scalar.Laboratory.PilotGrazingNewtonMargin Fields
open QG.Scalar.Geometry
open private singletonPsi singletonConformal singletonLapse singletonShift
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube
open private rimSeed_amp_scalar from QG.Scalar.Measurements.Survey.Apparatus.PilotRimSeedBranch
open private reflect_energyData_scaled from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private xNorm_congr from QG.Scalar.Geometry.Spacetime.Restart
open private seedRaw_regularDate from QG.Scalar.Measurements.NullFaces.Charts.SeedRawRegularFields

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {p : Param} {z : Label} {t : ℝ}

/-- The signed incoming velocity of the actual restart in ADM coordinates. -/
def incomingSpeed (e : Canonical.Background x) (z : Label) :=
  seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)

theorem incomingSpeed_zero (ht : Canonical.Regular e [(0,t)]) (r : ℝ) :
    incomingSpeed e 0 (t,r) = 1 := by
  obtain ⟨hψ,hα,hβ⟩ := seedVacuum_axis ht r
  simp [incomingSpeed,seedUpper_speed,hψ,hα,hβ]

theorem incomingSpeed_reflect (hz : Seed c χ p z)
    (ht : Canonical.Regular e [(z,t)]) (r : ℝ) :
    incomingSpeed e (-z) (t,r) = incomingSpeed e z (t,r) := by
  let y := energyData c z
  let y' := energyData c (-z)
  have hs : ScalarParity.reflect y =ᵐ[volume] y' := by
    have h := reflect_energyData_scaled (rimSeed_amp_scalar hz) 1
    rw [one_smul] at h
    exact h.trans (EventuallyEq.of_eq (congrArg (energyData c) (neg_one_smul ℝ z)))
  obtain ⟨d,hd,hy,hSize,hTime⟩ := seedRaw_regularDate ht
  have hStart : Canonical.restart e [(z,0)] 0 = y := by simp [Canonical.restart,Canonical.follow,y]
  rw [hStart] at hy hSize
  have hn : xNorm 6 (ScalarParity.reflect y) ≤ d := by
    rwa [ScalarParity.xNorm_reflect]
  have hSize' : xNorm 6 y' ≤ d := by rwa [← xNorm_congr hs]
  have hFlow := flowCongr e (ScalarParity.smooth_reflect hy) hd hn hs hTime
  have he : e.flow y' t =ᵐ[volume] ScalarParity.reflect (e.flow y t) :=
    hFlow.symm.trans (ScalarParity.flow_reflect e hy hd hSize hTime)
  obtain ⟨hb,hw,_⟩ := (e.evolution y d hy hSize hd).1.2 t (abs_le.mp hTime)
  obtain ⟨hb',hw',_⟩ := (e.evolution y' d (Canonical.CarrierLabels.smoothLabels c (-z))
    hSize' hd).1.2 t (abs_le.mp hTime)
  have hl : e.lift (Canonical.segment e [(-z,0)] 0 t) = e.lift (Canonical.segment e [(z,0)] 0 t) := by
    have hh := (e.liftDescends _ _ hb' (ScalarParity.inBall_reflect hb) hw'
      (ScalarParity.smooth_reflect hw) he).trans (ScalarParity.lift_reflect e hb hw)
    simpa [Canonical.segment,Canonical.restart,Canonical.follow,y,y'] using hh
  simp only [incomingSpeed,seedUpper_speed,singletonPsi,singletonConformal,
    singletonLapse,singletonShift,hl]

end QG.Scalar.Measurements.Stations
