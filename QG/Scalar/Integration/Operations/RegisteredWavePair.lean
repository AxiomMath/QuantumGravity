import QG.Scalar.Integration.Operations.RegisteredRadialOperating
import QG.Scalar.Integration.Operations.RegisteredEnergyRecipe
import QG.Scalar.Integration.Operations.RegisteredCommandPair
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationRegistration

/-! The two independently calibrated records on the signed spectrum. Use the selected
spectral comparison, the unmodified Borel placements and the actual graph of granted
requests on each side. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredEnergyOrigin

open ScalarModel Witness Boson QG.Approximation
open Canonical.Admission (Command Rule)
open QG.Scalar.Geometry (CalibrationFit)
open Scattering Scattering.ParticleCalibration

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    (F : FactorFamily (elementaryBoundary c))
    (ps : CalibrationFit → List Probe)

abbrev Grants := CalibrationFit → Command → Request completedHilbert → Prop

def operating (G : Grants) (side : CalibrationFit) : OperatingData completedHilbert :=
  registeredRadialOperating S (recipe F ps) (fun t => commandAvailability (G t))
    (fun t => (tested F ps t).1) side

theorem operating_readings (G : Grants) (side : CalibrationFit) :
    (operating S F ps G side).readings = 1 :: readings c (ps side) [1] :=
  ((recipe F ps).operating_readings side S.core.fullSignedComparisonData (fun _ _ => rfl)
    (fun _ _ _ => rfl) (commandAvailability (G side)) (tested F ps side).1).trans
      (tested F ps side).2

theorem available (G : Grants) (side : CalibrationFit) (r : Request completedHilbert) :
    (operating S F ps G side).available r = true ↔ ∃ k, G side k r :=
  commandAvailability_iff

variable {axes : WeightedAxes} {m k : ℕ → ℕ}
    (p : CutPlan F.finalLaws axes m) (q : CutPlan F.stopLaws axes k)
    {σ : ℝ} {T : Table c}
    (C : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower T)
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (b : PhysicalRadialBounds S.low U)

/-- Both measured lists and both packet disintegrations on this
registration. The final comparison includes the two complete wave
operators and single-leg identification at the actual calibration. -/
theorem waves (G : Grants)
    (hp : F.particle = C.particle)
    (hr : F.radial = RadialRegistration.factor S.core b) :
    let o := operating S F ps G
    let x := finalCut F p (o .final)
    let y := stoppedCut F q (o .stopped)
    let pf := RadialRegistration.atCut F p (o .final) S.core.fullSignedPackets
    let py : Packets y := ⟨pf.inject, pf.same, pf.others, pf.measure, pf.coarea⟩
    RegisteredPair F p q (o .final) (o .stopped) ∧
      RadialRegistration.Calibrated pf A (registeredFactors F p (o .final))
        S.design.windows S.fit.region.carrierStart ∧
      GeneratorLaw py A true ∧ FullCollisionCoreBounds py A ∧
      x.Q.readings = 1 :: readings c (ps .final) [1] ∧
      y.Q.readings = 1 :: readings c (ps .stopped) [1] ∧
      x.θ.comparison = S.core.fullSignedComparisonData ∧
      y.θ.comparison = S.core.fullSignedComparisonData := by
  intro o x y pf py
  obtain ⟨h, hW, hY, hCore, hXcmp, hYcmp, _, _, hx, hy, _⟩ :=
    registeredRadialOperatingPair S (recipe F ps) (fun t => commandAvailability (G t))
      (fun t => (tested F ps t).1) p q b hr
  exact ⟨h, RadialRegistration.calibrate C F hp p (o .final) hW, hY, hCore,
    hx.trans (tested F ps .final).2, hy.trans (tested F ps .stopped).2, hXcmp, hYcmp⟩

/-- Assemble the fixed command programs at the selected fits. The
tables, visible algebras and answers precede all later probes. -/
theorem programs (initial : Grants) {I J : Type*}
    (a : Command → I) (d : Command → J)
    (P : I → CommandProgram (finalCut F p (operating S F ps initial .final)))
    (Q : J → CommandProgram (stoppedCut F q (operating S F ps initial .stopped)))
    (hP : CommandProgram.TableEvidence a P) (hQ : CommandProgram.TableEvidence d Q) :
    let G : Grants
      | .final => CommandProgram.graph a P
      | .stopped => CommandProgram.graph d Q
    let o := operating S F ps G
    let x := finalCut F p (o .final)
    let y := stoppedCut F q (o .stopped)
    let r : Rule x := CommandProgram.registeredRule a P
    let s : Rule y := CommandProgram.registeredRule d Q
    Canonical.OperatedLimits.Installed r ∧ Canonical.OperatedLimits.Installed s ∧
      (∀ k v, r.grant k v ↔ G .final k v) ∧
      (∀ k v, s.grant k v ↔ G .stopped k v) :=
  ⟨hP.installed, hQ.installed, fun _ _ => CommandProgram.registeredRule_grant a P,
    fun _ _ => CommandProgram.registeredRule_grant d Q⟩

end QG.Scalar.Integration.RegisteredEnergyOrigin
