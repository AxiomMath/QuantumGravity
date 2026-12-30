import QG.Scalar.Integration.Splitting.RegisteredSplitPrincipal
import QG.Scalar.Integration.Calibration.RegisteredSelectedWaves

/-! The calibrated particle and signed radial core, the selected
two-colour regular map and the original late apparatus all occur
in one pole and one pair of ordered ends on the actual final fit. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.RegisteredOpeningColumns

open ScalarModel Witness Boson QG.Approximation
open QG.Scalar.Geometry (CalibrationFit)
open Scattering Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open RegisteredEnergyOrigin (Probe Grants operating)
open Fields Canonical

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

def OrderedAt {c : Constants} (F : FactorFamily (elementaryBoundary c))
    {axes : WeightedAxes} {m : ℕ → ℕ} (p : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert) (u : Packets (finalCut F p o)) : Prop :=
  let X := finalCut F p o
  let f := registeredFactors F p o
  let w := Fields.field F.finalLaws p o
  CompleteWaves u f ∧ PoleCorrelation w ∧
    ∃ (z : Residues u f w) (M : Ends z) (T : Op X.H),
      z.D = markOperator w ∧
      z.vacuum = (fun j g => X.J (cutMark (lateShear c) completedSectors whiteBasis j g)) ∧
      OrderedVertex completedSectors (lateShear c) T ∧ OrderedColumns completedSectors T M

private theorem orderedAt {c : Constants} {N q j₀ : ℕ} {ε : ℝ}
    {W : RadialDelay.Windows} {cube : WickVertexCubeFamily N}
    (Z : RegisteredSplitting.Choice c cube q ε j₀ W)
    (Q : FactorMap (elementaryBoundary c)) (F : FactorFamily (elementaryBoundary c))
    {axes : WeightedAxes} {m : ℕ → ℕ} (p : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert) {u : Packets (finalCut F p o)}
    {A : CollisionData} {a : ℝ}
    (hW : RadialRegistration.Calibrated u A (registeredFactors F p o) W a)
    (hLow : LowSectorIdentities F)
    (hPlace : ∀ v, finiteCount (finalCut F p o) 2 v → F.placement.map v = v)
    (hReg : F.regular.map = Z.inner.map.trans Q.map)
    (hOuter : ∀ v, finiteCount (finalCut F p o) 1 v → Q.map v = v) :
    OrderedAt F p o u := by
  unfold OrderedAt
  exact Z.ends Q.map F p o hW hLow hPlace hReg hOuter

private theorem countAtBase {c : Constants} (F : FactorFamily (elementaryBoundary c))
    {axes : WeightedAxes} {m : ℕ → ℕ} (p : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert) {n : ℕ} {v : completedHilbert.E} :
    finiteCount (finalCut F p o) n v ↔ finiteCount (base c) n v := Iff.rfl

theorem calibratedAt {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
      S.blocks.trialPower (einsteinTable c ℓ hℓ))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (b : PhysicalRadialBounds S.low U) (F : FactorFamily (elementaryBoundary c))
    {axes : WeightedAxes} {m k : ℕ → ℕ}
    (p : CutPlan F.finalLaws axes m) (q : CutPlan F.stopLaws axes k)
    (ps : CalibrationFit → List Probe) (G : Grants)
    (hp : F.particle = cal.particle) (hr : F.radial = RadialRegistration.factor S.core b) :
    let o := operating S F ps G CalibrationFit.final
    let u := RadialRegistration.atCut F p o S.core.fullSignedPackets
    RadialRegistration.Calibrated u A (registeredFactors F p o)
      S.design.windows S.fit.region.carrierStart :=
  (RegisteredEnergyOrigin.waves S F ps p q cal b G hp hr).2.1

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
      S.blocks.trialPower (einsteinTable c ℓ hℓ))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (b : PhysicalRadialBounds S.low U)
    {a j₀ : ℕ} {ε : ℝ} {cube : WickVertexCubeFamily a}
    (Z : RegisteredSplitting.Choice c cube 25 ε j₀ S.design.windows)
    (Q V : FactorMap (elementaryBoundary c))
    {n : ℕ} {C τ : ℝ}
    {D : QG.Scalar.Binding.BindingReserveInputs.Data (base c) QG.Scalar.Binding.radiusCalibration n C τ}
    {O : RegisteredOccupiedInputs D} (L : RegisteredOpeningColumns O) (H : L.Bounds)
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants)

/-- The outer Q test also supplies the retained four-leg identity. The placement has only
the low two-sector test. -/
theorem orderedSelection
    (hV : ∀ v, finiteCount (base c) 2 v → V.map v = v)
    (hQ : ∀ v, Q.map (particleCut completedSectors 4 v) = particleCut completedSectors 4 v) :
    let P := calibratedPrincipal S cal b (Z.regular Q) V
    let F := L.family H P
    let p := (registeredPlans F m k).1
    let o := operating S F ps G CalibrationFit.final
    let u := RadialRegistration.atCut F p o S.core.fullSignedPackets
    OrderedAt F p o u := by
  intro P F p o u
  have hW : RadialRegistration.Calibrated u A (registeredFactors F p o)
      S.design.windows S.fit.region.carrierStart :=
    calibratedAt S cal b F p (registeredPlans F m k).2 ps G rfl rfl
  have hPlace : ∀ v, finiteCount (finalCut F p o) 2 v → F.placement.map v = v :=
    fun v hv => hV v ((countAtBase F p o).1 hv)
  have hReg : F.regular.map = Z.inner.map.trans Q.map := rfl
  have hOuter : ∀ v, finiteCount (finalCut F p o) 1 v → Q.map v = v :=
    fun v hv => RegisteredSplitting.outer_fixes_one Q hQ v ((countAtBase F p o).1 hv)
  have hLow : LowSectorIdentities F := L.cover H P
  have h := orderedAt Z Q F p o (u := u) hW hLow hPlace hReg hOuter
  exact h

end QG.Scalar.Integration.RegisteredOpeningColumns
