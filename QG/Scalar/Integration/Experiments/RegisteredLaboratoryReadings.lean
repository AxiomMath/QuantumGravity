import QG.Scalar.Integration.Experiments.RegisteredLaboratoryScattering
import QG.Scalar.Laboratory.NewtonRegistration
import QG.Scalar.Laboratory.NewtonOpening
import QG.Scalar.Measurements.Area.Theorem
import QG.Scalar.Measurements.Laboratory.Theorem6

/-! The same Newton measurement prices the tensor sign, the gates
and the area slope. The six low identities refer to the field with
the laboratory already installed. -/

noncomputable section

namespace QG.Scalar.Integration.Marked

open ScalarModel Boson Witness QG.Approximation Fields QG.Scalar.Laboratory Scattering
open Scattering.ParticleCalibration
open QG.Scalar.Measurements.Laboratory
open RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Geometry (CalibrationFit)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

/-- Joint conclusions at a single final registration, with the
installed shots and the Newton readings available before projection. -/
structure MeasuredLaboratory {c : Constants} (r : Registration c)
    {P₁ P₂ : ℕ → JointPrice} (lab : ElementaryPlan c P₁ P₂) : Prop where
  installed : lab.Installed r
  newton : NewtonRegistration r.field r.factors (r.D.background r.F r.p r.o) r.D.S completedSectors
  selected : Canonical.RadialAssignment.Selected r.field r.factors
  scattering : Canonical.Scattering r.field r.factors
  book : Canonical.ScatteringWith true r.field r.factors
  ends : Canonical.RadialGroup.RadialEnds r.factors
  principal : Canonical.ExtraRotation.Principal r.factors
  laboratory : Canonical.Laboratory r.field
  measured : MeasuredG r.field c.G
  tensor : Canonical.signedTensor r.field
  area : Canonical.AreaSlope r.field (r.D.background r.F r.p r.o) c.G

set_option backward.isDefEq.respectTransparency false in
/-- Apply the ordered collision and the small-energy interval after
choosing the upper frame. The late maps can include the entire
marked opening. -/
theorem laboratory_readings {c : Constants} {r₀ cap horizon : ℝ}
    (D : RegisteredSlab c r₀ cap horizon) {A : CollisionData} {ρ : ℝ}
    (collision : SmoothMixedCollision c A ρ)
    (S : RadialRegistration.Selection c (adjusted A collision.adjustment))
    (h₀ : A.adjust = 0)
    (prices : ∀ {x : Realized c} (p : Packets x), LateOrdinaryRows p (adjusted A collision.adjustment))
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
      S.blocks.trialPower (einsteinTable c ℓ hℓ))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (hU : U.fit = S.fit) (action : FittedFieldAction S.fit)
    {n j₀ : ℕ} {η : ℝ} {cube : WickVertexCubeFamily n}
    (Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows)
    (Q V binding clock occupied emission : FactorMap (elementaryBoundary c))
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants)
    {P₁ P₂ : ℕ → JointPrice} (lab : ElementaryPlan c P₁ P₂)
    (tail : RadialRegistration.FieldTail Q V binding clock occupied emission) {e : ℝ} (he : 0 < e)
    (fixes : ∀ Y ∈ [emission.map, occupied.map, clock.map.symm, binding.map, V.map, Q.map],
      ∀ v, boundedEnergy (RadialRegistration.base c) e v → Y v = v) :
    let P := calibratedPrincipal S cal (S.bounds U hU) (Z.regular Q) V
    let F := P.extend binding clock occupied emission
    let p := (registeredPlans F m k).1
    let o := operating S F ps G .final
    let r := QG.Scalar.Measurements.Laboratory.registered D F p o
    NewtonRegistration r.field r.factors (D.background F p o) D.S completedSectors →
      lab.Installed r → MeasuredLaboratory r lab := by
  intro P F p o r newton installed
  obtain ⟨selected, scattering, book, ends, principal⟩ := laboratory_scattering D collision S h₀
    prices cal hU action Z Q V binding clock occupied emission m k ps G tail he fixes
  obtain ⟨measured, tensor⟩ := newton_calibration_of_kicks_and_terminal_rms r.field
    (D.background F p o) newton.kicks newton.terminal
  exact ⟨installed, newton, selected, scattering, book, ends, principal,
    installed.conclusions.1, measured, tensor,
    QG.Scalar.Measurements.Area.areaSlope r.field (D.background F p o) measured newton.assigned completedSectors
      whiteBasis newton.boundary newton.upper.form⟩

end QG.Scalar.Integration.Marked
