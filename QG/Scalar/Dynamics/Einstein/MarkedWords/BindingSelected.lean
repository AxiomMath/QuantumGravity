import QG.Scalar.Integration.Experiments.RegisteredLateAt
import QG.Scalar.Scattering.Theorem5

/-! The selected scattering witness on the calibrated Einstein field. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Witness Boson Canonical QG.Approximation Fields QG.Scalar.Integration
open Scattering Scattering.ParticleCalibration Scattering.RadialRegistration
open QG.Scalar.Geometry (CalibrationFit)
open QG.Scalar.Integration.RegisteredEnergyOrigin (Probe Grants)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

/-- The calibrated tail and its six low-energy identities supply scattering
and the selected radial assignment on the same restricted field. -/
theorem binding_selected {c : Constants} {A : CollisionData} {ρ : ℝ}
    (collision : SmoothMixedCollision c A ρ) (S : Selection c (adjusted A collision.adjustment))
    (h₀ : A.adjust = 0)
    (hprice : ∀ {x : Realized c} (p : Packets x), LateOrdinaryRows p (adjusted A collision.adjustment))
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
      S.blocks.trialPower (einsteinTable c ℓ hℓ))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (he : U.fit = S.fit) (hfit : FittedFieldAction S.fit)
    {a j₀ : ℕ} {ε : ℝ} {cube : WickVertexCubeFamily a}
    (Z : RegisteredSplitting.Choice c cube 25 ε j₀ S.design.windows)
    (Q V : FactorMap (elementaryBoundary c))
    (binding clock occupied emission : FactorMap (elementaryBoundary c)) (m k : ℕ → ℕ)
    (ps : CalibrationFit → List Probe) (G : Grants)
    {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon) :
    let P := calibratedPrincipal S cal (S.bounds U he) (Z.regular Q) V
    let F := P.extend binding clock occupied emission
    let p := (registeredPlans F m k).1
    let o := RegisteredEnergyOrigin.operating S F ps G
    let X := finalCut F p (o .final)
    let f := registeredFactors F p (o .final)
    ∀ (_tail : FieldTail Q V binding clock occupied emission) (e : ℝ), 0 < e →
      (∀ Y ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, Q.map],
        ∀ v, boundedEnergy X e v → Y v = v) →
      Canonical.RadialAssignment.Selected (D.field F p (o .final)) (D.factors F p (o .final)) ∧
      Canonical.Scattering (D.field F p (o .final)) (D.factors F p (o .final)) := by
  intro P F p o X f tail e hE fixes
  obtain ⟨reg, hCal, _, pole, book, R, _, _, _, _, bands, _, prescription,
    _, _, _, _, vacuum, order, columns, annular, _⟩ :=
    S.registeredLate collision h₀ cal he hfit Z tail hprice m k (o .final) (o .stopped) e hE fixes
  obtain ⟨_, _, _, _, _, _, _, selected, _⟩ :=
    hCal.scatteringReadings (Q := Q.map) collision reg.1.2.2 R bands prescription S.gain (hprice _)
      rfl order whiteBasis rfl vacuum columns Z.scheduled Z.start Z.rotation rfl hE fixes pole annular book
  have principal : ExtraRotation.Principal f := by
    apply principalOfPlacement X f reg.1.2.2
    intro v
    apply tail.place
    unfold finiteCount
    norm_num only [Nat.cast_ofNat]
    let P₂ := X.F.number.P (Iic 2)
    change (P₂ * P₂) v = P₂ v
    unfold P₂
    rw [← X.F.number.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  obtain ⟨hSelected, hScattering, _, _⟩ := D.selectedScattering F p (o .final) selected hCal.ends principal
  exact ⟨hSelected, hScattering⟩

end QG.Scalar.Dynamics.Einstein
