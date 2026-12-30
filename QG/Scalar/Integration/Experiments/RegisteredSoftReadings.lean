import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkedEnds
import QG.Scalar.Integration.Experiments.RegisteredDatedFromTail

/-! The two soft readings on the same measured ends as both
probabilities. Only the all-degree dated estimates enter the final
passage to scattering on the common chart. -/

noncomputable section

namespace QG.Scalar.Integration.Marked

open ScalarModel Witness Boson Canonical QG.Approximation Fields
open Scattering Scattering.RadialRegistration
open QG.Scalar.Geometry (CalibrationFit)
open RegisteredEnergyOrigin (Probe Grants)

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {A : CollisionData} {ρ : ℝ}
    (D : SmoothMixedCollision c A ρ) (S : Selection c (adjusted A D.adjustment))
    (F : FactorFamily (elementaryBoundary c)) {axes : WeightedAxes} {m k : ℕ → ℕ}
    (p : CutPlan F.finalLaws axes m) (q : CutPlan F.stopLaws axes k)
    (ps : CalibrationFit → List Probe) (G : Grants)

/-- The radial product remembers the upper fit and both lower
actions. The same ordered ends serve every smaller chart. -/
def SoftAt : Prop :=
  let o := RegisteredEnergyOrigin.operating S F ps G .final
  let X := finalCut F p o
  let f := registeredFactors F p o
  let packets := atCut F p o S.core.fullSignedPackets
  let w := Fields.field F.finalLaws p o
  Calibrated packets (adjusted A D.adjustment) f S.design.windows S.fit.region.carrierStart ∧
  ∃ R : RadialProduct.Data packets (adjusted A D.adjustment) f,
    R.M = S.mesh ∧ R.low.apply = S.low.apply ∧ R.upper.fit.map = S.fit.map ∧
    (∀ out, R.EndGraphBounds out) ∧ LowerClockPrescription R.low ∧
    (∀ {loss : ℝ}, 0 < loss → loss < 1 →
      ∀ j ℓ : ℕ, AppliedLowerGain R completedSectors loss j ℓ) ∧
    ∃ (z : Residues packets f w) (M : Ends z) (T : Op X.H),
      z.D = markOperator w ∧
      z.vacuum = (fun j g => X.J (cutMark (lateShear c) completedSectors whiteBasis j g)) ∧
      OrderedVertex completedSectors (lateShear c) T ∧ OrderedColumns completedSectors T M ∧
      AnnularFieldLimits M ∧ FieldWaves M ∧ MarkedDatedFive M ∧
      Canonical.FiveLegs M ∧ BothProbabilities M ∧ SoftDatedColumns M ∧ SoftColumns M ∧
      ((∀ d ≥ 4, ∃ b P : ℝ, 0 < P ∧ UniformDatedEnergyPairings M d b P) →
        Canonical.Scattering w f ∧ RadialAssignment.Selected w f ∧
          ScatteringWith true w f ∧
          ∀ {r₀ cap horizon : ℝ} (chart : RegisteredSlab c r₀ cap horizon),
            let w' := chart.field F p o
            let f' := chart.factors F p o
            RadialAssignment.Selected w' f' ∧ Canonical.Scattering w' f' ∧
            RadialGroup.RadialEnds f' ∧ ExtraRotation.Principal f')

theorem DatedAt.soft
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (b : PhysicalRadialBounds S.low U) (hfit : U.fit = S.fit) (hr : F.radial = factor S.core b)
    {a j₀ : ℕ} {ε : ℝ} {cube : WickVertexCubeFamily a}
    (Z : RegisteredSplitting.Choice c cube 25 ε j₀ S.design.windows)
    (Q : FactorMap (elementaryBoundary c)) (hq : F.regular = Z.regular Q)
    (h : DatedAt D S F p q ps G) {e : ℝ} (he : 0 < e) :
    let o := RegisteredEnergyOrigin.operating S F ps G .final
    let X := finalCut F p o
    let f := registeredFactors F p o
    (∀ Y ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, Q.map],
      ∀ v, boundedEnergy X e v → Y v = v) →
    SoftAt D S F p ps G := by
  intro o X f fixes
  obtain ⟨reg, cal, _, _, _, z, M, T, hD, vac, order, columns, limits, waves, marks, five,
    both, use⟩ := h
  obtain ⟨R, mesh, low, upper, graphs, prescription, gain⟩ := S.registeredLowerGain b F hr p o
  have regular : f.regular = Z.inner.map.trans Q.map := by
    change F.regular.map = _
    rw [hq]
    rfl
  obtain ⟨fast, stationary⟩ := cal.soft_columns D reg.1.2.2 R prescription S.gain rfl
    Z.scheduled Z.start Z.rotation order whiteBasis columns (O := Q.map) regular he
    (fun Y hY v hv _ => fixes Y hY v hv)
  rw [hfit] at upper
  exact ⟨cal, R, mesh, low, upper, graphs, prescription, @gain, z, M, T, hD, vac, order,
    columns, limits, waves, marks, five, both, fast, stationary, fun late => use late fast⟩

end QG.Scalar.Integration.Marked
