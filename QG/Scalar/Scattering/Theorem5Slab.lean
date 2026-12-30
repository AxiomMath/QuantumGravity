import QG.Scalar.Scattering.Theorem5
import QG.Scalar.Integration.Experiments.RegisteredLateAt

/-! Use the marked installation on its own registered field. All six
low identities and the two-colour equality refer to that same cut. -/

noncomputable section
namespace QG.Scalar.Scattering.RadialRegistration
open ScalarModel Boson Witness Canonical QG.Approximation Fields QG.Scalar.Integration
open QG.Scalar.Geometry (CalibrationFit)
open QG.Scalar.Integration.RegisteredEnergyOrigin (Probe Grants)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

/-- The final comparison on the measured line. Retain the physical radial product and both
measured probabilities before applying the restriction to the common chart. -/
theorem Selection.theoremFiveOnSlab {c : Constants} {A : CollisionData} {τ : ℝ}
    (D : SmoothMixedCollision c A τ) (S : Selection c (adjusted A D.adjustment))
    (F : FactorFamily (elementaryBoundary c)) {axes : WeightedAxes} {m : ℕ → ℕ}
    (p : CutPlan F.finalLaws axes m) (ps : CalibrationFit → List Probe) (G : Grants)
    {N j₀ : ℕ} {ε : ℝ} {cube : WickVertexCubeFamily N}
    (Z : RegisteredSplitting.Choice c cube 25 ε j₀ S.design.windows)
    (Q : FactorMap (elementaryBoundary c)) (hreg : F.regular = Z.regular Q)
    (late : QG.Scalar.Integration.Marked.LateAt D S F p ps G) {e : ℝ} (he : 0 < e) :
    let o := RegisteredEnergyOrigin.operating S F ps G .final
    let X := finalCut F p o
    let w := Fields.field F.finalLaws p o
    let f := registeredFactors F p o
    let packets := atCut F p o S.core.fullSignedPackets
    (∀ Y ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, Q.map],
      ∀ v, boundedEnergy X e v → Y v = v) →
    ∃ (R : RadialProduct.Data packets (adjusted A D.adjustment) f)
      (z : Residues packets f w) (M : Ends z),
      R.M = S.mesh ∧ R.low.apply = S.low.apply ∧ R.upper.fit.map = S.fit.map ∧
      R.ϑ = trialPhysicalLogCutoff c ∧ R.bands = canonicalActiveBands ∧
      (∀ out, R.EndGraphBounds out) ∧ LowerClockPrescription R.low ∧
      (∀ d ≥ 4, ∃ b P : ℝ, 0 < P ∧ UniformDatedEnergyPairings M d b P) ∧
      HardEstimates M ∧ Canonical.FiveLegs M ∧ BothProbabilities M ∧
      SoftDatedColumns M ∧ SoftColumns M ∧ RadialAssignment.Selected w f ∧
      Canonical.Scattering w f ∧ ScatteringWith true w f ∧
      ∀ {r₀ cap horizon : ℝ} (L : RegisteredSlab c r₀ cap horizon),
        let w' := L.field F p o
        let f' := L.factors F p o
        RadialAssignment.Selected w' f' ∧ Canonical.Scattering w' f' ∧
          ScatteringWith true w' f' ∧ RadialGroup.RadialEnds f' ∧ ExtraRotation.Principal f' := by
  intro o X w f packets fix
  obtain ⟨hcal,cl,pole,pair,R,z,M,T,mesh,low,upper,cut,bands,graphs,hp,gain,price,
    _,vac,order,columns,_,waves,_,five,both,fast,soft,_,_,use⟩ := late
  have ha : Assigned X f := (F.finalLaws.registeredAssignment p o f rfl rfl).1.2.2
  have regular : f.regular = Z.inner.map.trans Q.map := by
    change F.regular.map = _
    rw [hreg]
    rfl
  have changes := hcal.late_marked_change_of_angular D ha R bands hp gain price rfl order
    whiteBasis rfl vac columns Z.scheduled Z.start Z.rotation regular he fix (D.late_angular_all packets)
  obtain ⟨hard,dated,selected,original,book,charts⟩ := use changes
  refine ⟨R,z,M,mesh,low,upper,cut,bands,graphs,hp,dated,hard,five,both,fast,soft,
    selected,original,book,?_⟩
  intro r₀ cap horizon L w' f'
  obtain ⟨sel,article,ends,rotation⟩ := charts L
  have escape := D.mixedEscape hcal.generator
  have sub := D.subleading hcal.core hcal.generator
  let u := ChartRestriction.packets X L.positive L.chart packets
  let z' : Residues u f' w' := { z with }
  let M' : Ends z' := { M with }
  exact ⟨sel,article,⟨recoil_canonical_polynomial c,pole,
    ChartRestriction.cluster X L.positive L.chart cl,_,u,z',M',hcal.generator,hcal.ceilings,
    hcal.separation,hcal.deflection,escape,sub,
    hcal.complete,waves,hard,five,both,soft,pair⟩,ends,rotation⟩

end QG.Scalar.Scattering.RadialRegistration
