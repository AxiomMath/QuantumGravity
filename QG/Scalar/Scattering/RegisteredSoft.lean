import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkedEnds
import QG.Scalar.Scattering.RegisteredFive

/-! Both soft tests with the measured prescription and the same
ordered ends as the two production probabilities. -/

noncomputable section

namespace QG.Scalar.Scattering.RadialRegistration.Selection
open ScalarModel Witness Boson Canonical QG.Approximation ParticleCalibration Fields
open QG.Scalar.Integration.RegisteredSplitting

variable {c : Constants} {A : CollisionData} {τ : ℝ} (D : SmoothMixedCollision c A τ)
    (S : Selection c (adjusted A D.adjustment))
local notation "V₀" => physicalReserveData S.core.fullSignedRealization S.blocks
  (trialPhysicalLogCutoff c) S.reserve

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2600000

/-- On this registration the four general late pairings suffice
to obtain the original and retained scattering statements. -/
theorem registeredSoft (h₀ : A.adjust = 0)
    {σ : ℝ} {T : Table c}
    (C : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower T)
    {U : UpperClock.Data S.design V₀} (he : U.fit = S.fit) (hfit : FittedFieldAction S.fit)
    {N j₀ : ℕ} {cube : WickVertexCubeFamily N} {ε : ℝ}
    (Z : Choice c cube 25 ε j₀ S.design.windows)
    {Q V B K O E : FactorMap (elementaryBoundary c)} (tail : FieldTail Q V B K O E)
    (m k : ℕ → ℕ) (o s : OperatingData completedHilbert) :
    let F := family C.particle (factor S.core (S.bounds U he)) (Z.regular Q) V B K O E
    let plans := QG.Scalar.Integration.registeredPlans F m k
    let ops := operating S.core o
    let X := QG.Scalar.Integration.finalCut F plans.1 ops
    let p := atCut F plans.1 ops S.core.fullSignedPackets
    let f := QG.Scalar.Integration.registeredFactors F plans.1 ops
    let w := Fields.field F.finalLaws plans.1 ops
    ∀ e > (0 : ℝ), (∀ Y ∈
      [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, Q.map],
      ∀ v, boundedEnergy X e v → Y v = v) →
    QG.Scalar.Integration.RegisteredPair F plans.1 plans.2 ops s ∧
    Calibrated p (adjusted A D.adjustment) f S.design.windows S.fit.region.carrierStart ∧
    CompleteWaves p f ∧ PoleCorrelation w ∧ BookPair c (adjusted A D.adjustment) ∧
    ∃ R : RadialProduct.Data p (adjusted A D.adjustment) f,
      R.M = S.mesh ∧ R.low.apply = S.low.apply ∧ R.upper.fit.map = U.fit.map ∧
      (∀ out, R.EndGraphBounds out) ∧ LowerClockPrescription R.low ∧
    ∃ (z : Residues p f w) (M : Ends z) (T : Op X.H),
      z.D = markOperator w ∧
      z.vacuum = (fun j g => X.J (cutMark (lateShear c) completedSectors whiteBasis j g)) ∧
      OrderedVertex completedSectors (lateShear c) T ∧ OrderedColumns completedSectors T M ∧
      AnnularFieldLimits M ∧ FieldWaves M ∧ MarkedDatedFive M ∧
      Canonical.FiveLegs M ∧ BothProbabilities M ∧ SoftDatedColumns M ∧ SoftColumns M ∧
      ((∀ d ≥ 4, ∃ b P : ℝ, 0 < P ∧ UniformDatedEnergyPairings M d b P) →
        Canonical.Scattering w f ∧ RadialAssignment.Selected w f ∧
        ScatteringWith true w f) := by
  intro F plans ops X p f w e he₀ hfix
  obtain ⟨reg,hcal,hw,hpole,hpair,z,M,T',hD,hvac,hT,hm,hfield,hwaves,marks,five,both,huse⟩ :=
    S.registeredFive D h₀ C he hfit Z tail m k o s e he₀ hfix
  obtain ⟨_,_,R,hmesh,hlow,hmap,hgraph,hp,_⟩ :=
    S.registeredPrescription C (S.bounds U he) (Z.regular Q) V B K O E m k o s
  obtain ⟨hd,hs⟩ := hcal.soft_columns D reg.1.2.2 R hp S.gain rfl Z.scheduled Z.start Z.rotation
    hT whiteBasis hm (O := Q.map) rfl he₀ (fun Y hY v hv _ => hfix Y hY v hv)
  exact ⟨reg,hcal,hw,hpole,hpair,R,hmesh,hlow,hmap,hgraph,hp,z,M,T',hD,hvac,hT,hm,
    hfield,hwaves,marks,five,both,hd,hs,fun h => huse h hs⟩

end QG.Scalar.Scattering.RadialRegistration.Selection
