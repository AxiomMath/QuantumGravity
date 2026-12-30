import QG.Scalar.Scattering.Collision.Occupation.MarkedDatedFive
import QG.Scalar.Scattering.RegisteredPrescription
import QG.Scalar.Scattering.RegisteredBookPair
import QG.Scalar.Scattering.FieldSelectedWaves

/-! The two experiments of Theorem 5 on the registered maps. Select
ordered columns only once and use the same outer maps for the
auxiliary prescription. The two fast tests precede the general
late-time and one-soft comparisons. -/

noncomputable section
namespace QG.Scalar.Scattering.RadialRegistration.Selection
open ScalarModel Witness Boson Canonical QG.Approximation ParticleCalibration Fields
open QG.Scalar.Integration.RegisteredSplitting (Choice ramp profile_spec profile_edges)

variable {c : Constants} {A : CollisionData} {τ : ℝ}
    (D : SmoothMixedCollision c A τ)
local notation "A₀" => adjusted A D.adjustment

variable (S : Selection c (adjusted A D.adjustment))
local notation "V₀" => physicalReserveData S.core.fullSignedRealization S.blocks
  (trialPhysicalLogCutoff c) S.reserve

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2600000

/-- The measured field limits and the independent pair reading use a
single FieldTail. The remaining three estimates are on these exact
ordered columns. Keep the selected radial witness for the joint cut. -/
theorem registeredMeasurements (h₀ : A.adjust = 0)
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
    QG.Scalar.Integration.RegisteredPair F plans.1 plans.2 ops s ∧
    Calibrated p A₀ f S.design.windows S.fit.region.carrierStart ∧
    CompleteWaves p f ∧ PoleCorrelation w ∧ BookPair c A₀ ∧
    ∃ (z : Residues p f w) (M : Ends z) (T : Op X.H),
      z.D = markOperator w ∧
      z.vacuum = (fun j g => X.J (cutMark (lateShear c) completedSectors whiteBasis j g)) ∧
      OrderedVertex completedSectors (lateShear c) T ∧ OrderedColumns completedSectors T M ∧
      AnnularFieldLimits M ∧ FieldWaves M ∧ FastFiveDirect M ∧
      (MarkedDatedFive M → Canonical.FiveLegs M ∧ BothProbabilities M ∧
        ((∀ d ≥ 4, ∃ b P : ℝ, 0 < P ∧ UniformDatedEnergyPairings M d b P) →
          SoftColumns M → Canonical.Scattering w f ∧ RadialAssignment.Selected w f ∧
            ScatteringWith true w f)) := by
  intro F plans ops X p f w
  obtain ⟨reg,hcal,R,_,_,_,_,hp,_⟩ :=
    S.registeredPrescription C (S.bounds U he) (Z.regular Q) V B K O E m k o s
  have ha : Assigned X f := reg.1.2.2
  have hlow : QG.Scalar.Integration.LowSectorIdentities F := tail.low
  have hV : ∀ v, finiteCount X 2 v → F.placement.map v = v := tail.place
  have hQ : ∀ v, finiteCount X 1 v → Q.map v = v := tail.outer
  obtain ⟨hw,hpole,z,M,T,hD,hvac,hT,hm⟩ :=
    Z.ends Q.map F plans.1 ops hcal hlow hV rfl hQ
  obtain ⟨hfield,hwaves⟩ :=
    S.registeredFieldLimits F plans.1 ops he hfit rfl cube (ramp c) (profile_spec c).1
      (profile_edges c).1 (profile_edges c).2 Z.start Z.rotation hcal hlow hV rfl hQ
      tail.escape tail.free tail.split hvac hT hm
  have hpair := tail.bookPair D h₀ m k o s
  refine ⟨reg,hcal,hw,hpole,hpair,z,M,T,hD,hvac,hT,hm,hfield,hwaves,
    hcal.fastDirect ha.1 R hp S.gain M, ?_⟩
  intro cost
  obtain ⟨hf,hprob⟩ := hcal.markedFive ha R hp S.gain hT rfl hm cost
  refine ⟨hf,hprob,?_⟩
  intro dated soft
  have both := Calibrated.selected D hcal hpole hT rfl hm hfield dated hf soft hpair
  exact ⟨both.1.original,both⟩

end QG.Scalar.Scattering.RadialRegistration.Selection
