import QG.Scalar.Scattering.Collision.Occupation.MarkedOpeningFive
import QG.Scalar.Scattering.SoftLimits.Packets.SoftStationary

/-! Dated scattering on the marked installation, with placement after the floor. -/

noncomputable section
open Filter

namespace QG.Scalar.Integration.Marked
open ScalarModel ScalarModel.BH Witness Boson Canonical QG.Approximation Fields
open Scattering Scattering.ParticleCalibration Scattering.RadialRegistration
open QG.Scalar.Geometry (CalibrationFit)
open RegisteredEnergyOrigin (Probe Grants)
open RegisteredClockBlocks (ofClock)
open RegisteredEmission (PolygonCopies)
open RegisteredSplitting (FieldPair OuterBands)

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {A : CollisionData} {ρ : ℝ}
    (D : SmoothMixedCollision c A ρ)
    (S : Selection c (adjusted A D.adjustment))

/-- The same ordered ends witness both probabilities. The remaining
energy and soft estimates on those ends give the two scattering
statements, including the one on each smaller chart. -/
def DatedAt (F : FactorFamily (elementaryBoundary c))
    {axes : WeightedAxes} {m k : ℕ → ℕ} (p : CutPlan F.finalLaws axes m)
    (q : CutPlan F.stopLaws axes k) (ps : CalibrationFit → List Probe) (G : Grants) : Prop :=
  let ops := RegisteredEnergyOrigin.operating S F ps G
  let o := ops .final
  let X := finalCut F p o
  let f := registeredFactors F p o
  let packets := atCut F p o S.core.fullSignedPackets
  let w := Fields.field F.finalLaws p o
  RegisteredPair F p q o (ops .stopped) ∧
  Calibrated packets (adjusted A D.adjustment) f S.design.windows S.fit.region.carrierStart ∧
  CompleteWaves packets f ∧ PoleCorrelation w ∧ BookPair c (adjusted A D.adjustment) ∧
  ∃ (z : Residues packets f w) (M : Ends z) (T : Op X.H),
    z.D = markOperator w ∧
    z.vacuum = (fun j g => X.J (cutMark (lateShear c) completedSectors whiteBasis j g)) ∧
    OrderedVertex completedSectors (lateShear c) T ∧ OrderedColumns completedSectors T M ∧
    AnnularFieldLimits M ∧ FieldWaves M ∧ MarkedDatedFive M ∧
    Canonical.FiveLegs M ∧ BothProbabilities M ∧
    ((∀ d ≥ 4, ∃ b bound : ℝ, 0 < bound ∧ UniformDatedEnergyPairings M d b bound) →
      SoftDatedColumns M → Canonical.Scattering w f ∧ RadialAssignment.Selected w f ∧
        ScatteringWith true w f ∧
        ∀ {r₀ cap horizon : ℝ} (R : RegisteredSlab c r₀ cap horizon),
          let w' := R.field F p o
          let f' := R.factors F p o
          RadialAssignment.Selected w' f' ∧ Canonical.Scattering w' f' ∧
          RadialGroup.RadialEnds f' ∧ ExtraRotation.Principal f')

/-- The marked five-leg readings hold past a common floor chosen before placement
and the binding table. The same ends give the original and restricted scattering
statements from the dated pairings and soft columns. -/
theorem eventually_dated_on_marked (h₀ : A.adjust = 0)
    {band : ℝ} (hB : 0 < band) {J : ℝ} (hJ : 0 < J) :
    ∀ᶠ N : ℕ in atTop, ∀ {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
      (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
        S.blocks.trialPower (einsteinTable c ℓ hℓ))
      {U : Canonical.UpperClock.Data S.design
        (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
      (he : U.fit = S.fit) (_hfit : FittedFieldAction S.fit)
      {a j₀ : ℕ} {ε : ℝ} {cube : WickVertexCubeFamily a}
      (Z : RegisteredSplitting.Choice c cube 25 ε j₀ S.design.windows)
      (Q V : FactorMap (elementaryBoundary c))
      {price : ℝ} (_hBand : OuterBands c band price Q.map)
      (_free : Canonical.CellFrame.decaysOnFree (base c)
        (unitaryOp (H := (base c).H) Q.map - 1))
      (_split : ∀ out, FieldPair (base c) out Q.map)
      {τ C₀ : ℝ}
      {W : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
      {T : QG.Scalar.Binding.PrivateBinding.Table W N} {O : RegisteredReserveInputs (.marked T)}
      (L : Marked.Opening O) (H : L.Bounds) (m k : ℕ → ℕ)
      (ps : CalibrationFit → List Probe) (G : Grants),
    let P := calibratedPrincipal S cal (S.bounds U he) (Z.regular Q) V
    let F := L.family H P
    let p := (registeredPlans F m k).1
    let q := (registeredPlans F m k).2
    let o := RegisteredEnergyOrigin.operating S F ps G
    let X := finalCut F p (o .final)
    let f := registeredFactors F p (o .final)
    ∀ (d : Canonical.BH.HighClock X f J) (E : FieldPrincipalEnclosure d),
      N ≤ d.s.floor → (ofClock F p (o .final) d).OnCarrier V →
      O.Q = (ofClock F p (o .final) d).Q V.map →
      (∀ u ∈ E.generators, Canonical.BodyPlacement.Supported (base c) u
        (fun _ k _ => J/2 ≤ ∑ i, frequency c (k i) ^ 2)) →
      ∀ copies : PolygonCopies L.generators C₀ N, Function.Injective copies.s →
      (∀ key, let u := copies.s key
        u.2.2 ≤ 1/16 ∧ (∃ n : ℤ, u.2.1 = n * weight d.s u.1) ∧ ∃ m : ℕ, u.2.2 = m * d.s.ζ u.1) →
      (∀ key, uniformFrames (copies.μ key)) →
      (∀ key, (copies.chart key).pole = QG.Scalar.Microscopic.PhysicalPolygonPoles.pole) →
    DatedAt D S F p q ps G := by
  obtain ⟨e, he₀, low⟩ := eventually_datedFloor c hJ (half_pos hB)
  refine low.mono ?_
  intro N hN σ ℓ hℓ cal U he hfit a j₀ ε cube Z Q V price hBand free split
    τ C₀ W T O L H m k ps G P F p q o X f d E floor carrier head reserve copies one grid frames poles
  unfold DatedAt
  intro _ _ _ _ packets w
  have fix := hN L H P p (o .final) d E floor carrier head copies reserve Q
    (fun v hv => (hBand.low v hv).1)
  have tail := L.fieldTail H P p (o .final) d E head copies one grid frames poles
    Q hBand.particle free (fun out => (split out).1)
  obtain ⟨reg,hcal,hw,hpole,hpair,z,M,T',hD,hvac,hT,hm,hfield,hwaves,marks,hf,both,huse⟩ :=
    S.registeredFive D h₀ cal he hfit Z tail m k (o .final) (o .stopped) e he₀ fix
  refine ⟨reg,hcal,hw,hpole,hpair,z,M,T',hD,hvac,hT,hm,hfield,hwaves,marks,hf,both,?_⟩
  intro dated soft
  obtain ⟨original,selected,full⟩ := huse dated (hcal.soft_of_dated D soft)
  exact ⟨original,selected,full,fun R => R.selectedScattering F p (o .final) selected
    hcal.ends (principalOfEnclosure reg.1.2.2 E)⟩

end QG.Scalar.Integration.Marked
