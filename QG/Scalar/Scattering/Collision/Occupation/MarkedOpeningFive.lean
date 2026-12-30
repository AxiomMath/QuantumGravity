import QG.Scalar.Scattering.RegisteredFive
import QG.Scalar.Integration.Experiments.RegisteredDatedFloor
import QG.Scalar.Integration.Experiments.RegisteredMarkedMeasurements
import QG.Scalar.Integration.Calibration.RegisteredSelectedChart

/-! The two measured amplitudes and probabilities on the marked
opening. Obtain the common interval before the size of the table.
Use the same physical field to retain the selected witness on each
smaller chart once the late and soft comparisons are supplied. -/

noncomputable section
open Filter

namespace QG.Scalar.Scattering.RadialRegistration.Selection
open ScalarModel ScalarModel.BH Witness Boson Canonical QG.Approximation Fields ParticleCalibration QG.Scalar.Integration
open QG.Scalar.Geometry (CalibrationFit)
open QG.Scalar.Integration.RegisteredEnergyOrigin (Probe Grants)
open QG.Scalar.Integration.RegisteredClockBlocks (ofClock)
open QG.Scalar.Integration.RegisteredEmission (PolygonCopies)
open QG.Scalar.Integration.RegisteredSplitting (FieldPair OuterBands)

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {A : CollisionData} {ρ : ℝ}
    (D : SmoothMixedCollision c A ρ)
    (S : Selection c (adjusted A D.adjustment))

/-- The outer band, placement and polygon tests give both the field
tail and all six low identities. No further decay hypothesis is
needed for the experiment with two scalars and three gravitons. -/
theorem eventually_markedFive (h₀ : A.adjust = 0)
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
      S.blocks.trialPower (einsteinTable c ℓ hℓ))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (he : U.fit = S.fit) (hfit : FittedFieldAction S.fit)
    {a j₀ : ℕ} {ε : ℝ} {cube : WickVertexCubeFamily a}
    (Z : RegisteredSplitting.Choice c cube 25 ε j₀ S.design.windows)
    (Q V : FactorMap (elementaryBoundary c))
    {band price : ℝ} (hB : 0 < band) (hBand : OuterBands c band price Q.map)
    (free : Canonical.CellFrame.decaysOnFree (base c)
      (unitaryOp (H := (base c).H) Q.map - 1))
    (split : ∀ out, FieldPair (base c) out Q.map)
    {J : ℝ} (hJ : 0 < J) :
    ∀ᶠ N : ℕ in atTop, ∀ {τ C₀ : ℝ}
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
    let packets := atCut F p (o .final) S.core.fullSignedPackets
    let w := Fields.field F.finalLaws p (o .final)
    RegisteredPair F p q (o .final) (o .stopped) ∧
    Calibrated packets (adjusted A D.adjustment) f S.design.windows S.fit.region.carrierStart ∧
    CompleteWaves packets f ∧ PoleCorrelation w ∧ BookPair c (adjusted A D.adjustment) ∧
    ∃ (z : Residues packets f w) (M : Ends z) (T : Op X.H),
      z.D = markOperator w ∧
      z.vacuum = (fun j g => X.J (cutMark (lateShear c) completedSectors whiteBasis j g)) ∧
      OrderedVertex completedSectors (lateShear c) T ∧ OrderedColumns completedSectors T M ∧
      AnnularFieldLimits M ∧ FieldWaves M ∧ MarkedDatedFive M ∧
      Canonical.FiveLegs M ∧ BothProbabilities M ∧
      ((∀ d ≥ 4, ∃ b bound : ℝ, 0 < bound ∧ UniformDatedEnergyPairings M d b bound) →
        SoftColumns M → Canonical.Scattering w f ∧ RadialAssignment.Selected w f ∧
          ScatteringWith true w f ∧
          ∀ {r₀ cap horizon : ℝ} (R : RegisteredSlab c r₀ cap horizon),
            let w' := R.field F p (o .final)
            let f' := R.factors F p (o .final)
            RadialAssignment.Selected w' f' ∧ Canonical.Scattering w' f' ∧
            RadialGroup.RadialEnds f' ∧ ExtraRotation.Principal f') := by
  obtain ⟨e, he₀, low⟩ := Marked.eventually_datedFloor c hJ (half_pos hB)
  refine low.mono ?_
  intro N hN τ C₀ W T O L H m k ps G P F p q o X f d E floor carrier head reserve
    copies one grid frames poles packets w
  have fix := hN L H P p (o .final) d E floor carrier head copies reserve Q
    (fun v hv => (hBand.low v hv).1)
  have tail := L.fieldTail H P p (o .final) d E head copies one grid frames poles
    Q hBand.particle free (fun out => (split out).1)
  obtain ⟨reg,hcal,hw,hpole,hpair,z,M,T',hD,hvac,hT,hm,hfield,hwaves,marks,hf,both,huse⟩ :=
    S.registeredFive D h₀ cal he hfit Z tail m k (o .final) (o .stopped) e he₀ fix
  refine ⟨reg,hcal,hw,hpole,hpair,z,M,T',hD,hvac,hT,hm,hfield,hwaves,marks,hf,both,?_⟩
  intro dated soft
  obtain ⟨original,selected,full⟩ := huse dated soft
  exact ⟨original,selected,full,fun R => R.selectedScattering F p (o .final) selected
    hcal.ends (principalOfEnclosure reg.1.2.2 E)⟩

end QG.Scalar.Scattering.RadialRegistration.Selection
