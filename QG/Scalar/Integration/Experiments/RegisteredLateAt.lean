import QG.Scalar.Integration.Experiments.RegisteredLatePairings
import QG.Scalar.Integration.Experiments.RegisteredSoftReadings
import QG.Scalar.Scattering.RegisteredLate

/-! Late scattering on the marked family and its registered physical
ends. The same adjusted radii pay for the ordinary summands of every
degree on both cuts. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Integration.Marked

open ScalarModel Witness Boson Canonical QG.Approximation Fields
open Scattering Scattering.ParticleCalibration Scattering.RadialRegistration
open QG.Scalar.Geometry (CalibrationFit)
open RegisteredEnergyOrigin (Probe Grants)

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {c : Constants} {A : CollisionData} {ρ : ℝ}
    (D : SmoothMixedCollision c A ρ) (S : Selection c (adjusted A D.adjustment))

/-- The product, probability and soft readings and the four
dated pairings all refer to the same two ordered field columns. -/
def LateAt (F : FactorFamily (elementaryBoundary c)) {axes : WeightedAxes} {m : ℕ → ℕ}
    (p : CutPlan F.finalLaws axes m) (ps : CalibrationFit → List Probe) (G : Grants) : Prop :=
  let o := RegisteredEnergyOrigin.operating S F ps G .final
  let X := finalCut F p o
  let f := registeredFactors F p o
  let packets := atCut F p o S.core.fullSignedPackets
  let w := Fields.field F.finalLaws p o
  let K := adjusted A D.adjustment
  Calibrated packets K f S.design.windows S.fit.region.carrierStart ∧
    Cluster X ∧ PoleCorrelation w ∧ BookPair c K ∧
  ∃ (R : RadialProduct.Data packets K f) (z : Residues packets f w) (M : Ends z) (T : Op X.H),
    R.M = S.mesh ∧ R.low.apply = S.low.apply ∧ R.upper.fit.map = S.fit.map ∧
    R.ϑ = trialPhysicalLogCutoff c ∧ R.bands = canonicalActiveBands ∧
    (∀ out, R.EndGraphBounds out) ∧ LowerClockPrescription R.low ∧
    LowerGainOrdinaryRows packets K ∧ LateOrdinaryRows packets K ∧
    z.D = markOperator w ∧
    z.vacuum = (fun j g => X.J (cutMark (lateShear c) completedSectors whiteBasis j g)) ∧
    OrderedVertex completedSectors (lateShear c) T ∧ OrderedColumns completedSectors T M ∧
    AnnularFieldLimits M ∧ FieldWaves M ∧ MarkedDatedFive M ∧
    Canonical.FiveLegs M ∧ BothProbabilities M ∧ SoftDatedColumns M ∧ SoftColumns M ∧
    (∀ d ≥ 4, ∃ b : ℝ, ∀ r s, 2 ≤ r → 2 ≤ s → r + s = d →
      ∀ U : Set (Shell r), ∀ V : Set (Shell s), Hard U V →
        ∃ B : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u v, supported U u → supported V v →
          Integrable (contraction (treeEntry c) (symmetrize u) (symmetrize v)) (packets.measure r s) ∧
          hardError M none none u v a none ≤ B * a^d * (1 + |Real.log a|)^b *
            normSector (cartesian c u) * normSector (cartesian c v)) ∧
    (∀ d, ∃ b : ℕ, ∃ H > (0 : ℝ), ∀ r s, 2 ≤ r → 2 ≤ s → r + s = d →
      LateIdentity M r s b H) ∧
    ((∀ r s, 2 ≤ r → 2 ≤ s → ∃ b H, LateMarkedChange M r s b H) →
      HardEstimates M ∧ (∀ d ≥ 4, ∃ b P : ℝ, 0 < P ∧ UniformDatedEnergyPairings M d b P) ∧
      RadialAssignment.Selected w f ∧ Canonical.Scattering w f ∧ ScatteringWith true w f ∧
      ∀ {r₀ cap horizon : ℝ} (chart : RegisteredSlab c r₀ cap horizon),
        let w' := chart.field F p o
        let f' := chart.factors F p o
        RadialAssignment.Selected w' f' ∧ Canonical.Scattering w' f' ∧
          RadialGroup.RadialEnds f' ∧ ExtraRotation.Principal f')

/-- Apply the late comparison to all eight maps of the paid opening, retaining the actual
registered radial product for the Theorem 5 witness. -/
theorem late_of_tail (h₀ : A.adjust = 0)
    (hprice : ∀ {x : Realized c} (p : Packets x), LateOrdinaryRows p (adjusted A D.adjustment))
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
      S.blocks.trialPower (einsteinTable c ℓ hℓ))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (he : U.fit = S.fit) (hfit : FittedFieldAction S.fit)
    {a j₀ : ℕ} {ε : ℝ} {cube : WickVertexCubeFamily a}
    (Z : RegisteredSplitting.Choice c cube 25 ε j₀ S.design.windows)
    (Q V : FactorMap (elementaryBoundary c))
    {N : ℕ} {τ : ℝ}
    {W : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table W N} {O : RegisteredReserveInputs (.marked T)}
    (L : Marked.Opening O) (H : L.Bounds) (m k : ℕ → ℕ)
    (ps : CalibrationFit → List Probe) (G : Grants) :
    let P := calibratedPrincipal S cal (S.bounds U he) (Z.regular Q) V
    let F := L.family H P
    let p := (registeredPlans F m k).1
    let o := RegisteredEnergyOrigin.operating S F ps G
    let X := finalCut F p (o .final)
    let f := registeredFactors F p (o .final)
    ∀ (_tail : FieldTail Q V (QG.Scalar.Binding.PrivateBinding.bind T) (L.rotation H P) O.occupied (L.emission H))
      (e : ℝ), 0 < e →
      (∀ Y ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, Q.map],
        ∀ v, boundedEnergy X e v → Y v = v) →
      LateAt D S F p ps G := by
  intro P F p o X f tail e he₀ fixes
  unfold LateAt
  intro _ _ _ packets w K
  obtain ⟨reg, cal₀, waves, pole, book, R, mesh, low, upper, cutoff, bands, graphs, hp,
      z, M, T', hD, vac, order, columns, field, hw, marks, five, both, fast, soft, _, _⟩ :=
    S.registeredLate D h₀ cal he hfit Z tail hprice m k (o .final) (o .stopped) e he₀ fixes
  have cl := cluster_collision completedSectors rfl cal₀.core cal₀.generator hp.ordinary hp.rows
  have price := hprice packets
  obtain ⟨stationary, identity⟩ :=
    late_stationary_and_identity D M cal₀ R hp reg.1.2.2.1 S.gain price bands
  rw [he] at upper
  refine ⟨cal₀, cl, pole, book, R, z, M, T', mesh, low, upper, cutoff, bands, graphs,
    hp, S.gain, price, hD, vac, order, columns, field, hw, marks, five, both, fast,
    soft, stationary, identity, ?_⟩
  intro changeMarks
  obtain ⟨hard, dated⟩ := late_hard_and_pairings D M cal₀ R hp reg.1.2.2.1 S.gain price
    bands changeMarks
  have recoil := recoil_canonical_polynomial c
  have escape := D.mixedEscape cal₀.generator
  have sub := D.subleading cal₀.core cal₀.generator
  have selected : RadialAssignment.Selected w f :=
    ⟨recoil, pole, cl, K, packets, z, M, cal₀.generator, cal₀.ceilings, cal₀.separation,
      cal₀.deflection, escape, sub, waves, hw, hard, five, forwardProbability both, soft, book, ⟨R⟩⟩
  refine ⟨hard, dated, selected, selected.original, ⟨recoil, pole, cl, K, packets, z, M,
    cal₀.generator, cal₀.ceilings, cal₀.separation, cal₀.deflection, escape, sub,
    waves, hw, hard, five, both, soft, book⟩, ?_⟩
  intro r₀ cap horizon chart
  apply chart.selectedScattering F p (o .final) selected cal₀.ends
  apply principalOfPlacement X f reg.1.2.2
  intro v
  apply tail.place
  unfold finiteCount
  norm_num only [Nat.cast_ofNat]
  let P₂ := X.F.number.P (Iic 2)
  change (P₂ * P₂) v = P₂ v
  unfold P₂
  rw [← X.F.number.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]

end QG.Scalar.Integration.Marked
