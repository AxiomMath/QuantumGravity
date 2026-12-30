import QG.Scalar.Integration.Experiments.RegisteredExchangedReadings
import QG.Scalar.Integration.Experiments.RegisteredExchangedRows
import QG.Scalar.Integration.Experiments.RegisteredLaboratoryWord

/-! The laboratory and the marked table on a physical word. The window
tests for radiation and response refer to the same placement, including
the two opposite shifts before the radial comparison. -/

noncomputable section

open Filter Set
open scoped NNReal

namespace QG.Scalar.Integration.Marked

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Fields QG.Scalar.Laboratory Scattering
open Scattering.AnnularFrame Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open QG.Scalar.Dynamics.Radiation QG.Scalar.Measurements.Laboratory
open RegisteredSplitting RegisteredNearby RegisteredContinuation
open RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Geometry (CalibrationFit)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3600000

/-- Keep the actual placed differences for the response theorem and
the shifted bound for all the closing lists on this registration. -/
structure ExchangedCut {c : Constants} (r : Registration c) (R : ShiftRows c)
    {P₁ P₂ : ℕ → JointPrice} (lab : ElementaryPlan c P₁ P₂) : Prop where
  installed : lab.Installed r
  orders : RegisteredCutOrders r.x
  selected : Canonical.RadialAssignment.Selected r.field r.factors
  scattering : Canonical.Scattering r.field r.factors
  book : Canonical.ScatteringWith true r.field r.factors
  ends : Canonical.RadialGroup.RadialEnds r.factors
  principal : Canonical.ExtraRotation.Principal r.factors
  laboratory : Canonical.Laboratory r.field
  low : NewtonLowSquare r.factors completedSectors (Barriers.threshold c (r.D.e.bound * r.D.e.small))
  square : RareReturnPrefixSquareFixation r.F
    (Real.sqrt (Barriers.threshold c (r.D.e.bound * r.D.e.small)/2))
  sharp : Canonical.SharpReturns r.field (r.D.background r.F r.p r.o)
  shift : PhysicalShift r.field
  pairs : ∀ s, FixedList s → ResponseCorePairs r.field s
  kick : R.KickPlacement r.F
  confined : ∀ X ∈ [r.F.emission.map, r.F.occupied.map, r.F.clockRotation.map, r.F.binding.map],
    let V := r.F.placement.map
    let Y : Unitary completedHilbert completedHilbert := (V.symm.trans X).trans V
    R.Confined (unitaryOp Y - 1) ∧ R.Confined (unitaryOp Y.symm - 1)
  probe : ∀ (z : Label) (q : ℝ), 0 < q →
    let V := r.F.placement.map
    UniformOrder (base c).F.energy (fun L =>
      (V.symm.trans ((lateShear c).W completedSectors whiteBasis
        (responseProbe L (amplitude c.hbar z)))).trans V) q
  measured : NewtonKicks r.field (r.D.background r.F r.p r.o) →
    NewtonPathReadings r.field (r.D.background r.F r.p r.o) completedSectors →
    MeasuredLaboratory r lab

set_option backward.isDefEq.respectTransparency false in
/-- Choose the common floor before the clock and the two distance
profiles. All later operating plans use the same laboratory and upper
frame. The signed particle and regular estimates are on the actual
maps of that frame. -/
theorem eventually_priced_exchange {c : Constants} {r₀ cap horizon : ℝ}
    (D : RegisteredSlab c r₀ cap horizon) {A : CollisionData} {ρ : ℝ}
    (collision : SmoothMixedCollision c A ρ)
    (S : RadialRegistration.Selection c (adjusted A collision.adjustment))
    (h₀ : A.adjust = 0)
    (prices : ∀ {x : Realized c} (p : Packets x), LateOrdinaryRows p (adjusted A collision.adjustment))
    (hm : S.mesh.B < 1) (hh : S.mesh.B < S.design.windows.high)
    (hStart : (2:ℝ)^(1+1 : ℕ) ≤ S.design.windows.high)
    (frozen : UpperFrozenReserve (packets (base c)) (adjusted A collision.adjustment))
    (action : FittedFieldAction S.fit)
    {n j₀ visible : ℕ} {η δ : ℝ} {cube : WickVertexCubeFamily n}
    {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
    (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a)
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
      S.blocks.trialPower (einsteinTable c ℓ hℓ))
    (particle : ∀ p ≥ (0:ℝ), PowerOrderOn (base c).F.energy cal.particle.map univ p p ∧
      PowerOrderOn (base c).F.energy cal.particle.map.symm univ p p) :
    ∃ R : ShiftRows c, R.Enclosed ∧ ∀ᶠ N : ℕ in atTop,
    ∀ {τ : ℝ} {sched : QG.Scalar.Binding.PrivateSchedule.Schedule (base c) QG.Scalar.Binding.radiusCalibration τ}
      {K Khead : ℝ} {T : QG.Scalar.Binding.PrivateBinding.Table sched N}, 1 ≤ Khead → TableBounds T K Khead →
    ∀ {motion : Bool → NewtonLocalGroup c} {s : Schedule} {first : ℕ} {d d' : ℕ → ℝ}
      {shell : ℕ → Op completedHilbert} (word : PhysicalWord S Y motion s first d d' shell),
    let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
    let ZQ := (Z.regular Q).map
    (∀ t : Bool, ShiftShellMotion c (fun _ _ => if t then ZQ else ZQ.symm)) →
    (∀ t : Bool, R.PricedBlock (fun _ => if t then ZQ else ZQ.symm)) →
    ∃ (P₁ P₂ : ℕ → JointPrice) (lab : ElementaryPlan c P₁ P₂)
      (bins : ∀ j, lab.start ≤ j → Bins S.mesh j) (I : FactorMap (elementaryBoundary c)),
      I.map = LinearIsometryEquiv.refl ℂ completedHilbert.E ∧
    let V := I.trans (lab.factor bins)
    let bind := QG.Scalar.Binding.PrivateBinding.bind T
    RadialRegistration.FieldTail Q V bind I I I ∧
    ∀ (budget : ℕ → ℝ≥0) (extra : ℕ → Set (Unitary completedHilbert completedHilbert))
      (pieces stockSize length : ℕ → ℕ), (∀ i, PrecompactUnitaryFamily (extra i)) →
    ∃ U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve),
    ∃ hU : U.fit = S.fit,
    let F := (calibratedPrincipal S cal (S.bounds U hU) (Z.regular Q) V).extend bind I I I
    FrameTests S budget (fun i => fieldUnits F ∪ extra i) pieces stockSize length σ
      (einsteinTable c ℓ hℓ) U 1 ∧ RegisteredProductOrders F ∧
    ∀ (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants),
      let p := (registeredPlans F m k).1
      let q := (registeredPlans F m k).2
      let o := operating S F ps G
      let r := QG.Scalar.Measurements.Laboratory.registered D F p (o .final)
      let y := D.stopped F q (o .stopped)
      waveConclusion S F p q ps G ∧ r.x.Q.cutoff.chart = y.Q.cutoff.chart ∧ RegisteredCutOrders y ∧
      LaboratoryBinding T Khead r ∧ ExchangedCut r R lab := by
  obtain ⟨e, he, exchange⟩ :=
    eventually_exchanged_laboratory D collision S hm hh Nat.one_pos hStart frozen Y
  obtain ⟨R, hR, rows⟩ := RegisteredShift.eventually_laboratory_confined c
  refine ⟨R, hR, ?_⟩
  filter_upwards [exchange, rows, Z.outer_strips] with N build changes regular
  intro τ sched K Khead T hKhead bounds motion s first d d' shell word Q ZQ shift priced
  obtain ⟨P₁, P₂, lab, bins, I, hI, placed, tail, fixes, placement, frame⟩ :=
    build hKhead bounds word
  obtain ⟨off, both, confined⟩ := changes T lab bins
  refine ⟨P₁, P₂, lab, bins, I, hI, ?_⟩
  intro V bind
  refine ⟨tail, ?_⟩
  intro budget extra pieces stockSize length compact
  obtain ⟨U, hU, tests, product, every⟩ := frame cal budget extra pieces stockSize length compact
  refine ⟨U, hU, ?_⟩
  intro F
  refine ⟨tests, product, ?_⟩
  intro m k ps G p q o r y
  obtain ⟨binding, installed⟩ := every m k ps G
  obtain ⟨waves, chart, stopped, orders, low, square, selected, scattering, book, ends, principal,
      laboratory, measure⟩ :=
    exchanged_readings D collision S h₀ prices cal hU action word T V I hI m k ps G lab
      tail he fixes placement installed
  obtain ⟨exit, pairs, kick, banks, probe⟩ :=
    exchanged_rows S cal (S.bounds U hU) Z Q V I T m k ps G D hI word.bands particle
      shift R hR priced lab bins placed off both confined
  have sharp := sharp_returns_laboratory S cal (S.bounds U hU) Z Q V I T m k ps G D hI word.bands
    (regular Q word.bands) lab bins placed
  exact ⟨waves, chart, stopped, binding, installed, orders, selected, scattering, book, ends, principal,
    laboratory, low, square, sharp, exit, pairs, kick, banks, probe, measure⟩

end QG.Scalar.Integration.Marked
