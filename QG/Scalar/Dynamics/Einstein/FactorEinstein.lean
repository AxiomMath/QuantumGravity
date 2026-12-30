import QG.Scalar.Dynamics.Einstein.Opening.OpeningSelected
import QG.Scalar.Dynamics.Einstein.MarkedWords.PhysicalPrice
import QG.Scalar.Dynamics.Einstein.LettersEinstein
import QG.Scalar.Dynamics.Einstein.Response.ResponseColourShort
import QG.Scalar.Dynamics.Einstein.Response.ResponseColourPhysical
import QG.Scalar.Dynamics.Einstein.Response.ResponseBroadClock
import QG.Scalar.Dynamics.Einstein.Response.ResponseActive
import QG.Scalar.Dynamics.Einstein.Transport.OrbitActive
import QG.Scalar.Dynamics.Einstein.Transport.OrbitRadialInstalled
import QG.Scalar.Dynamics.Radiation.Counting.SharpMarkedPrefix

/-! Volume II · Motion, relative strength and response on the common chart. The physical
colours and the radial fit precede the choice of the four late factors. Both signed uses of
each change have the same multiplier windows. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Fields
open QG.Scalar.Integration QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredContinuation
open Scattering Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Geometry (CalibrationFit)
open private radialDyad_tendsto from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

/-- Only one entry of the ordinary impulse estimate is needed for
the Einstein statement. On the unplaced cut it follows directly
from the uniform graph bound for the bare Schwartz label. -/
def ProbeOrders (c : Constants) (V : Unitary completedHilbert completedHilbert) : Prop :=
  ∀ (z : Label) (q : ℝ), 0 < q → Radiation.UniformOrder (base c).F.energy (fun L =>
    (V.symm.trans ((lateShear c).W completedSectors whiteBasis
      (responseProbe L (amplitude c.hbar z)))).trans V) q

theorem probeOrders_identity (c : Constants) :
    ProbeOrders c (LinearIsometryEquiv.refl ℂ completedHilbert.E) := by
  intro z q hq
  exact Radiation.uniform_order_probe (lateShear c) whiteBasis z hq

set_option backward.isDefEq.respectTransparency false in
/-- The same distances serve all late factors, provided the prefix
fixes the square and satisfies the cut orders. The response only
uses the two signs of each confined change at that placement. -/
theorem eventually_einstein_factors {n : ℕ} (c : Constants) (cube : WickVertexCubeFamily n)
    (extract : Bool := false) (active : Bool := false) :
    ∀ᶠ visible : ℕ in atTop, ∀ᶠ j₀ : ℕ in atTop,
    ∀ {r₀ cap horizon : ℝ} (D₀ : RegisteredSlab c r₀ cap horizon)
      {A : CollisionData} (S : RadialRegistration.Selection c A)
      {b : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ}
      (_trial : ChosenTrial S.fit completedSectors b widths C)
      {η δ : ℝ} {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
      (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a), 0 < δ →
      S.blocks.a ≤ openingScaleCap c →
      ∀ {E : ScheduleInputs} {cost rate : ℕ → ℝ},
      WindowTests E (newtonWindowCost cost rate) S.design.windows S.blocks.trialPower →
      TrialOnsets S.design.windows →
      (∀ᶠ t : ℝ in atTop, Radiation.rareReturn_scheduledClosing_stageThreshold
        (S.design.windows.stage t) ≤ t) →
      ∀ {motion : Bool → NewtonLocalGroup c}, NewtonLocalRotation Z motion →
    let D := newtonKickSlab D₀ S.fit.region.a_pos
    let j := Barriers.threshold c (D.e.bound * D.e.small)
    ∀ s : Schedule,
      (∀ k ≥ s.floor, s.χ k = fun t => normalizedScheduleGate (t / r k)) →
    ∀ᶠ first : ℕ in atTop, ∀ original originalSpecies : ℕ → ℝ,
      ∃ floor species : ℕ → ℝ, original ≤ floor ∧ originalSpecies ≤ species ∧
      ∀ {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
        (word : PhysicalWord S Y motion s first d d' shell), floor ≤ d → species ≤ d' →
      let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
      ∀ {U : Canonical.UpperClock.Data S.design
        (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
        (rad : PhysicalRadialBounds S.low U), U.fit = S.fit →
      ∀ {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
        (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower
          (einsteinTable c ℓ hℓ))
        (V binding clock occupied emission : FactorMap (elementaryBoundary c))
        (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants),
      let P := calibratedPrincipal S cal rad (Z.regular Q) V
      let F := P.extend binding clock occupied emission
      let p := (registeredPlans F m k).1
      let o := operating S F ps G .final
      let w := D.field F p o
      let e := D.background F p o
      RegisteredCutOrders (D.final F p o) →
      Radiation.RareReturnPrefixSquareFixation F (Real.sqrt (j/2)) →
      (∀ q : ℝ, 0 ≤ q → PowerOrderOn (base c).F.energy cal.particle.map univ q q ∧
        PowerOrderOn (base c).F.energy cal.particle.map.symm univ q q) →
      RelativeEnergy w ∧
      Radiation.PowerPlacementFix (base c) S.design.windows Q.map ∧
      (∀ {t : ℝ}, 1 ≤ t → ∀ v, OccupiedSoftColumn (x := base c) c completedSectors t v →
        Q.map v = v) ∧
      (∀ sign : Bool, Radiation.ShiftShellMotion c (fun _ _ =>
        if sign then (Z.regular Q).map else (Z.regular Q).map.symm)) ∧
      ((∀ U, Canonical.GoodFamily e U →
        if active then OrbitTransport e D.S ∧
          OrbitActiveSteps word e (D.factors F p o) completedSectors U
        else if extract then OrbitDirections e D.S ∧
          OrbitUpperSteps e D.S (D.factors F p o) (lateShear c) completedSectors S.design.windows U
        else RegularOrbits e D.S (D.factors F p o) (lateShear c) completedSectors U) →
      Canonical.Trajectories w e D.S ∧
      ((∀ {L b}, SmallSignal L b → subpower atTop L (fun n => (b n)⁻¹) 0 →
        (∃ ε > (0:ℝ), ∀ᶠ n in atTop, ε ≤ (b n)^2*(1+(S.design.windows.stage ((L n)^5):ℝ))) →
        if extract then ResponseActiveSteps S Z word D.e (D.factors F p o) completedSectors L b
        else ResponseUpperSteps S Z word (D.factors F p o) completedSectors L b) →
      ProbeOrders c V.map →
      ∀ R : Radiation.ShiftRows c, R.Enclosed → R.KickPlacement F →
      (∀ X ∈ [F.emission.map, F.occupied.map, F.clockRotation.map, F.binding.map],
        let Y : Unitary completedHilbert completedHilbert :=
          (V.map.symm.trans X).trans V.map
        R.Confined (unitaryOp Y - 1) ∧ R.Confined (unitaryOp Y.symm - 1)) →
      Canonical.EinsteinLimit w e D.S)) := by
  filter_upwards [eventually_relative_factors c cube,eventually_priced_physical c]
    with visible stages prices
  filter_upwards [stages] with j₀ relative
  intro r₀ cap horizon D₀ A S b widths C trial η δ Z Y hδ ha E cost rate windows
    onsets pay motion rotation D j s schedule
  obtain ⟨space₀,atWord⟩ := relative D₀ S trial Y hδ ha windows onsets pay rotation s schedule
  filter_upwards [atWord,prices S Y onsets,
    (S.design.windows.unbounded.comp radialDyad_tendsto).eventually_ge_atTop 1]
    with first energy prices hFirst
  intro original originalSpecies
  let guard := (opening_square_space Y onsets S.design.g).choose
  obtain ⟨floor,species,hf,hf',tests⟩ := prices (original ⊔ (space₀ ⊔ guard)) originalSpecies
  refine ⟨floor,species,le_sup_left.trans hf,hf',?_⟩
  intro d d' shell word hd hd' Q U rad hU σ ℓ hℓ cal V binding clock occupied emission
    m k ps G P F p o w e orders hPrefix particle
  obtain ⟨fix,outer,shift,priced⟩ := tests word hd hd'
  have hA := le_max_left (1:ℝ) (9 * 9 * (125 * 3) * 3)
  have hj : 0 < j := Barriers.threshold_pos c _
  have low : NewtonLowSquare (D.factors F p o) completedSectors j := by
    intro v
    exact hPrefix _ (QG.Scalar.Integration.SquareCap.spectral (x := (elementaryInputs c).witness)
      completedSectors rfl hj.le v)
  have hSpace : space₀ ⊔ guard ≤ d := le_sup_right.trans (hf.trans hd)
  have relative := energy word (le_sup_left.trans hSpace) rad hU cal
    binding clock occupied emission V m k ps G low orders
  refine ⟨relative,fix,outer,shift,?_⟩
  intro orbits
  have assigned : Assigned (D.final F p o) (D.factors F p o) :=
    (F.finalLaws.registeredAssignment p o (registeredFactors F p o) rfl rfl).1.2.2
  have bounds : Canonical.FactorBounds (D.factors F p o) :=
    F.controlsAt (cutPowerCore c) o p.registeredApproximation
  have hReg : JointOrders (completedSectors.fock c.hbar) (D.factors F p o).regular :=
    Z.numberGraphs Q word.joint
  have calibration :=
    RegisteredOpeningColumns.calibratedAt S cal rad F p (registeredPlans F m k).2 ps G rfl rfl
  have orbitFlight : SoftOrbitFlight (D.factors F p o) completedSectors S.design.windows.stage :=
    (soft_orbit_factors D S cal rad Z binding clock occupied emission Q V m k ps G).2
  have tracks (U : Set History) (good : Canonical.GoodFamily e U) :
      ExtractedOrbits e D.S (D.factors F p o) (lateShear c) completedSectors U := by
    have h := orbits U good
    split at h
    · exact registered_orbit_active word D F p o rfl rotation pay
        hδ onsets (le_sup_right.trans hSpace) hFirst orbitFlight
        (orbit_radial_factors D S cal rad Z trial hU binding clock occupied emission Q V m k ps G) h.1 good h.2
    split at h
    · exact registered_orbit_extract D F p o word rfl rotation pay
        hδ onsets (le_sup_right.trans hSpace) hFirst orbitFlight h.1 good h.2
    · exact h.extract
  have sharp := Radiation.sharpTrueEnergy_registered F p o calibration zero_le_one
    (particle 1 zero_le_one)
  have traj := trajectories_of_extracted_marks D F p o orders low
    (fun U hU => (tracks U hU).marks (B := whiteBasis) rfl rfl assigned hReg calibration.particle
      (particle 1 zero_le_one).1 sharp.1 hU)
  refine ⟨traj,?_⟩
  intro upper probes R hr vk confined
  obtain ⟨forward,backward,waits⟩ :=
    comoving_factors_both D S cal rad Z binding clock occupied emission Q V m k ps G low outer
  obtain ⟨hClock,_,ends⟩ :=
    soft_prices_factors D S cal rad Z binding clock occupied emission Q V m k ps G
  apply D.dynamics F p o traj relative
  apply response_of_core_pairs w e (lateShear c) completedSectors whiteBasis rfl rfl assigned bounds
  · let product := rareReturnRegisteredRadial S rad F rfl p o
    have regular := Z.regularPowers Q hA hA word.bands.affine word.bands.inverse.affine
    have pairs := Radiation.ShiftRows.registered_core_pairs_of_orders
      (Fields.field F.finalLaws p o) hr vk confined ⟨priced R hr true,priced R hr false⟩
      (fun t ht => regular t ht.le) (fun t ht => particle t ht.le) product
      (fun t ht => QG.Scalar.Integration.registeredRadialProduct_power F p (RadialRegistration.operating S.core o)
        product ends ht.le) probes
    exact fun a ha => (pairs a ha).restrict D.positive D.chart (Fields.field F.finalLaws p o)
  · intro a ha
    have regular : (D.factors F p o).regular = Z.inner.map.trans Q.map := rfl
    have short : ResponseShort (D.final F p o) (lateShear c) completedSectors Z.inner.map a :=
      (response_colour Y rotation hδ S.fit.region.a_pos).short rotation (lateShear c) a
    refine short.low (B := whiteBasis) rfl rfl assigned bounds hj low regular
      Q.forward Q.backward (win := S.design.windows) fix hClock forward backward waits ha ?_
    intro L _
    refine response_broad_phase_of_extracted_tracks (A := lateShear c) (B := whiteBasis)
      (S := completedSectors) rfl rfl backward S.design.windows ?_ a L
    intro l b hs slow test
    have hStage := test.imp_right (upper hs slow)
    have hR := Real.sqrt_pos.mpr (half_pos hj)
    cases extract with
    | true =>
      exact response_tracks_active_factors S cal rad Z V binding clock occupied emission
        m k ps G D word trial hU rotation
        pay onsets hδ (le_sup_right.trans hSpace) hFirst fix hR hs
        hPrefix hStage
    | false =>
      exact fun d => ⟨id,strictMono_id,response_tracks_factors S cal rad Z V
        binding clock occupied emission m k ps G D word
        rotation pay onsets hδ fix hR hs hPrefix hStage d⟩

end QG.Scalar.Dynamics.Einstein
