import QG.Scalar.Fields.Newton.Profiles.NewtonBlockInputs
import QG.Scalar.Integration.Propagation.RegisteredSignedFrame
import QG.Scalar.Laboratory.NewtonRegistration

/-! Extend the selected Newton experiment through the marked emission,
occupied and clock blocks, binding and laboratory placement. -/

noncomputable section

open Filter Set
open scoped Topology NNReal

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH ScalarModel.Paths Witness Boson QG.Approximation Fields QG.Scalar.Integration
open Scattering Scattering.ParticleCalibration
open RegisteredSplitting RegisteredSplitting.ColourSeries RegisteredNearby RegisteredContinuation
open Scattering.AnnularFrame
open QG.Scalar.Integration.Marked
open QG.Scalar.Integration.RegisteredEmission (PolygonCopies)
open QG.Scalar.Measurements.Laboratory
open RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Geometry (CalibrationFit)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3800000

-- The cut orders depend only on the continuum, identification and boundary.
private theorem orders_of_common_maps {c : Constants} {C : Continuum c.hbar}
    {a b : Prescription c C.H} {s : Solution C a} {t : Solution C b}
    (maps : a.identify = b.identify) (boundary : a.boundary = b.boundary)
    (h : RegisteredCutOrders ⟨C, a, s⟩) : RegisteredCutOrders ⟨C, b, t⟩ := by
  cases a
  cases b
  cases maps
  cases boundary
  exact ⟨h.forward, h.inverse, h.joint⟩

/-- The floor precedes the word and both masks. The actual marked
table and laboratory supply the support, signed frame and placement
bounds before the two plans or any availability relation. -/
theorem newton_block_registration {c : Constants} {r₀ cap horizon : ℝ}
    (D : RegisteredSlab c r₀ cap horizon) {A : CollisionData}
    (S : RadialRegistration.Selection c A)
    {b : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ}
    (trial : ChosenTrial S.fit completedSectors b widths C)
    {n j₀ visible : ℕ} {η δ : ℝ} {cube : WickVertexCubeFamily n}
    {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
    (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a)
    {massFloor : ℝ} (hm : S.mesh.B < massFloor) (hh : S.mesh.B < S.design.windows.high)
    (layer : ℕ) (hl : 0 < layer) (hStart : (2 : ℝ)^(layer+1) ≤ S.design.windows.high) :
    let J₀ := Barriers.threshold c (D.e.bound * D.e.small)
    ∀ᶠ N : ℕ in atTop, ∀ {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
      (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower
        (einsteinTable c ℓ hℓ))
      {s : Schedule} {motion : Bool → NewtonLocalGroup c} {first : ℕ} {d d' : ℕ → ℝ}
      {shell : ℕ → Op completedHilbert} (W : PhysicalWord S Y motion s first d d' shell),
      NewtonReadingsOnWord D trial W →
    ∀ {τ K Khead : ℝ}
      {sched : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
      {T : QG.Scalar.Binding.PrivateBinding.Table sched N}, 17 ≤ K → TableBounds T K Khead →
    ∀ {O : RegisteredReserveInputs (.marked T)} (M : Opening O) (H : M.Bounds)
      (_copies : PolygonCopies M.generators (max 22 sched.C) N)
      (V₀ : FactorMap (elementaryBoundary c))
      {P₁ P₂ : ℕ → JointPrice} (lab : ElementaryPlan c P₁ P₂)
      (bins : ∀ j, lab.start ≤ j → Bins S.mesh j) (Zb : RegisteredClockBlocks),
      N ≤ Zb.s.floor → Zb.LaboratoryPlacement V₀ lab bins (Real.sqrt (J₀/2)) →
      O.Q = Zb.Q V₀.map →
    ∀ (budget : ℕ → ℝ≥0) (extra : ℕ → Set (Unitary completedHilbert completedHilbert))
      (pieces stockSize length : ℕ → ℕ), (∀ i, PrecompactUnitaryFamily (extra i)) →
    let Q := outerWord W.U₀ W.Ug W.Sa W.Ss W.R
    let V := V₀.trans (lab.factor bins)
    ∃ U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve),
    ∃ hU : U.fit = S.fit,
    let P := calibratedPrincipal S cal (S.bounds U hU) (Z.regular Q) V
    let F := M.family H P
    U.frame.massFloor = massFloor ∧ U.frame.high = S.design.windows.high ∧
    U.frame.injection.profile.firstLayer = layer ∧
    FrameTests S budget (fun i => fieldUnits F ∪ extra i) pieces stockSize length σ
      (einsteinTable c ℓ hℓ) U massFloor ∧ U.fit.flat = trial.trial.joint ∧
    RegisteredProductOrders F ∧
    NewtonPlacementBounds c ((finalLateMap F).trans F.placement.map) J₀ ∧
    ∀ {axes : WeightedAxes} {m k : ℕ → ℕ}
      (p : CutPlan F.finalLaws axes m) (q : CutPlan F.stopLaws axes k)
      (ps : CalibrationFit → List Probe) (G : Grants),
    let o := operating S F ps G
    waveConclusion S F p q ps G ∧
    (D.final F p (o .final)).Q.cutoff.chart = (D.stopped F q (o .stopped)).Q.cutoff.chart ∧
    RegisteredCutOrders (D.stopped F q (o .stopped)) ∧
    NewtonRegistration (D.field F p (o .final)) (D.factors F p (o .final))
      (D.background F p (o .final)) D.S completedSectors := by
  intro J₀
  filter_upwards [newton_block_inputs D S Y] with N inputs
  intro σ ℓ hℓ cal s motion first d d' shell W chosen τ K Khead sched T hK prices
    O M H copies V₀ P₁ P₂ lab bins Zb late place head budget extra pieces stockSize length hExtra Q V
  obtain ⟨U, hU, mass, high, level, _, _, _, frame⟩ :=
    M.signed_frame S cal budget extra pieces stockSize length H (Z.regular Q) V hExtra hm hh
      layer hl hStart
  let P := calibratedPrincipal S cal (S.bounds U hU) (Z.regular Q) V
  let F := M.family H P
  -- One reference cut computes the bounds on the original carrier.
  let p₀ := (registeredPlans F Nat.succ Nat.succ).1
  let q₀ := (registeredPlans F Nat.succ Nat.succ).2
  let o₀ := operating S F (fun _ => []) (fun _ _ _ => False)
  obtain ⟨product, orders, stopped, square⟩ := inputs cal hU W hK prices M H copies V₀ lab bins Zb
    late place head Nat.succ Nat.succ (fun _ => []) (fun _ _ _ => False)
  have placement := newton_placement_bounds_of_orders D S W (S.bounds U hU) F rfl rfl
    p₀ (o₀ .final) orders square
  refine ⟨U, hU, mass, high, level, frame, by rw [hU, trial.resolution], product, placement, ?_⟩
  intro axes m k p q ps G o
  obtain ⟨waves, common, registration⟩ := newton_register_word D trial W chosen cal hU F
    rfl rfl rfl (M.cover H P) placement p q ps G
  let y₀ := D.stopped F q₀ (o₀ .stopped)
  let y := D.stopped F q (o .stopped)
  exact ⟨waves, common, orders_of_common_maps (C := F.stopLaws.continuum (cutPowerCore c))
    (a := y₀.θ) (s := y₀.Q) (b := y.θ) (t := y.Q)
    (Eq.refl F.stopMaps) (Eq.refl (elementaryBoundary c).boundary) stopped, registration⟩

end QG.Scalar.Laboratory
