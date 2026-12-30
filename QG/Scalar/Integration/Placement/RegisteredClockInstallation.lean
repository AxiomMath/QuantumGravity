import QG.Scalar.Integration.Propagation.RegisteredFieldSites
import QG.Scalar.Integration.Experiments.RegisteredMarkedSelection
import QG.Scalar.Integration.Experiments.RegisteredPaidClock
import QG.Scalar.Integration.Propagation.RegisteredSignedFrame

/-! Two calibration records on the same marked opening and the same
fitted comparison. All witnesses precede the two availability tests. -/

noncomputable section

open Filter Set
open scoped NNReal

namespace QG.Scalar.Integration.Marked

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Fields Scattering
open Scattering.AnnularFrame Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Geometry (CalibrationFit)
open RegisteredSplitting RegisteredNearby RegisteredContinuation
open RegisteredEmission (PolygonCopies)
open Canonical.EmissionCovariance (Data)
open RegisteredPaidEntry (PaidEntrance)

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {c : Constants} {r₀ cap horizon : ℝ} {D : RegisteredSlab c r₀ cap horizon}
    {A : CollisionData} {ρ : ℝ} {collision : SmoothMixedCollision c A ρ}
    {S : RadialRegistration.Selection c (adjusted A collision.adjustment)}
    {b : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ} {trial : ChosenTrial S.fit completedSectors b widths C}
    {n j₀ visible : ℕ} {η δ : ℝ} {cube : WickVertexCubeFamily n}
    {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {N : ℕ} {τ K Khead : ℝ}
    {sched : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table sched N} {O : RegisteredReserveInputs (.marked T)}

local notation "X₀" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)
local notation "J₀" => Barriers.threshold c (D.e.bound * D.e.small)

/-- The table, first row and placement can determine the raw lists.
The upper clock then controls every signed prefix including both
registered products and their relative product. Its flat spectrum is
the actual fine trial used for the ray tests. -/
theorem BeforeFrames.install (ready : BeforeFrames D collision S trial Y N)
    (hK : 17 ≤ K) (prices : TableBounds T K Khead)
    {s : Schedule} (hs : s.floor = N)
    {first : ℕ} {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {shell : ℕ → Op completedHilbert}
    {d d' : ℕ → ℝ} (W : PhysicalWord S Y motion s first d d' shell)
    {ℓ price : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j} (paid : PaidEntrance c ℓ hℓ price)
    {E : ScheduleInputs} {cost : ℕ → ℝ}
    (tests : WindowTests E (einsteinEnergyStageCost c price cost) S.design.windows S.blocks.trialPower)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower
      (einsteinTable c ℓ hℓ))
    {massFloor : ℝ} (hm : S.mesh.B < massFloor) (hh : S.mesh.B < S.design.windows.high)
    {layer : ℕ} (hl : 0 < layer) (hStart : (2 : ℝ)^(layer+1) ≤ S.design.windows.high)
    (V : FactorMap (elementaryBoundary c)) (M : Opening O)
    (copies : PolygonCopies M.generators (max 22 sched.C) N)
    (admitted : ∀ j, Data (x := X₀) (M.read.column j))
    (cosine : ∀ j, Data (x := X₀)
      ((M.resolution j).bounded (fun t => (Real.cos (M.angle t) : ℂ)) * O.Q j))
    (sine : ∀ j, Data (x := X₀)
      ((M.resolution j).bounded (fun t => (Real.sin (M.angle t) : ℂ)) * O.Q j))
    (budget : ℕ → ℝ≥0) (extra : ℕ → Set (Unitary completedHilbert completedHilbert))
    (pieces stockSize length : ℕ → ℕ) (hExtra : ∀ i, PrecompactUnitaryFamily (extra i)) :
    let H := M.bounds hK prices.depths copies.tuples admitted cosine sine
    let Q := outerWord W.U₀ W.Ug W.Sa W.Ss W.R
    ∃ U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve),
    ∃ hU : U.fit = S.fit,
    let P := calibratedPrincipal S cal (S.bounds U hU) (Z.regular Q) V
    let F := M.family H P
    U.frame.massFloor = massFloor ∧ U.frame.injection.profile.firstLayer = layer ∧
    FrameTests S budget (fun i => fieldUnits F ∪ extra i) pieces stockSize length σ
      (einsteinTable c ℓ hℓ) U massFloor ∧
    U.fit.flat = trial.trial.joint ∧
    Readings D collision S trial cal hU Y N ∧
    RegisteredHead.OnStrips (base c) N F.regular.map ∧ JointOrders (base c).F F.regular.map ∧
    ∀ (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants),
      let p := (registeredPlans F m k).1
      let q := (registeredPlans F m k).2
      let o := operating S F ps G
      let x := D.final F p (o .final)
      let y := D.stopped F q (o .stopped)
      waveConclusion S F p q ps G ∧
      (∀ side r, (o side).available r = true ↔ ∃ a, G side a r) ∧
      x.Q.cutoff.chart = y.Q.cutoff.chart ∧ x.Q.cutoff.chart.radius = D.s ∧
      Canonical.Linearizes (D.background F p (o .final)) D.S ∧
      Canonical.Linearizes (D.stoppedBackground F q (o .stopped)) D.S ∧
      Canonical.BH.protectedCentres (D.field F p (o .final)) (D.background F p (o .final)) J₀ ∧
      ∀ L > (0:ℝ), ∃ C₀ ≥ (0:ℝ), ∀ v w : completedHilbert.E,
        Graph (x.F.energy.power (23/15)) v w →
        x.F.energy.graphBound (23/15) (x.energyMap (x.F.scaling L v)) (C₀ * ‖w‖) ∧
        y.F.energy.graphBound (23/15) (y.energyMap (y.F.scaling L v)) (C₀ * ‖w‖) := by
  intro H Q
  obtain ⟨U, hU, mass, _, firstLayer, _, _, _, signed⟩ :=
    M.signed_frame S cal budget extra pieces stockSize length H (Z.regular Q) V hExtra hm hh
      layer hl hStart
  have install : Readings D collision S trial cal hU Y N := ready cal hU
  obtain ⟨strips, joint, _⟩ := install hs W
  have flat : U.fit.flat = trial.trial.joint := by rw [hU, trial.resolution]
  refine ⟨U, hU, mass, firstLayer, signed, flat, install, strips, joint, ?_⟩
  intro m k ps G p q o x y
  let F := M.family H (calibratedPrincipal S cal (S.bounds U hU) (Z.regular Q) V)
  obtain ⟨same, radius, _, _, _, _, _, _, hx, hy, _, _, _, _, _, centres⟩ :=
    D.common F p q (o .final) (o .stopped)
  exact ⟨M.selectedWaves S cal (S.bounds U hU) Z Q V H m k ps G,
    RegisteredEnergyOrigin.available S F ps G, same, radius, hx, hy, centres,
    fun _ hL => paid S hσ E cost tests cal (S.bounds U hU) F p q ps G rfl rfl D hL⟩

end QG.Scalar.Integration.Marked
