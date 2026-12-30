import QG.Scalar.Integration.Placement.RegisteredBlockExchange
import QG.Scalar.Integration.Placement.RegisteredBlockOrders
import QG.Scalar.Integration.Experiments.RegisteredNewtonRays
import QG.Scalar.Integration.Experiments.RegisteredSharedSquare
import QG.Scalar.Integration.Experiments.RegisteredTableBounds

/-! The two registered orders and the Newton square on the laboratory placement. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Scattering QG.Scalar.Integration
open Scattering.ParticleCalibration
open QG.Scalar.Integration.Marked QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredNearby
open QG.Scalar.Integration.RegisteredEmission (PolygonCopies)
open QG.Scalar.Integration.RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Geometry (CalibrationFit)
open QG.Scalar.Measurements.Laboratory
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- One floor before the calibration and the laboratory data suffices
for the final and stopped cut orders and the signed Newton square. -/
theorem newton_block_inputs {c : Constants} {r₀ cap horizon : ℝ}
    (D : RegisteredSlab c r₀ cap horizon) {A : CollisionData}
    (S : RadialRegistration.Selection c A)
    {n j₀ visible : ℕ} {η δ : ℝ} {cube : WickVertexCubeFamily n}
    {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
    (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a) :
    let J₀ := Barriers.threshold c (D.e.bound * D.e.small)
    ∀ᶠ N : ℕ in atTop, ∀ {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
      (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower
        (einsteinTable c ℓ hℓ))
      {U : Canonical.UpperClock.Data S.design
        (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
      (hU : U.fit = S.fit)
      {s : Schedule} {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {first : ℕ} {d d' : ℕ → ℝ}
      {shell : ℕ → Op completedHilbert} (W : PhysicalWord S Y motion s first d d' shell)
      {τ K Khead : ℝ}
      {sched : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
      {T : QG.Scalar.Binding.PrivateBinding.Table sched N}, 17 ≤ K → TableBounds T K Khead →
    ∀ {O : RegisteredReserveInputs (.marked T)} (M : Opening O) (H : M.Bounds)
      (_copies : PolygonCopies M.generators (max 22 sched.C) N)
      (V₀ : FactorMap (elementaryBoundary c))
      {P₁ P₂ : ℕ → JointPrice} (lab : ElementaryPlan c P₁ P₂)
      (bins : ∀ j, lab.start ≤ j → Bins S.mesh j) (Zb : RegisteredClockBlocks),
      N ≤ Zb.s.floor → Zb.LaboratoryPlacement V₀ lab bins (Real.sqrt (J₀/2)) →
      O.Q = Zb.Q V₀.map →
    ∀ (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants),
      let Q := outerWord W.U₀ W.Ug W.Sa W.Ss W.R
      let V := V₀.trans (lab.factor bins)
      let P := calibratedPrincipal S cal (S.bounds U hU) (Z.regular Q) V
      let F := M.family H P
      let p := (registeredPlans F m k).1
      let q := (registeredPlans F m k).2
      let o := operating S F ps G
      RegisteredProductOrders F ∧ RegisteredCutOrders (D.final F p (o .final)) ∧
        RegisteredCutOrders (D.stopped F q (o .stopped)) ∧
        NewtonLowSquare (D.factors F p (o .final)) completedSectors J₀ := by
  intro J₀
  have hB := half_pos (mul_pos (mass_pos c) (radialDyad_pos visible))
  obtain ⟨_, _, both⟩ := D.eventually_blockSquare (half_pos hB)
  filter_upwards [both] with N square
  intro σ ℓ hℓ cal U hU s motion first d d' shell W τ K Khead sched T hK prices O M H copies
    V₀ P₁ P₂ lab bins Zb hFloor place hHead m k ps G Q V P F p q o
  have head : O.Q = Zb.Q V.map := hHead.trans place.head.symm
  obtain ⟨product, finalOrders, stoppedOrders⟩ :=
    M.blockOrders S cal (S.bounds U hU) Z Q V H m k ps G D hK prices.depths prices.moving copies
      Zb place.carrier head place.band (place.strips N) place.radial W.joint place.joint
      (le_max_left _ _) (le_max_left _ _)
      W.bands.affine W.bands.inverse.affine place.forward place.inverse
  have low := (square M H P p (o .final) Zb hFloor place.carrier head copies place.square Q
    (fun v hv => (W.bands.low v hv).1)).1
  exact ⟨product, finalOrders, stoppedOrders, low⟩

end QG.Scalar.Fields
