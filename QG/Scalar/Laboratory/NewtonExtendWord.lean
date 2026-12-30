import QG.Scalar.Laboratory.NewtonRegistration
import QG.Scalar.Laboratory.Newton.Flow.NewtonWordFrame

/-! One frame chosen on the signed continuation list of the actual
field before the operating data of either prescription. -/

noncomputable section

open Filter Set
open scoped Topology NNReal

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH ScalarModel.Paths Witness Boson QG.Approximation Fields QG.Scalar.Integration
open Scattering Scattering.ParticleCalibration
open RegisteredSplitting RegisteredSplitting.ColourSeries RegisteredNearby RegisteredContinuation
open Scattering.AnnularFrame
open RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Geometry (CalibrationFit solveEinsteinFlow)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

/-- Extend the selected word through any ordered five factors
satisfying the number support and the placement tests. -/
theorem newton_extend_word {c : Constants} {r₀ limit horizon : ℝ} (D : RegisteredSlab c r₀ limit horizon)
    {A : CollisionData} {S : RadialRegistration.Selection c A}
    {b : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ}
    (trial : ChosenTrial S.fit completedSectors b widths C)
    {n j₀ visible : ℕ} {η δ : ℝ} {cube : WickVertexCubeFamily n}
    {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (word : PhysicalWord S Y motion s first d d' shell)
    (h : NewtonReadingsOnWord D trial word)
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower
      (einsteinTable c ℓ hℓ))
    (V B K O E : FactorMap (elementaryBoundary c))
    (support : ∀ U ∈ [B.map, K.map, O.map, E.map],
      ∀ v, U ((elementaryBoundary c).boundary.fock.number.P (Iic 2) v) =
        (elementaryBoundary c).boundary.fock.number.P (Iic 2) v)
    (placement : NewtonPlacementBounds c
      ((((E.map.trans O.map).trans K.map.symm).trans B.map).trans V.map)
      (Barriers.threshold c (D.e.bound * D.e.small)))
    (budget : ℕ → ℝ≥0) (extra : ℕ → Set (Unitary completedHilbert completedHilbert))
    (pieces stockSize length : ℕ → ℕ) (hExtra : ∀ i, PrecompactUnitaryFamily (extra i))
    {massFloor : ℝ} (hm : S.mesh.B < massFloor) (hh : S.mesh.B < S.design.windows.high)
    (layer : ℕ) (hl : 0 < layer) (hStart : (2 : ℝ)^(layer+1) ≤ S.design.windows.high) :
    ∃ U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve),
    ∃ hU : U.fit = S.fit,
    let F := RadialRegistration.family cal.particle (RadialRegistration.factor S.core (S.bounds U hU))
      (Z.regular (outerWord word.U₀ word.Ug word.Sa word.Ss word.R)) V B K O E
    U.frame.massFloor = massFloor ∧ U.frame.high = S.design.windows.high ∧
    U.frame.injection.profile.firstLayer = layer ∧
    FrameTests S budget (fun i => fieldUnits F ∪ extra i) pieces stockSize length σ
      (einsteinTable c ℓ hℓ) U massFloor ∧ U.fit.flat = trial.trial.joint ∧
    ∀ (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants),
    let p := (registeredPlans F m k).1
    let q := (registeredPlans F m k).2
    let o := operating S F ps G
    waveConclusion S F p q ps G ∧
    (D.final F p (o .final)).Q.cutoff.chart = (D.stopped F q (o .stopped)).Q.cutoff.chart ∧
    NewtonRegistration (D.field F p (o .final)) (D.factors F p (o .final))
      (D.background F p (o .final)) D.S completedSectors := by
  let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
  obtain ⟨U, hU, hMass, high, firstLayer, _, _, _, tests⟩ :=
    newton_word_frame S cal (Z.regular Q) V B K O E budget extra pieces stockSize length
      hExtra hm hh layer hl hStart
  refine ⟨U, hU, hMass, high, firstLayer, tests, by rw [hU, trial.resolution], ?_⟩
  intro m k ps G p q
  let F := RadialRegistration.family cal.particle (RadialRegistration.factor S.core (S.bounds U hU))
    (Z.regular Q) V B K O E
  exact newton_register_word D trial word h cal hU F rfl rfl rfl support placement p q ps G

end QG.Scalar.Laboratory
