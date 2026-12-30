import QG.Scalar.Measurements.Survey.Rim.PilotGrazingInstalledAt

/-! The physical correction list at the radius chosen by the station network. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology ContDiff SchwartzMap Matrix

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet Fields QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Binding.PressureFillingGateCovariance

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

attribute [local instance] flightFrameTopology

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} {B : SeedBox e hχ b τ center}

local notation "Time" => Param × ℝ
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Symbol" => Space3 → Space3 → ℂ
local notation "Rot" => Space3 ≃ₗᵢ[ℝ] Space3
local notation "Mat" => Matrix Component Component ℂ
local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)

/-- Use one ordered family and lower series on the open signed chart.
The final test receives this chart, the list in application order,
the lower series and the logarithm of the actual metric entry. -/
def PilotGrazingCorrectionsOn (F : EinsteinFlow c) (B : SeedBox e hχ b τ center)
    (ρ ε : ℝ) (test : Set (Time) → (Param → List (ℝ → Factor)) →
      (N : ℕ) → (Component → Component → Fin (N+1) → Time → Symbol) →
      (Time → Function3) → Prop) : Prop :=
  let Z := cthickening ρ (closedBall center B.r)
  ∀ O : Set Param, IsOpen O → O ⊆ B.V ∩ {θ : Param | 0 < θ.1} → Z ⊆ O →
    let I := O ×ˢ Ioo (-τ) τ
    let K := Z ×ˢ Icc (-(τ/2)) (τ/2)
    let y := fun q : Time => F.flow (energyData c (seedLabel c χ q.1)) q.2
    let H := fun q z => baseDensityValues c (y q) (F.base.lift (y q)) z
    let ψ := fun q z => flightFrameRoot (H q z)
    let A := fderiv ℝ (fderiv ℝ (flightFrameLagrangian c))
    let M := fun (P : DensityValues) (k : Space3) => flightFramePlaneMatrix c P (fun i => k i)
    let p := fun q z => Real.log ((H q z).metric 0 0)
    IsOpen I → IsCompact K → K ⊆ I →
    (∀ q ∈ I, SmoothEnergy (y q) ∧ xNorm 6 (y q) < ε) →
    (∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) I) →
    FlightFrameDegree I 1 (flightFrameFrequency F χ) (fun k => (‖k‖:ℂ)) →
    (∀ q ∈ I, ∀ z, 0 < ψ q z ∧ (H q z).metric = (ψ q z)^4 • (1:Mat3) ∧
      0 < 1+(H q z).lapseCorrection) →
    FlightFrameAtInfinity I ψ 1 → FlightFrameAtInfinity I (fun q z => (ψ q z)⁻¹) 1 →
    FlightFrameAtInfinity I (fun q z => (ψ q z)^2 / (1+(H q z).lapseCorrection)) 1 →
    FlightFrameCoefficient I p →
    (∀ u v : Jet, FlightFrameAtInfinity I
      (fun q z => A (flightFrameBase c (y q) (F.base.lift (y q)) z) u v)
      (A (flatValues.coords,0) u v)) →
    (∀ i j, FlightFrameSeparable I (fun q z k => (M (H q z) k i j : ℂ))
      (fun k => (M flatValues k i j : ℂ))) →
    (∀ i j, FlightFrameSeparable I (fun q z k => ((M (H q z) k)⁻¹ i j : ℂ))
      (fun k => ((M flatValues k)⁻¹ i j : ℂ))) →
    (∀ β ∈ Z, let r := fun q z => (ψ q z)^2 / (1+(H q z).lapseCorrection)
      (∀ (U : Rot) z, r (β,0) (U z) = r (β,0) z) ∧
      ∀ s, |s| < τ/2 → ∀ z : Space3, z ≠ 0 → p (β,s) z = Real.log ((B.A β).ψ (s,‖z‖)^4)) →
    ∃ (n : ℕ) (C : Fin n → Time → Space3 → Space3 → Mat) (g : Fin n → Param → ℝ → Factor)
      (N : ℕ) (G : Component → Component → Fin (N+1) → Time → Symbol),
      (∀ θ ∈ closedBall center B.r, ∀ i (U : Rot) x,
        ∀ k ∈ sphere (0:Space3) 1, ∀ w : Fibre,
          (C i (θ,0) (U x) (U k)).mulVec ((componentRotation U).mulVec w) =
            (componentRotation U).mulVec ((C i (θ,0) x k).mulVec w)) ∧
      (∀ i, FlightFrameQuantizedMatrix I I (i.val+1)
        (fun q x k => flightFrameAntiSymbol (flightFrameInverseSpeed (H q x)) (C i q x k)) (g i)) ∧
      (∀ i j r, FlightFrameSeparable I (G i j r) 0) ∧
      (∀ θ ∈ closedBall center B.r, ∀ t, |t| < τ/2 → ∀ y k : Space3,
        y ≠ 0 → k ≠ 0 → ∀ j, j ≠ sc → G sc j 0 (θ,t) y k = 0) ∧
      test I (pilotGrazingCorrections g) N G p

/-- The two weak Cartesian loads on the installed correction family. -/
def PilotGrazingWeakCorrections (F : EinsteinFlow c) (J : SeedPilotAnnulus B)
    (ρ ε : ℝ) (V : In) : Prop :=
  PilotGrazingCorrectionsOn F B ρ ε fun _ a _ G p =>
    PilotGrazingTangentLoad F J (cthickening ρ (closedBall center B.r)) a V G 0 p FlightFrameWeak ∧
    PilotGrazingTangentLoad F J (closedBall center B.r) a V G 8 p FlightFrameWeak

theorem pilotGrazingWeakCorrections (F : EinsteinFlow c)
    (hτ : 0 < τ) {ε : ℝ} (hε : 0 < ε) :
    ∃ cap > (0:ℝ), ∃ V : In,
    (∀ v : Slots, ∀ᵐ k ∂volume, frameRep (V v).val k =
      radialMeshFibreProjection k (fun a => v a k)) ∧
    ∀ {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {b : ℝ} {center : Param}
      (B : SeedBox e hχ b τ center), e.flow = F.flow → e.lift = F.base.lift →
    ∀ {ρ : ℝ}, cthickening ρ (closedBall center B.r) ⊆ B.V ∩ {θ : Param | 0 < θ.1} →
    (∀ β ∈ cthickening ρ (closedBall center B.r),
      xNorm 6 (energyData c (seedLabel c χ β)) < cap) →
    ∀ J : SeedPilotAnnulus B, PilotGrazingWeakCorrections F J ρ ε V →
      PilotGrazingSmallFrameSymbols F J ρ := by
  obtain ⟨cap,hcap,V,hV,run⟩ := pilotGrazingInstalledAt F hτ hε
  refine ⟨cap,hcap,V,hV,?_⟩
  intro x e χ hχ b center B hFlow hLift ρ inside small J tests
  obtain ⟨O,hO,hInside,hCover,hI,hK,hKI,hSmooth,hCoords,hFreq,hValue,hRoot,hInv,
    hSpeed,hLog,hJet,hMatrix,hMatrixInv,hRead,install⟩ := run B hFlow hLift inside small
  obtain ⟨n,C,g,N,G,hRot,hg,hG,hZero,frozen,moving⟩ :=
    tests O hO hInside hCover hI hK hKI hSmooth hCoords hFreq hValue hRoot hInv
      hSpeed hLog hJet hMatrix hMatrixInv hRead
  exact install n C hRot g hg (N := N) (G := G) hG hZero J frozen moving

end QG.Scalar.Measurements.Stations
