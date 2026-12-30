import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingTangentLoad
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingPointSymbols
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingOrderedAt
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingThickData
import QG.Scalar.Fields.Flight.Grazing.FlightFrameSlots

/-! A single signed open chart and a single list for both pilot tests. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology ContDiff SchwartzMap Matrix

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet Fields QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Geometry QG.Geometry.Hamiltonian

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

open QG.Scalar.Binding.PressureFillingGateCovariance

local notation "Rot" => Space3 ≃ₗᵢ[ℝ] Space3
local notation "Mat" => Matrix Component Component ℂ
local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)

/-- At the prescribed network radius use the given quantizations on the open
chart. Both integrated tests use the same unphased real tangent product. -/
theorem pilotGrazingInstalledAt (F : EinsteinFlow c)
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
    ∃ O : Set Param, IsOpen O ∧ O ⊆ B.V ∩ {θ : Param | 0 < θ.1} ∧
      cthickening ρ (closedBall center B.r) ⊆ O ∧
      let I := O ×ˢ Ioo (-τ) τ
      let K := cthickening ρ (closedBall center B.r) ×ˢ Icc (-(τ/2)) (τ/2)
      let y := fun q : Param × ℝ => F.flow (energyData c (seedLabel c χ q.1)) q.2
      let H := fun q z => baseDensityValues c (y q) (F.base.lift (y q)) z
      let ψ := fun q z => flightFrameRoot (H q z)
      let A := fderiv ℝ (fderiv ℝ (flightFrameLagrangian c))
      let M := fun (P : DensityValues) (k : Space3) => flightFramePlaneMatrix c P (fun i => k i)
      IsOpen I ∧ IsCompact K ∧ K ⊆ I ∧
      (∀ q ∈ I, SmoothEnergy (y q) ∧ xNorm 6 (y q) < ε) ∧
      (∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) I) ∧
      FlightFrameDegree I 1 (flightFrameFrequency F χ) (fun k => (‖k‖:ℂ)) ∧
      (∀ q ∈ I, ∀ z, 0 < ψ q z ∧ (H q z).metric = (ψ q z)^4 • (1:Mat3) ∧
        0 < 1+(H q z).lapseCorrection) ∧
      FlightFrameAtInfinity I ψ 1 ∧ FlightFrameAtInfinity I (fun q z => (ψ q z)⁻¹) 1 ∧
      FlightFrameAtInfinity I (fun q z => (ψ q z)^2 / (1+(H q z).lapseCorrection)) 1 ∧
      FlightFrameCoefficient I (fun q z => Real.log ((H q z).metric 0 0)) ∧
      (∀ u v : Jet, FlightFrameAtInfinity I
        (fun q z => A (flightFrameBase c (y q) (F.base.lift (y q)) z) u v)
        (A (flatValues.coords,0) u v)) ∧
      (∀ i j, FlightFrameSeparable I (fun q z k => (M (H q z) k i j : ℂ))
        (fun k => (M flatValues k i j : ℂ))) ∧
      (∀ i j, FlightFrameSeparable I (fun q z k => ((M (H q z) k)⁻¹ i j : ℂ))
        (fun k => ((M flatValues k)⁻¹ i j : ℂ))) ∧
      (∀ β ∈ cthickening ρ (closedBall center B.r),
        let r := fun q z => (ψ q z)^2 / (1+(H q z).lapseCorrection)
        (∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) z, r (β,0) (U z) = r (β,0) z) ∧
        ∀ s, |s| < τ/2 → ∀ z : Space3, z ≠ 0 →
          Real.log ((H (β,s) z).metric 0 0) = Real.log ((B.A β).ψ (s,‖z‖)^4)) ∧
      ∀ n : ℕ, ∀ C : Fin n → Time → Space3 → Space3 → Mat,
        (∀ θ ∈ closedBall center B.r, ∀ i (U : Rot) x,
          ∀ k ∈ sphere (0:Space3) 1, ∀ w : Fibre,
            (C i (θ,0) (U x) (U k)).mulVec ((componentRotation U).mulVec w) =
              (componentRotation U).mulVec ((C i (θ,0) x k).mulVec w)) →
        ∀ g : Fin n → Param → ℝ → Factor,
          (∀ i, FlightFrameQuantizedMatrix I I (i.val+1)
            (fun q x k => flightFrameAntiSymbol (flightFrameInverseSpeed (H q x)) (C i q x k))
            (g i)) →
          let a := pilotGrazingCorrections g
          ∀ {N : ℕ} {G : Component → Component → Fin (N+1) → Time → Symbol},
            (∀ i j r, FlightFrameSeparable I (G i j r) 0) →
            (∀ θ ∈ closedBall center B.r, ∀ t, |t| < τ/2 → ∀ y p : Space3,
              y ≠ 0 → p ≠ 0 → ∀ j, j ≠ sc → G sc j 0 (θ,t) y p = 0) →
            ∀ J : SeedPilotAnnulus B,
              let p := fun q z => Real.log ((H q z).metric 0 0)
              PilotGrazingTangentLoad F J (cthickening ρ (closedBall center B.r)) a V G 0 p FlightFrameWeak →
              PilotGrazingTangentLoad F J (closedBall center B.r) a V G 8 p FlightFrameWeak →
              PilotGrazingSmallFrameSymbols F J ρ := by
  obtain ⟨δ,hδ,chart⟩ := pilotGrazingThickData F hτ hε
  obtain ⟨d,hd,price⟩ := pilotGrazingRestored_weak_velocity F hτ
  obtain ⟨_,V,_,hV,_⟩ := flight_frame_slots
  refine ⟨min δ d,lt_min hδ hd,V,hV,?_⟩
  intro x e χ hχ b center B hFlow hLift ρ hIn hSmall
  obtain ⟨O,hO,hInside,hCover,hI,hK,hKI,hSmooth,hCoords,hFreq,hValue,hRoot,hInv,
      hSpeed,hLog,hJet,hMatrix,hMatrixInv,hRead⟩ :=
    chart B hFlow hLift hIn (fun β hβ => (lt_min_iff.mp (hSmall β hβ)).1)
  refine ⟨O,hO,hInside,hCover,?_⟩
  intro I K y H ψ A M
  refine ⟨hI,hK,hKI,hSmooth,hCoords,hFreq,hValue,hRoot,hInv,hSpeed,hLog,hJet,hMatrix,
    hMatrixInv,hRead,?_⟩
  intro n C hRot g hg
  let s := fun q z => flightFrameInverseSpeed (H q z)
  obtain ⟨W,hW,hList,hCov,hRows⟩ :=
    pilotGrazingOrderedAt B.spans.1.le hτ hI hKI hg
      (fun θ hθ i U => flight_frame_anti_rotation (C := C i (θ,0)) (r := s (θ,0)) U
        ((hRead θ (self_subset_cthickening _ hθ)).1 U) (hRot θ hθ i U))
  intro a N G hG hZero J p frozen moving
  let Z := cthickening ρ (closedBall center B.r)
  have log (β : Param) (hβ : β ∈ Z) (t : ℝ) (ht : |t| < τ/2) :
      (β,t) ∈ I ∧ ∀ z : Space3, z ≠ 0 → p (β,t) z = Real.log ((B.A β).ψ (t,‖z‖)^4) :=
    ⟨hKI ⟨hβ,abs_le.mp ht.le⟩,(hRead β hβ).2 t ht⟩
  have diff (β : Param) (hβ : β ∈ Z) (t : ℝ) (ht : |t| < τ/2) :
      ∀ q ∈ a β, DifferentiableAt ℝ (fun u => (q u).1) t ∧
        DifferentiableAt ℝ (fun u => (q u).2) t := by
    intro q hq
    obtain ⟨_,h₁,h₂,_⟩ := (hList β hβ).2 t ht q hq
    exact ⟨h₁,h₂⟩
  have onBox : closedBall center B.r ⊆ Z := self_subset_cthickening _
  have hOne : ∀ η ∈ ({1} : Set ℂ), ‖η‖ = 1 := by simp
  have hBoth : ∀ η ∈ ({1,Complex.I} : Set ℂ), ‖η‖ = 1 := by simp
  have load₀ := pilotGrazingTangentLoad hI hLog log diff frozen hOne
  have load₈ := pilotGrazingTangentLoad hI hLog
    (fun β hβ => log β (onBox hβ)) (fun β hβ => diff β (onBox hβ)) moving hBoth
  have small (β : Param) (hβ : β ∈ Z) : xNorm 6 (energyData c (seedLabel c χ β)) < d :=
    (lt_min_iff.mp (hSmall β hβ)).2
  apply pilotGrazingPointSymbols hτ n hW hList hCov hRows hI hKI hG hZero
  intro S hS
  exact ⟨price B hFlow hLift hIn small hI hKI hFreq.sep hV hG (J := J) (Z := Z) Subset.rfl
      (a := a) (n := 32) (k := 0) (j := 0) (r := 0) (by decide) (by decide) hOne load₀ S hS,
    price B hFlow hLift hIn small hI hKI hFreq.sep hV hG (J := J) onBox
      (a := a) (n := 32) (k := 32) (j := 2) (r := 8) (by decide) (by decide) hBoth load₈ S hS⟩

end QG.Scalar.Measurements.Stations
