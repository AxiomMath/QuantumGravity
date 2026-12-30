import QG.Scalar.Measurements.Survey.Launches.PilotGrazingThickCoefficients
import QG.Scalar.Fields.Flight.Corrections.FlightFrameConeGerm

/-! The orbit, generator and physical coefficients share the prescribed signed chart. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set Metric ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow
open QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open Fields QG.Scalar.Laboratory.PilotGrazingAmbient
open scoped Topology ContDiff

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)

theorem pilotGrazingThickData {c : Constants} (F : EinsteinFlow c) {τ : ℝ}
    (hτ : 0 < τ) {ε : ℝ} (hε : 0 < ε) :
    ∃ cap > (0:ℝ), ∀ {x : Realized c} {e : Canonical.Background x}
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
      ∀ β ∈ cthickening ρ (closedBall center B.r),
        let r := fun q z => (ψ q z)^2 / (1+(H q z).lapseCorrection)
        (∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) z, r (β,0) (U z) = r (β,0) z) ∧
        ∀ s, |s| < τ/2 → ∀ z : Space3, z ≠ 0 →
          Real.log ((H (β,s) z).metric 0 0) = Real.log ((B.A β).ψ (s,‖z‖)^4) := by
  have hPositive : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hCone⟩ :=
    (hPositive.and (flight_frame_graph_cone (E := Param × ℝ) F.base)).exists
  obtain ⟨cap₁, hcap₁, coefficients⟩ := pilotGrazingThickCoefficients F hτ
  obtain ⟨cap₂, hcap₂, orbit⟩ := pilotGrazingThickOrbit F hτ (lt_min hε hr)
  refine ⟨min cap₁ cap₂, lt_min hcap₁ hcap₂, ?_⟩
  intro x e χ hχ b center B hFlow hLift ρ hInside hSmall
  obtain ⟨O₁, hOpen₁, hIn₁, hCover₁, _, hK, hCompact₁, hMetric, hRoot, hInvRoot, hSpeed, hLog,
      hHessian, hMatrix, hInvMatrix, hIdentities⟩ :=
    coefficients B hFlow hLift hInside (fun β hβ => (lt_min_iff.mp (hSmall β hβ)).1)
  obtain ⟨O₂, hOpen₂, _, hCover₂, hOrbit, hCoordinates⟩ :=
    orbit B hFlow hInside (fun β hβ => (lt_min_iff.mp (hSmall β hβ)).2)
  refine ⟨O₁ ∩ O₂, hOpen₁.inter hOpen₂, inter_subset_left.trans hIn₁,
    fun _ hβ => ⟨hCover₁ hβ, hCover₂ hβ⟩, ?_⟩
  intro I K y H ψ A M
  have hSub₁ : I ⊆ O₁ ×ˢ Ioo (-τ) τ := Set.prod_mono inter_subset_left Subset.rfl
  have hSub₂ : I ⊆ O₂ ×ˢ Ioo (-τ) τ := Set.prod_mono inter_subset_right Subset.rfl
  have hI : IsOpen I := (hOpen₁.inter hOpen₂).prod isOpen_Ioo
  have hKI : K ⊆ I := fun q hq => ⟨⟨(hCompact₁ hq).1, hCover₂ hq.1⟩, (hCompact₁ hq).2⟩
  have hRegular (q : Param × ℝ) (hq : q ∈ I) : SmoothEnergy (y q) ∧ xNorm 6 (y q) < ε := by
    obtain ⟨hs, h₆⟩ := hOrbit q (hSub₂ hq)
    exact ⟨hs, (lt_min_iff.mp h₆).1⟩
  have hNorm (q : Param × ℝ) (hq : q ∈ I) : SmoothEnergy (y q) ∧ xNorm 2 (y q) ≤ r := by
    obtain ⟨hs, h₆⟩ := hOrbit q (hSub₂ hq)
    exact ⟨hs, (lower_X (by decide : 2 ≤ 6) (hs 6)).2.trans (lt_min_iff.mp h₆).2.le⟩
  have hDiff (m : ℕ) : ContDiffOn ℝ ∞ (coordinates m ∘ y) I :=
    (hCoordinates m).mono hSub₂
  have hFrequency : FlightFrameDegree I 1 (flightFrameFrequency F χ) (fun k => (‖k‖ : ℂ)) :=
    hCone hNorm hDiff
  have hSeparable {f : (Param × ℝ) → Space3 → Space3 → ℂ} {g : Space3 → ℂ}
      (hf : FlightFrameSeparable (O₁ ×ˢ Ioo (-τ) τ) f g) : FlightFrameSeparable I f g := by
    obtain ⟨ι, hι, p, a, k, hp, hk, hRead, hFlat⟩ := hf
    exact ⟨ι, hι, p, a, k, fun i => FlightFrameCoefficient.mono (hp i) hSub₁,
      hk, fun q hq => hRead q (hSub₁ hq), hFlat⟩
  exact ⟨hI, hK, hKI, hRegular, hDiff, hFrequency,
    fun q hq => hMetric q (hSub₁ hq), FlightFrameCoefficient.mono hRoot hSub₁,
    FlightFrameCoefficient.mono hInvRoot hSub₁, FlightFrameCoefficient.mono hSpeed hSub₁,
    hLog.mono hSub₁, fun u v => FlightFrameCoefficient.mono (hHessian u v) hSub₁,
    fun i j => hSeparable (hMatrix i j), fun i j => hSeparable (hInvMatrix i j), hIdentities⟩


end QG.Scalar.Measurements.Stations
