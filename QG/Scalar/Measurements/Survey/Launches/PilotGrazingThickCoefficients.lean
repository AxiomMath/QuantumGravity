import QG.Scalar.Measurements.Survey.Launches.PilotGrazingThickOrbit
import QG.Scalar.Fields.Flight.Corrections.FlightFramePhysicalCoefficients
import QG.Scalar.Fields.Flight.Corrections.FlightFrameAntiSymbol
import QG.Scalar.Fields.Flight.Corrections.FlightFrameLogSlope

/-! A compact chart and coefficient identities at the prescribed network radius. -/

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

theorem pilotGrazingThickCoefficients {c : Constants} (F : EinsteinFlow c) {τ : ℝ}
    (hτ : 0 < τ) :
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
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hA, hψ, hlog, hM⟩ := (hpos.and
    ((flight_frame_hessian_coefficient (E := Param × ℝ) F.base).and
      ((flight_frame_graph_roots (E := Param × ℝ) F.base).and
        ((flight_frame_log_coefficient (E := Param × ℝ) F.base).and
          (flight_frame_separable_matrix (E := Param × ℝ) F.base))))).exists
  obtain ⟨cap, hcap, orbit⟩ := pilotGrazingThickOrbit F hτ hr
  refine ⟨cap, hcap, ?_⟩
  intro x e χ hχ b center B hFlow hLift ρ hInside hSmall
  obtain ⟨O, hO, hIn, hCover, hRegular, hCoords⟩ := orbit B hFlow hInside hSmall
  refine ⟨O, hO, hIn, hCover, ?_⟩
  intro I K y H ψ A M
  have hI : IsOpen I := hO.prod isOpen_Ioo
  have hy (q : Param × ℝ) (hq : q ∈ I) : SmoothEnergy (y q) ∧ xNorm 2 (y q) ≤ r := by
    obtain ⟨hs, h₆⟩ := hRegular q hq
    exact ⟨hs, (lower_X (by decide : 2 ≤ 6) (hs 6)).2.trans h₆.le⟩
  have hValue (q : Param × ℝ) (hq : q ∈ I) :
      F.flow (energyData c (B.z q.1)) q.2 = y q := by
    change F.flow (energyData c (B.z q.1)) q.2 =
      F.flow (energyData c (seedLabel c χ q.1)) q.2
    rw [B.label q.1 (hIn hq.1).1]
  have hHalo (q : Param × ℝ) (hq : q ∈ I) (z : Space3) :
      (H q z).metric = (1 + (F.base.lift (y q)).1.1 z) • (1 : Mat3) ∧
      (0 < 1 + (F.base.lift (y q)).1.1 z ∧ 0 < 1 + (H q z).lapseCorrection) ∧
      (z ≠ 0 → 1 + (F.base.lift (y q)).1.1 z = (B.A q.1).ψ (q.2, ‖z‖)^4) := by
    obtain ⟨hMetric, hPos, hRead⟩ := flight_frame_halo B q.1 hq.2
    rw [hFlow, hLift, hValue q hq] at hMetric hPos hRead
    exact ⟨hMetric z, hPos z, fun hz => (hRead z hz).1⟩
  have hH (q : Param × ℝ) (hq : q ∈ I) (z : Space3) :
      0 < ψ q z ∧ (H q z).metric = (ψ q z)^4 • (1 : Mat3) ∧
        0 < 1 + (H q z).lapseCorrection := by
    obtain ⟨hMetric, ⟨hPositive, hLapse⟩, _⟩ := hHalo q hq z
    let w := 1 + (F.base.lift (y q)).1.1 z
    have hw : 0 < w := hPositive
    have hRoot : ψ q z = Real.sqrt (Real.sqrt w) := by
      change Real.sqrt (Real.sqrt ((H q z).metric 0 0)) = _
      rw [hMetric]
      simp [w]
    rw [hRoot]
    refine ⟨by positivity, ?_, hLapse⟩
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt hw.le]
    exact hMetric
  obtain ⟨hp, hi, hl⟩ := hψ hy hCoords
  have hm := hM hy hCoords
  have ht := half_lt_self hτ
  have hDates := Icc_subset_Ioo (neg_lt_neg ht) ht
  refine ⟨hI, (isCompact_closedBall center B.r).cthickening.prod isCompact_Icc,
    Set.prod_mono hCover hDates, hH, hp, hi, hl, hlog hy hCoords, hA hI hy hCoords, hm,
    flight_frame_separable_inverse c (H := H) hp hi
      (fun q hq z => ⟨(hH q hq z).1, (hH q hq z).2.1⟩) hm, ?_⟩
  intro β hβ r
  have hβO := hCover hβ
  have hZero : (0 : ℝ) ∈ Ioo (-τ) τ := ⟨neg_neg_of_pos hτ, hτ⟩
  refine ⟨?_, ?_⟩
  · have hRot := (flight_frame_inverse_speed B β hZero).2.1
    rw [hFlow, hLift, hValue (β, 0) ⟨hβO, hZero⟩] at hRot
    exact hRot
  · intro s hs z hz
    have hq : (β, s) ∈ I := ⟨hβO, hDates (abs_le.mp hs.le)⟩
    obtain ⟨hMetric, _, hRead⟩ := hHalo (β, s) hq z
    rw [hMetric, hRead hz]
    simp


end QG.Scalar.Measurements.Stations
