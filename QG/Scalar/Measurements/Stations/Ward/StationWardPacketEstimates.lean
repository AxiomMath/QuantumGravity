import QG.Scalar.Measurements.Stations.Ward.StationWardPackets
import QG.Scalar.Measurements.Stations.Ward.StationWardSpectralEstimates
import QG.Scalar.Fields.Flight.Screen.FlightFramePhysical
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeEstimates

/-! The measured registration with both optical time estimates installed. -/

noncomputable section

open Filter Set Metric
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null ScalarModel.Shares Canonical.Null Canonical.Stations
open Boson Fields QG.Scalar.Geometry QG.Scalar.Laboratory
open QG.Scalar.Geometry.Dirichlet (StationaryEnergy)
open private enlargeCap from QG.Scalar.Measurements.Stations.Optics.StationOpticalSelection
open private frame_enlarge from QG.Scalar.Fields.Flight.Screen.FlightFramePhysical

set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {τ : ℝ}

def StationWardPacketEstimates (e : Canonical.Background x) (τ : ℝ) : Prop :=
  ∀ (χ : Test) (hχ : Completion χ), ∃ δ > (0:ℝ),
  ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ D : StationLowDomain e χ τ a,
  ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ ρ in 𝓝[>] (0:ℝ),
    let p : Param := (Real.pi*c.G*η^2,a)
    ∀ B : SeedBox e hχ b τ p, B.r = ρ → StationProbeBox B δ →
    ∀ (R : StationRankBox D B) (H : ∀ θ ∈ closedBall p B.r, Amp → FaceAffineL2 (B.D θ).B),
      (∀ θ hθ, FlightWardOn (B.D θ) hχ θ τ (H θ hθ)) →
      ∃ s l r d T h : ℝ, StationWardStrip s l (b/4) r d b ∧ l ≤ T ∧ T < h ∧ h < b ∧
      ∃ ψ : QuotientPoint → ℝ, StationWaveWindow 0 T h ψ ∧
        (∀ q ∈ Icc s l ×ˢ Icc (0:ℝ) d, ψ =ᶠ[𝓝 q] (fun _ => 1)) ∧
      ∃ Q > (1:ℝ), ∃ A > (0:ℝ), ∃ m : ℕ, ∀ θ hθ,
      ∃ (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) (H θ hθ))
        (F : Tangent),
        StationWaveFrame b A F ∧ StationWaveFrame b A (tangentInv F) ∧
        C.WardRapid T ψ ∧ C.WardPackets T ψ F Q A ∧ C.WardLow ψ m A

/-- The order from the compact-source Baire argument is chosen separately
at each mark. Only the two quantitative tests require a common constant. -/
theorem StationWardPacketEstimates.spectral (tests : StationWardPacketEstimates e τ)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (hτ : 0 < τ) : StationWardSpectralEstimates e τ := by
  intro χ hχ
  obtain ⟨δ,hδ,estimate⟩ := tests χ hχ
  let cap := min δ (min e.small (e.time/τ))
  have hcap : 0 < cap :=
    lt_min hδ (lt_min e.positive.2.1 (div_pos e.positive.2.2.1 hτ))
  have hSmall : cap ∈ Ioc 0 e.small := ⟨hcap,(min_le_right ..).trans (min_le_left ..)⟩
  have hTime : τ ≤ e.time/cap := by
    rw [le_div_iff₀ hcap,mul_comm]
    exact (le_div_iff₀ hτ).mp ((min_le_right ..).trans (min_le_right ..))
  refine ⟨cap,hcap,?_⟩
  filter_upwards [estimate,self_mem_nhdsWithin] with a ha ha₀
  intro D
  filter_upwards [ha D,D.canonicalOn (hχ := hχ) (show 0 < a from ha₀),
    self_mem_nhdsWithin] with b hb hc hb₀
  filter_upwards [hb,hc] with η hη hcη
  filter_upwards [hη,hcη] with ρ hρ hcρ
  intro p B hB box R H hH
  have hpos : 0 < b := hb₀
  obtain ⟨K,hK,bound⟩ := (hcρ b ⟨le_rfl,by linarith⟩ B hB).2 R
  obtain ⟨s,l,r,d,T,h,U,hl,hT,hh,ψ,cut,one,Q,hQ,A,hA,m,price⟩ :=
    hρ B hB (enlargeCap box (min_le_left ..)) R H hH
  obtain ⟨L,hL,exclude⟩ := stationWardPackets hQ hA
  refine ⟨s,l,r,d,T,h,U,hl,hT,hh,ψ,cut,one,6*Q,by linarith,L,hA.trans_le hL,m,?_⟩
  intro θ hθ
  obtain ⟨C,F,forward,inverse,rapid,packets,low⟩ := price θ hθ
  obtain ⟨G,signals,physical,domain⟩ := R.wardColumns hθ C hK (bound θ hθ C)
    E hLift hRadius hSmall hTime box (hH θ hθ) (U.geometry.1.trans_le hl) hT hh cut rapid inverse
  refine ⟨C,F,G,frame_enlarge forward hL,frame_enlarge inverse hL,signals,physical,
    exclude signals domain packets,?_⟩
  intro f hf small
  obtain ⟨Z,hZ,size⟩ := low f hf small
  exact ⟨Z,hZ,fun J q hq hq₀ => (size J q hq hq₀).trans
    (mul_le_mul_of_nonneg_right hL (sq_nonneg _))⟩

open QG.Scalar.Integration Witness QG.Approximation

set_option backward.isDefEq.respectTransparency false in
theorem stationMeasuredPackets (c : Constants) :
    ∃ reg : QG.Scalar.Measurements.Laboratory.Registration c,
      let w := reg.field
      let e := reg.D.background reg.F reg.p reg.o
      let S := reg.D.S
      MeasuredG w c.G ∧ Canonical.EinsteinLimit w e S ∧
      ∀ {τ : ℝ} (hτ : 0 < τ), StationWardPacketEstimates e τ →
        Canonical.Boundary w e S ∧ Canonical.Pilot w e S ∧ StationNetworkFamily w e S hτ := by
  obtain ⟨reg,measured,einstein,install⟩ := stationMeasuredSpectral c
  refine ⟨reg,measured,einstein,?_⟩
  intro τ hτ tests
  have hRadius : (reg.D.background reg.F reg.p reg.o).radius ≤ (solveEinsteinFlow c).base.radius := by
    rw [← reg.D.base]
    exact reg.D.radius.le.trans (reg.D.A.subset.trans reg.D.A.gradient.subset)
  have time := flight_frame_time_estimates (solveEinsteinFlow c) hτ reg.D.flow reg.D.lift_eq hRadius
  exact install hτ (tests.spectral (solveEinsteinFlow c).base reg.D.lift_eq hRadius hτ) time

end QG.Scalar.Measurements.Stations
