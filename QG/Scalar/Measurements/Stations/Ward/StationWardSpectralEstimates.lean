import QG.Scalar.Measurements.Stations.Ward.StationWardResponse
import QG.Scalar.Measurements.Stations.Ward.StationWardSpectralStrip
import QG.Scalar.Measurements.Stations.Ward.StationWardStripEstimates

/-! Physical single-input estimates on the outer chart suffice for the
two measured stations. All summations and the signed comparison are internal. -/

noncomputable section

open Filter Set Metric
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null ScalarModel.Shares Canonical.Null Canonical.Stations
open Boson Fields QG.Scalar.Geometry QG.Scalar.Laboratory
open private stationWardFour from QG.Scalar.Measurements.Stations.Ward.StationWardOuter
open private enlargeCap from QG.Scalar.Measurements.Stations.Optics.StationOpticalSelection

set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {τ : ℝ}

/-- One window per outer box. The two quadratures and both signs are
read on the same frame and marked Green cone. -/
def StationWardSpectralEstimates (e : Canonical.Background x) (τ : ℝ) : Prop :=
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
        (F : Tangent) (K : StationWardColumns),
        StationWaveFrame b A F ∧ StationWaveFrame b A (tangentInv F) ∧
        C.WardSignals T ψ F K ∧ StationWardPhysical F K ∧ StationWardExclusion Q A K ∧
        C.WardLow ψ m A

/-- The original diamond supplies the compact currents. The enlarged
chart reads every mark before the smaller equatorial tests are fixed. -/
theorem StationWardSpectralEstimates.ward (tests : StationWardSpectralEstimates e τ)
    (G : EinsteinFlow c) (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    (hSize : e.small ≤ G.size) (hRadius : e.radius ≤ G.base.radius)
    (ht : e.time ≤ G.time) {M : ℝ} (hGreen : QG.Scalar.Integration.SignedGreen G e M) (hτ : 0 < τ) :
    StationWardEstimates e τ := by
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
  filter_upwards [estimate,stationWardOuter hχ G hFlow hLift hSize hRadius ht hGreen hτ hcap,
    self_mem_nhdsWithin] with a ha select hapos
  intro D
  filter_upwards [stationWardFour.eventually (ha D),select D,
    stationWardFour.eventually (D.uniform (hχ := hχ) (show 0 < a from hapos)),
    self_mem_nhdsWithin] with b hb first uniform pos
  filter_upwards [hb,first,uniform] with η hη second rates
  filter_upwards [hη,second,rates] with ρ hρ outer coeff
  obtain ⟨B,hB,⟨box⟩,R,L,hL,H,hH,bound⟩ := outer
  obtain ⟨s,l,r,d,T,h,U,hl,hT,hh,ψ,cut,one,Q,hQ,A,hA,m,price⟩ :=
    hρ B hB (enlargeCap box (min_le_left ..)) R H hH
  change StationWardStrip s l (4*b/4) r d (4*b) at U
  rw [show 4*b/4 = b by ring] at U
  have ht₀ := U.geometry.1.trans_le hl
  have hb₀ : 0 < b := pos
  have wide : StationWaveWindow 0 T (4*b) ψ :=
    ⟨cut.smooth,cut.compact,cut.bound,fun q hq =>
      let ⟨ha,hl,hr⟩ := cut.support q hq
      ⟨ha,hl,hr.trans hh⟩⟩
  obtain ⟨J,_,all⟩ := coeff
  have bounds := (all (4*b) ⟨le_rfl,by linarith⟩ B hB).2
  obtain ⟨N,hN,control⟩ := R.control (by positivity) 0
  obtain ⟨V,hV,response⟩ := stationWardResponse ht₀ hT hh cut hN (le_max_left N J)
  obtain ⟨W,hW,spectral⟩ := U.spectral c hl (hT.trans hh) wide one hQ hA hV m
  obtain ⟨P,hP,transfer⟩ := U.transfer hN (le_max_left N J) hW
  intro p Z hZ _ R₀ T₀ hT₀
  refine ⟨P,hP,?_⟩
  intro θ hθ₀
  have hθ := closedBall_subset_closedBall (hZ.trans hB.symm).le hθ₀
  obtain ⟨C,F,K,forward,inverse,sig,physical,off,low⟩ := price θ hθ
  have co := (bounds θ hθ C).mono (le_max_right N J)
  have ctl := control N le_rfl θ hθ 0 le_rfl
  have canon : C.CanonicalBound L := bound θ hθ C
  have signed := response R hθ C co ctl hL canon G.base hLift hRadius hSmall hTime
    box (hH θ hθ) sig physical
  have strip := spectral C F K forward inverse sig off signed low
  obtain ⟨C₀⟩ := R₀.member θ hθ₀ _ (hT₀ θ hθ₀)
  exact ⟨C₀,transfer R hθ C co ctl hL canon strip R₀ hθ₀ C₀⟩

open QG.Scalar.Integration Witness QG.Approximation

set_option backward.isDefEq.respectTransparency false in
theorem stationMeasuredSpectral (c : Constants) :
    ∃ reg : QG.Scalar.Measurements.Laboratory.Registration c,
      let w := reg.field
      let e := reg.D.background reg.F reg.p reg.o
      let S := reg.D.S
      MeasuredG w c.G ∧ Canonical.EinsteinLimit w e S ∧
      ∀ {τ : ℝ} (hτ : 0 < τ), StationWardSpectralEstimates e τ → StationTimeEstimates e τ →
        Canonical.Boundary w e S ∧ Canonical.Pilot w e S ∧ StationNetworkFamily w e S hτ := by
  obtain ⟨reg,measured,einstein,install⟩ := stationMeasuredTime c
  refine ⟨reg,measured,einstein,?_⟩
  intro τ hτ ward time
  have hRadius : (reg.D.background reg.F reg.p reg.o).radius ≤ (solveEinsteinFlow c).base.radius := by
    rw [← reg.D.base]
    exact reg.D.radius.le.trans (reg.D.A.subset.trans reg.D.A.gradient.subset)
  have hGreen : SignedGreen (solveEinsteinFlow c) (reg.D.background reg.F reg.p reg.o)
      reg.D.greenBound := reg.D.green _ rfl rfl le_rfl le_rfl le_rfl
  exact install hτ (ward.ward (solveEinsteinFlow c) reg.D.flow reg.D.lift_eq reg.D.pilot.size
    hRadius reg.D.pilot.time hGreen hτ) time

end QG.Scalar.Measurements.Stations
