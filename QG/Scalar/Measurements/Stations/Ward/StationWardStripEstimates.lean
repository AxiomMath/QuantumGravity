import QG.Scalar.Measurements.Stations.Ward.StationWardStripTransfer
import QG.Scalar.Measurements.NullFaces.MasterFields.StationJointBounds
import QG.Scalar.Measurements.Stations.Optics.StationRankPatch
import QG.Scalar.Measurements.Stations.Rays.StationCapEnergy
import QG.Scalar.Measurements.Stations.StationMeasuredTime

/-! Install the interior spacetime estimates on the outer cone of the registered experiment. -/

noncomputable section

open Filter Set Metric
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null ScalarModel.Shares Canonical.Null Canonical.Stations
open Boson Fields QG.Scalar.Geometry QG.Scalar.Laboratory
open private stationWardFour from QG.Scalar.Measurements.Stations.Ward.StationWardOuter

set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {τ : ℝ}

/-- First choose the physical strip on a cone of height 4b, then read
every mark on each cone of height b using its own supplied density. -/
theorem StationWardStripEstimates.ward (tests : StationWardStripEstimates e τ)
    (G : EinsteinFlow c) (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    (hSize : e.small ≤ G.size) (hRadius : e.radius ≤ G.base.radius)
    (ht : e.time ≤ G.time) {M : ℝ} (hGreen : QG.Scalar.Integration.SignedGreen G e M) (hτ : 0 < τ) :
    StationWardEstimates e τ := by
  intro χ hχ
  obtain ⟨δ,hδ,estimate⟩ := tests χ hχ
  refine ⟨δ,hδ,?_⟩
  filter_upwards [estimate,stationWardOuter hχ G hFlow hLift hSize hRadius ht hGreen hτ hδ,
    self_mem_nhdsWithin] with a ha select hapos
  intro D
  filter_upwards [stationWardFour.eventually (ha D),select D,
    stationWardFour.eventually (D.uniform (hχ := hχ) (show 0 < a from hapos)),
    self_mem_nhdsWithin] with b hb first uniform pos
  filter_upwards [hb,first,uniform] with η hη second rates
  filter_upwards [hη,second,rates] with ρ hρ outer coeff
  obtain ⟨B,hB,⟨A⟩,R,K,hK,H,hH,bound⟩ := outer
  obtain ⟨s,l,r,d,U,L,hL,price⟩ := hρ B hB A R H hH
  change StationWardStrip s l (4*b/4) r d (4*b) at U
  rw [show 4*b/4 = b by ring] at U
  have hb₀ : 0 < b := pos
  obtain ⟨Q,_,all⟩ := coeff
  have bounds := (all (4*b) ⟨le_rfl,by linarith⟩ B hB).2
  obtain ⟨N,hN,control⟩ := R.control (by positivity) 0
  obtain ⟨P,hP,transfer⟩ := U.transfer hN (le_max_left N Q) hL
  intro p Z hZ _ R₀ T hT
  refine ⟨P,hP,?_⟩
  intro θ hθ₀
  have hθ := closedBall_subset_closedBall (hZ.trans hB.symm).le hθ₀
  obtain ⟨C,test⟩ := price θ hθ
  obtain ⟨C₀⟩ := R₀.member θ hθ₀ _ (hT θ hθ₀)
  exact ⟨C₀,transfer R hθ C ((bounds θ hθ C).mono (le_max_right N Q))
    (control N le_rfl θ hθ 0 le_rfl) hK (bound θ hθ C) test R₀ hθ₀ C₀⟩

open QG.Scalar.Integration Witness QG.Approximation

set_option backward.isDefEq.respectTransparency false in
/-- Both physical windows and both spacetime prices act on the same
measured registration. Keep the whole family for the joint construction. -/
theorem stationMeasuredStrip (c : Constants) :
    ∃ reg : QG.Scalar.Measurements.Laboratory.Registration c,
      let w := reg.field
      let e := reg.D.background reg.F reg.p reg.o
      let S := reg.D.S
      MeasuredG w c.G ∧ Canonical.EinsteinLimit w e S ∧
      ∀ {τ : ℝ} (hτ : 0 < τ), StationWardStripEstimates e τ → StationTimeEstimates e τ →
        Canonical.Boundary w e S ∧ Canonical.Pilot w e S ∧ StationNetworkFamily w e S hτ := by
  obtain ⟨reg,measured,einstein,install⟩ := stationMeasuredTime c
  refine ⟨reg,measured,einstein,?_⟩
  intro τ hτ strip time
  have hRadius : (reg.D.background reg.F reg.p reg.o).radius ≤ (solveEinsteinFlow c).base.radius := by
    rw [← reg.D.base]
    exact reg.D.radius.le.trans (reg.D.A.subset.trans reg.D.A.gradient.subset)
  have hGreen : SignedGreen (solveEinsteinFlow c) (reg.D.background reg.F reg.p reg.o)
      reg.D.greenBound := reg.D.green _ rfl rfl le_rfl le_rfl le_rfl
  exact install hτ (strip.ward (solveEinsteinFlow c) reg.D.flow reg.D.lift_eq reg.D.pilot.size
    hRadius reg.D.pilot.time hGreen hτ) time

end QG.Scalar.Measurements.Stations
