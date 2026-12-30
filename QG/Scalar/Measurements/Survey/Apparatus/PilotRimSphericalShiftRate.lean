import QG.Scalar.Measurements.Survey.Apparatus.PilotRimDiamondShiftRate
import QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

/-! The physical shift-rate equation with its literal stationary source
and lapse read throughout the positive equatorial slice. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory.PilotGrazingNewtonMargin

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical NativePilotAdmission
open QG.Canonical.BH.FractionSymbol
open private diamond_regular_date from QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart
open private singletonPsi singletonConformal singletonLapse singleton_margins
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube
open private norm_radialPoint_of_nonneg from QG.Scalar.Measurements.Survey.Apparatus.PilotRimLapseShell
open private rimSlice_hasDerivAt from QG.Scalar.Measurements.Survey.Apparatus.PilotRimShiftRate

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b : ℝ} {z : Label} {D : Canonical.Null.Diamond e b z}
  {χ : Test} {p : Param}

private theorem rimDiamond_equator_lift (D : Canonical.Null.Diamond e b z)
    (h0 : (0 : ℝ) ∈ D.slab) :
    e.lift (Canonical.segment e [(z,0)] 0 0) = e.lift (energyData c z) := by
  let y := energyData c z
  obtain ⟨d,hd,hy,hSize,hT⟩ := diamond_regular_date h0
  have hStart : Canonical.restart e [(z,0)] 0 = y := by
    simp [Canonical.restart,Canonical.follow,y]
  rw [hStart] at hy hSize
  have hFlow := (e.evolution y d hy hSize hd).1
  obtain ⟨hBall,hSmooth,_⟩ := hFlow.2 0 (abs_le.mp hT)
  have hBall₀ := (RegularSlices.inBall_congr hFlow.1).mp hBall
  rw [Canonical.segment,hStart]
  exact e.liftDescends _ _ hBall hBall₀ hSmooth hy hFlow.1

/-- The positive fourth root and lapse on the spherical ADM tube use
the original stationary lift, including at the centre. -/
theorem rimSpherical_equator_fields (S : FacePastSphericalFields D)
    (hχ : Completion χ) (hz : Seed c χ p z) (hp : 0 ≤ p.1) {r : ℝ} (hr : 0 ≤ r) :
    let A := facePast_sphericalADM S
    let a := e.lift (energyData c z)
    A.ψ (0,r) = rimSeedConformalAt a r ∧ A.lapse (0,r) = rimStationaryLapseAt a r := by
  intro A a
  have h0 : (0 : ℝ) ∈ D.slab :=
    D.regular.2.1 ⟨D.regular.2.2.1.le,D.regular.2.2.2.1.le⟩
  have hAt : ((0,r) : Param) ∈ D.slab ×ˢ univ := ⟨h0,mem_univ _⟩
  have hLift := rimDiamond_equator_lift D h0
  obtain ⟨hy,hStat,_⟩ := rimDiamond_stationary_at_zero D
  obtain ⟨hConf,hNonneg,hMom,_⟩ := rimSeed_stationary_radial e.stationaryBranch hχ hz hy hStat
  obtain ⟨hLapse,_,_,_,_⟩ := rimStationary_seed_shells hχ hz hp hStat hConf hNonneg hMom
  have hRadius := norm_radialPoint_of_nonneg hr
  have hPower : (A.ψ (0,r))^4 = singletonConformal e z (0,r) :=
    Real.rpow_inv_natCast_pow (n := 4) (singleton_margins S (0,r) hAt).1.le (by decide)
  have hPowStationary : singletonConformal e z (0,r) = (rimSeedConformalAt a r)^4 := by
    change 1 + (e.lift (Canonical.segment e [(z,0)] 0 0)).1.1 (radialPoint r) = _
    rw [hLift,hConf,hRadius]
    ring
  have hψ : 0 ≤ rimSeedConformalAt a r := by
    simpa only [hRadius] using hNonneg (radialPoint r)
  refine ⟨(pow_left_inj₀ (A.ψ_pos _ hAt).le hψ (by decide : (4 : ℕ) ≠ 0)).mp
    (hPower.trans hPowStationary),?_⟩
  change 1 + (e.lift (Canonical.segment e [(z,0)] 0 0)).2.1 (radialPoint r) = _
  rw [hLift,hLapse,hRadius]

/-- The source in the global radial strain equation is exactly the
stationary geometric source from the compact Newton expansion. The
same identity gives the physical lapse and conformal prefactor. -/
theorem rimSpherical_shiftRate_stationary (S : FacePastSphericalFields D)
    (hχ : Completion χ) (hz : Seed c χ p z) (hp : 0 ≤ p.1) {r : ℝ} (hr : 0 < r) :
    let A := facePast_sphericalADM S
    let a := e.lift (energyData c z)
    let ψ := rimSeedConformalAt a
    let n := rimStationaryLapseAt a
    let U (s : ℝ) := deriv (fun t => A.shift (t,s)) 0
    deriv U r - U r / r = -(n r / ψ r ^ 4) *
      rimTraceFreeSpatialSource (fun y => ψ ‖y‖) (fun y => n ‖y‖) (radialPoint r) := by
  intro A a ψ n U
  have hAt : (0,r) ∈ A.region :=
    ⟨D.regular.2.1 ⟨D.regular.2.2.1.le,D.regular.2.2.2.1.le⟩,mem_univ _⟩
  have hRate := rimSeed_diamond_shiftRate_strain hz A hr hAt
  dsimp only at hRate
  obtain ⟨hψ,hn⟩ := rimSpherical_equator_fields S hχ hz hp hr.le
  have hΨ : (fun y : Space3 => A.ψ (0,‖y‖)) = fun y => ψ ‖y‖ :=
    funext fun y => (rimSpherical_equator_fields S hχ hz hp (norm_nonneg y)).1
  have hN : (fun y : Space3 => A.lapse (0,‖y‖)) = fun y => n ‖y‖ :=
    funext fun y => (rimSpherical_equator_fields S hχ hz hp (norm_nonneg y)).2
  rwa [show A.ψ (0,r) = ψ r from hψ, show A.lapse (0,r) = n r from hn,hΨ,hN] at hRate

/-- The shift-rate profile is differentiable in radius throughout the
equator of the original tube. This supplies the ordinary derivative
used by integration from the spatial end. -/
theorem rimSpherical_shiftRate_differentiable (S : FacePastSphericalFields D) (r : ℝ) :
    DifferentiableAt ℝ (fun s => deriv (fun t => (facePast_sphericalADM S).shift (t,s)) 0) r := by
  let A := facePast_sphericalADM S
  have h0 : (0 : ℝ) ∈ D.slab :=
    D.regular.2.1 ⟨D.regular.2.2.1.le,D.regular.2.2.2.1.le⟩
  have hAt (s : ℝ) : (0,s) ∈ A.region := ⟨h0,mem_univ _⟩
  have hs (s : ℝ) := A.shift_smooth.contDiffAt (A.open_region.mem_nhds (hAt s))
  have hEq (s : ℝ) : deriv (fun t => A.shift (t,s)) 0 = fderiv ℝ A.shift (0,s) (1,0) :=
    (rimSlice_hasDerivAt ((hs s).differentiableAt two_ne_zero)).1.deriv
  change DifferentiableAt ℝ (fun s => deriv (fun t => A.shift (t,s)) 0) r
  simp_rw [hEq]
  have hD := ((hs r).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hEval := (ContinuousLinearMap.apply ℝ ℝ ((1,0) : Param)).differentiableAt.comp (0,r) hD
  exact hEval.comp r ((differentiableAt_const (0 : ℝ)).prodMk differentiableAt_id)

end QG.Scalar.Laboratory.PilotGrazingNewtonMargin
