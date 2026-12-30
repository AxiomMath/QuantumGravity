import QG.Scalar.Fields.Flight.Columns.FlightFrameJets
import QG.Scalar.Fields.Flight.Columns.FlightFrameOrbit
import QG.Scalar.Measurements.Survey.Rim.PilotUniformRayCoefficients
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingSecantExtension
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimSeedDiamond

/-! The spatial multiplier on the common initial Cauchy plane of the
positive prior. The radial shell formula at the physical constants
gives the unit lower bound even at the centre. -/

noncomputable section

open Set Metric Filter MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Canonical Canonical.BH.RegularFlow QG.Geometry
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient QG.Scalar.Laboratory.PilotGrazingNewtonMargin
open QG.Scalar.Laboratory.PilotGrazingSecantExtension QG.Scalar.Measurements.Stations
open private rimSeed_energy_scalar from QG.Scalar.Measurements.Survey.Apparatus.PilotRimSeedBranch

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}

/-- At time zero the coefficient is the same one in the stationary
solve, the actual initial metric and the signed radial chart. -/
theorem flight_frame_entrance (B : SeedBox e hχ b τ center) (hτ : 0 < τ)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius) :
    ∃ M ≥ (0:ℝ), ∀ θ ∈ closedBall center B.r,
      let y := energyData c (B.z θ)
      let a := e.lift y
      let f := a.1.1
      (∀ n : ℕ, ContDiff ℝ n f) ∧ Tendsto f (Bornology.cobounded Space3) (𝓝 0) ∧
      (∀ z, 1 ≤ 1 + f z) ∧
      (∀ z, spatialMetric c y a z = (1+f z) • (1:Mat3)) ∧
      (∀ z : Space3, z ≠ 0 → 1+f z = (B.A θ).ψ (0,‖z‖)^4) ∧
      ∀ (i : Axis) (l : List Axis), l.length ≤ 10 →
        let g := spatialDerivative (partialD f i) l
        (∀ z, ‖g z‖ ≤ M) ∧ MemLp g 2 volume ∧ lpNorm g 2 volume ≤ M := by
  let I := B.V ∩ {θ : Param | 0 < θ.1}
  have hI : IsOpen I := B.opened.inter (isOpen_lt continuous_const continuous_fst)
  have hKI : closedBall center B.r ⊆ I :=
    fun _ hθ => ⟨B.covers hθ,SeedBox.pilot_positive (B := B) hθ⟩
  let Y := fun θ => energyData c (seedLabel c χ θ)
  have hY := seed_smooth_on c χ I (fun _ h => h.2)
  have hBall (θ) (hθ : θ ∈ I) : inBall E.radius (Y θ) ∧ SmoothEnergy (Y θ) := by
    refine ⟨?_,hY.1 θ hθ⟩
    have hb := (rimDiamond_stationary_at_zero (B.D θ)).1
    unfold Y
    rw [← B.label θ hθ.1]
    exact ⟨hb.1,hb.2.trans_le hRadius⟩
  let F := fun θ => (E.lift (Y θ)).1.1
  have hWords (l : List Axis) : ∃ u : Param → ScalarCompletion 2, ContinuousOn u (closedBall center B.r) ∧
      ∀ θ ∈ closedBall center B.r, spatialDerivative (F θ) l =
        ⇑(scalarDerivativeBCF [] (by simp) (u θ)) := by
    obtain ⟨u,hu,he⟩ := flight_frame_orbit E hI hBall hY.2 (false,none) l
    exact ⟨u,hu.mono hKI,fun θ hθ => he θ (hKI hθ)⟩
  obtain ⟨M,hM,hJets⟩ := flight_frame_jets (isCompact_closedBall center B.r) hWords
  refine ⟨M,hM,?_⟩
  intro θ hθ y a f
  obtain ⟨_,hz,_⟩ := B.raw θ (B.covers hθ)
  obtain ⟨hy,hStat,hInit⟩ := rimDiamond_stationary_at_zero (B.D θ)
  obtain ⟨hConf,hNonneg,hMom,_⟩ := rimSeed_stationary_radial e.stationaryBranch hχ hz hy hStat
  have hp := (SeedBox.pilot_positive (B := B) hθ).le
  obtain ⟨_,_,_,_,hShell⟩ := rimStationary_seed_shells hχ hz hp hStat hConf hNonneg hMom
  let ψ := rimSeedConformalAt a
  have hFloor (r : ℝ) (hr : 0 ≤ r) : 1 ≤ ψ r := by
    rw [show ψ r = _ from (hShell r hr).1]
    apply le_add_of_nonneg_right
    refine setIntegral_nonneg measurableSet_Ioi fun s _ => ?_
    refine mul_nonneg (rimShellKernel_nonneg_le r s).1 (div_nonneg ?_ ?_)
    · exact mul_nonneg hp (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    · exact pow_nonneg (show 0 ≤ ψ s from Real.sqrt_nonneg _) _
  have hPow (z : Space3) : 1 + f z = ψ ‖z‖ ^ 4 := by
    rw [show f z = ψ ‖z‖ ^ 4 - 1 from hConf z]
    ring
  have hMetric (z) : spatialMetric c y a z = (1+f z) • (1:Mat3) := by
    rw [hPow]
    exact congrFun (Energy.spatialMetric_conformal_of_scalarOnly (c := c)
      (rimSeed_energy_scalar hz) hConf) z
  have hReg := hStat.regular f (auxiliarySlot_mem a (false,none))
  refine ⟨hReg.1,hReg.2.1,fun z => (hPow z).symm ▸ one_le_pow₀ (hFloor _ (norm_nonneg z)),
    hMetric,?_,?_⟩
  · intro z hz
    have hRegion : (0,‖z‖) ∈ (B.A θ).region := by
      rw [B.pilot_region]
      exact ⟨⟨neg_lt_zero.mpr hτ,hτ⟩,mem_univ _⟩
    have he := (B.A θ).metric 0 z hRegion (norm_pos_iff.mpr hz)
    rw [hInit z,liftMetric,pilotRadialADM] at he
    have he' := congrArg spatialBlock he
    rw [Energy.spatialBlock_assemble,Energy.spatialBlock_assemble] at he'
    have he'' := (hMetric z).symm.trans he'
    simpa using congrArg (fun H : Mat3 => H 0 0) he''
  · have he : f = F θ := by
      dsimp only [f,F,a,y,Y]
      rw [B.label θ (B.covers hθ),hLift]
    rw [he]
    exact hJets θ hθ

end QG.Scalar.Fields
