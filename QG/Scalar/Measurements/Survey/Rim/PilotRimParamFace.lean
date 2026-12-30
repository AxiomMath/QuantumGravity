import QG.Scalar.Measurements.Survey.Rim.PilotUniformRayCoefficients
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimSeedDiamond
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingSecantExtension
import QG.Scalar.Fields.Peierls.WaitChartFamily

/-! The stationary face slopes have a bounded ambient Hessian on the prior. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Geometry QG.Canonical
open QG.Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Canonical.BH.FractionSymbol (radialPoint)
open QG.Scalar.Fields QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Scalar.Laboratory.PilotGrazingNewtonMargin
open QG.Scalar.Laboratory.PilotGrazingSecantExtension (seed_smooth_on)
open QG.ScalarModel.Stations (faceSlopes)
open scoped Classical Topology ContDiff
open private rimSeed_energy_scalar from QG.Scalar.Measurements.Survey.Apparatus.PilotRimSeedBranch

set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 1800000

theorem SeedBox.pilotRimParam_face {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
    (B : SeedBox e hχ b τ center) (E : StationaryEnergy c)
    (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius) :
    let g := fun θ => faceSlopes (B.D θ).g b
    ∃ O : Set Param, IsOpen O ∧ closedBall center B.r ⊆ O ∧ ContDiffOn ℝ 2 g O ∧
      ∃ M ≥ (0:ℝ), ∀ θ ∈ closedBall center B.r, ‖fderiv ℝ (fderiv ℝ g) θ‖ ≤ M := by
  let O := B.V ∩ {θ : Param | 0 < θ.1}
  have hO : IsOpen O := B.opened.inter (isOpen_lt continuous_const continuous_fst)
  have hCover : closedBall center B.r ⊆ O := fun _ hp => ⟨B.covers hp,B.pilot_positive hp⟩
  let y (θ : Param) := energyData c (B.z θ)
  let a (θ : Param) := e.lift (y θ)
  let u (θ : Param) := 1 + (a θ).1.1 (radialPoint b)
  let n (θ : Param) := rimStationaryLapseAt (a θ) b
  let ψ (θ : Param) := rimSeedConformalAt (a θ) b
  have hSeed (θ : Param) (hθ : θ ∈ O) : Seed c χ θ (B.z θ) := by
    rw [B.label θ hθ.1]
    exact seedLabel_spec c χ θ
  have hy (θ : Param) (hθ : θ ∈ O) : inBall E.radius (y θ) := by
    have h := (rimDiamond_stationary_at_zero (B.D θ)).1
    exact ⟨h.1,h.2.trans_le hRadius⟩
  have hcoords := (seed_smooth_on c χ O (fun _ hp => hp.2)).2 2
  have hY : ContDiffOn ℝ ∞ (fun θ => coordinates 2 (y θ)) O := by
    apply hcoords.congr
    intro θ hθ
    simp only [Function.comp_apply,y,B.label θ hθ.1]
  have hGraph : ContDiffOn ℝ ∞ E.w (readingBall E) :=
    fun q hq => (E.graph_analytic q hq).contDiffAt.contDiffWithinAt
  have hw : ContDiffOn ℝ ∞ (fun θ => E.w (coordinates 2 (y θ))) O :=
    hGraph.comp hY (fun θ hθ => reading_coordinates_ball E (hy θ hθ))
  let value (i : AuxiliarySlot) := (scalarValue (radialPoint b)).comp (slot i)
  have hu : ContDiffOn ℝ ∞ u O := by
    apply (contDiffOn_const.add ((value (false,none)).contDiff.comp_contDiffOn hw)).congr
    intro θ _
    unfold u a
    rw [hLift]
    rfl
  have hn : ContDiffOn ℝ ∞ n O := by
    apply (contDiffOn_const.add ((value (true,none)).contDiff.comp_contDiffOn hw)).congr
    intro θ _
    unfold n rimStationaryLapseAt a
    rw [hLift]
    rfl
  have hPos (θ : Param) (hθ : θ ∈ O) : 0 < ψ θ ∧ 0 < u θ := by
    have h := rimDiamond_stationary_at_zero (B.D θ)
    obtain ⟨hConf,hNonneg,_,_⟩ := rimSeed_stationary_radial e.stationaryBranch hχ
      (hSeed θ hθ) h.1 h.2.1
    obtain ⟨_,hPositive,_,_⟩ := conformal_stationary_geometry h.2.1
      (rimSeed_energy_scalar (hSeed θ hθ)) hConf hNonneg
    have hb : ‖radialPoint b‖ = b := by
      simp [radialPoint,norm_smul,Real.norm_of_nonneg B.spans.1.le,axis]
    have hψ : 0 < ψ θ := by simpa only [hb] using hPositive (radialPoint b)
    have he : (a θ).1.1 (radialPoint b) = (ψ θ)^4 - 1 := by
      simpa only [hb] using hConf (radialPoint b)
    refine ⟨hψ,?_⟩
    change 0 < 1 + (a θ).1.1 (radialPoint b)
    rw [he,add_sub_cancel]
    exact pow_pos hψ _
  have hψ : ContDiffOn ℝ ∞ ψ O :=
    (hu.sqrt fun θ hθ => (hPos θ hθ).2.ne').sqrt
      (fun θ hθ => (Real.sqrt_pos.2 (hPos θ hθ).2).ne')
  have h : ContDiffOn ℝ ∞ (fun θ => faceSlopes (B.D θ).g b) O := by
    apply ((hn.div (hψ.pow 6) (fun θ hθ => pow_ne_zero _ (hPos θ hθ).1.ne')).prodMk
      (hn.mul (hψ.pow 2))).congr
    intro θ hθ
    rw [rimDiamond_faceSlopes_seed (B.D θ) hχ (hSeed θ hθ) hθ.2.le]
    have hN : 1-8*((1-n θ)*ψ θ/8)/ψ θ = n θ := by
      field_simp [(hPos θ hθ).1.ne']
      ring
    change ((1-8*((1-n θ)*ψ θ/8)/ψ θ)/ψ θ^6,
      (1-8*((1-n θ)*ψ θ/8)/ψ θ)*ψ θ^2) = _
    rw [hN,Pi.div_apply]
  have h₂ : ContDiffOn ℝ 2 (fun θ => faceSlopes (B.D θ).g b) O := h.of_le (by simp)
  have hCont := ((h₂.fderiv_of_isOpen (m := 1) hO (by decide)).fderiv_of_isOpen
    (m := 0) hO (by decide)).continuousOn
  obtain ⟨M, hM⟩ := (isCompact_closedBall center B.r).bddAbove_image (hCont.norm.mono hCover)
  exact ⟨O,hO,hCover,h₂,max 0 M,le_max_left _ _,fun θ hθ =>
    (hM ⟨θ,hθ,rfl⟩).trans (le_max_right _ _)⟩

end QG.Scalar.Measurements.Stations
