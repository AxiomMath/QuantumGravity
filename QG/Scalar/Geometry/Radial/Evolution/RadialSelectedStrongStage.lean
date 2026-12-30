import QG.Scalar.Geometry.MassVariation.MassRayScalarStrongBall
import QG.Scalar.Geometry.Radial.Mesh.RadialFittedGraphContinuity

/-! Install the scalar strong comparison on the actual inverse-dilated
native stage. The selected auxiliary increment is constructed from the
free input on the same chart. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Boson QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow
open QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (Schedule units)

open private rotated_conformal_slot from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryRotation
open private dilatedEnergy_scalarOnly from QG.Scalar.Geometry.Radial.Evolution.RadialPhaseSixStagePlacement

set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- A small order-six scalar free increment puts the original selected
solve in any prescribed strong entrance ball. -/
theorem continuation_selected_scalar_phaseSix_lift
    (A : Canonical.BH.Continuation g J) (t : ℝ)
    {d : ℝ} (hd : 0 < d) {B : ℕ → ℝ}
    (chart : Canonical.BH.onBranch (A.y t) (A.a t) 6 d B (A.solve t))
    {e : ℝ} (he : 0 < e) :
    ∃ r > (0 : ℝ), r ≤ d ∧ ∀ (Y : Amp), SmoothEnergy Y → ScalarOnly Y →
      xNorm 6 (Y-A.y t) < r →
      ∃ v : AuxiliarySlot → ScalarCompletion 6,
        let p := coordinates 6 Y-coordinates 6 (A.y t)
        (p,v) ∈ ball (0 : StrongPhaseSixParameter) e ∧
          phaseSixAuxiliary (A.a t) (p,v) = A.solve t Y := by
  obtain ⟨r₀,hr₀,L,Z,hZ₀,_,hZl,hEq⟩ := continuation_selected_scalar_strong_ball A t 1 hd chart
  let r := min r₀ (min d (e/((L : ℝ)+1)))
  have hDen : 0 < (L : ℝ)+1 := by positivity
  have hr : 0 < r := lt_min hr₀ (lt_min hd (div_pos he hDen))
  refine ⟨r,hr,(min_le_right _ _).trans (min_le_left _ _),?_⟩
  intro Y hY hScalar hNear
  let p := coordinates 6 Y-coordinates 6 (A.y t)
  have hp : ‖p‖ < r := by
    rw [show p = coordinates 6 (Y-A.y t) from (coordinates_sub (hY 6) ((A.lift t).2.1 6)).symm]
    exact (coordinates_norm_le_xNorm (x_sub (hY 6) ((A.lift t).2.1 6))).trans_lt hNear
  have hpr : p ∈ ball (0 : Phase) r₀ := by
    rw [mem_ball,dist_zero_right]
    exact hp.trans_le (min_le_left _ _)
  have hL := hZl.dist_le_mul p hpr 0 (mem_ball_self hr₀)
  rw [hZ₀,dist_zero_right,dist_zero_right] at hL
  refine ⟨Z p,?_ ,hEq Y hY hScalar (hNear.trans_le (min_le_left _ _))⟩
  have hb : ‖p‖ * ((L : ℝ)+1) < e :=
    (lt_div_iff₀ hDen).mp (hp.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  rw [mem_ball, dist_zero_right,Prod.norm_def,max_lt_iff]
  exact ⟨by nlinarith [L.coe_nonneg,norm_nonneg p],by nlinarith [norm_nonneg p]⟩

/-- The selected scalar strong ball supplies the exact graph
representative throughout a placed native stage. One Fourier L² width
works over all spatial translations and the whole native ratio interval.
The remaining aperture and bandwidth prices refer to the given stage. -/
theorem continuation_transported_stage_radialSolve_of_scalar_ball
    (A : Canonical.BH.Continuation g J) (t : ℝ)
    {d : ℝ} (hd : 0 < d) {B : ℕ → ℝ}
    (chart : Canonical.BH.onBranch (A.y t) (A.a t) 6 d B (A.solve t)) :
    ∃ r > (0 : ℝ), r ≤ d ∧ ∀ {s : Schedule} {j : ℕ} (S : Stage s j),
      (∀ L ∈ Icc (1 / 4 : ℝ) 4,
        4 * S.edge ≤ probePower S.probe (L • dilate L (toAmp units (A.y t)))) →
      2 / s.band j * (2 * 4 ^ (7 : ℕ) * xNorm 7 (A.y t)) < r / (2 * 4 ^ (6 : ℕ)) →
      ∃ ρ > (0 : ℝ), ∀ L ∈ Icc (1 / 4 : ℝ) 4, ∀ (z : Amp) (a : Space3), Amplitude z →
        lpNorm (fun k => z k sc - DS.translate a (L • dilate L (toAmp units (A.y t))) k sc) 2 volume < ρ →
        let q := S.radialData z
        let u := toEnergy units q
        let b := dilatedSolve L (A.solve t) u
        regularSolve q b (radialFourthRoot b) := by
  obtain ⟨_,_,C,hC⟩ := A.stationary {t} isCompact_singleton 6
  have hInv := (hC t (mem_singleton t)).2.2.1
  obtain ⟨e,he,hRadial⟩ := continuationCentre_phaseSix_radial_scalar_slots A t hInv
  obtain ⟨r,hr,hrd,hLift⟩ := continuation_selected_scalar_phaseSix_lift A t hd chart he
  refine ⟨r,hr,hrd,fun {s} {j} S hp hband => ?_⟩
  have hChart : Canonical.BH.onBranch (A.y t) (A.a t) 6 r B (A.solve t) :=
    ⟨chart.1,fun Y hY hNear => chart.2 Y hY (hNear.trans_le hrd)⟩
  obtain ⟨ρ,hρ,hOverlap⟩ := continuation_native_radialData_overlap A t S 6 hp hband
  obtain ⟨ρ',hρ',hPlace⟩ := continuation_transported_stage_radialSolve A t S hChart hp hband
  refine ⟨min ρ ρ',lt_min hρ hρ',fun L hL z a hz hnear => ?_⟩
  let q := S.radialData z
  let u := toEnergy units q
  let y := dilatedEnergy L⁻¹ u
  let b := dilatedSolve L (A.solve t) u
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) hL.1
  have hLinv : 0 < L⁻¹ := inv_pos.mpr hLpos
  obtain ⟨hu,hApprox⟩ := hOverlap L hL z a hz (hnear.trans_le (min_le_left _ _))
  obtain ⟨hy,hNear⟩ := continuation_inverse_dilated_overlap A t hL hu hApprox
  have hScalar : ScalarOnly y := dilatedEnergy_scalarOnly hLinv.ne' (scalarOnly_spherical_energy _)
  obtain ⟨v,hBall,hRep⟩ := hLift y hy hScalar hNear
  have hStat : Energy.Stationary units y 0 (A.solve t y) := (hChart.2 _ hy hNear).1
  have hPos (U : Space3 ≃ₗᵢ[ℝ] Space3) (x : Space3) :
      position y sc (U x) = position y sc x := by
    simp only [y,dilatedEnergy_position hLinv,← map_smul]
    exact (radial_scalar_fields (spherical_is_radial _) U (L⁻¹⁻¹ • x)).1
  have hVel (U : Space3 ≃ₗᵢ[ℝ] Space3) (x : Space3) :
      velocity y sc (U x) = velocity y sc x := by
    simp only [y,dilatedEnergy_velocity hLinv,← map_smul]
    exact congrArg (L⁻¹⁻¹ * ·) (radial_scalar_fields (spherical_is_radial _) U (L⁻¹⁻¹ • x)).2
  have hCoord : coordinates 6 (A.y t)+(coordinates 6 y-coordinates 6 (A.y t)) =
      coordinates 6 y := by abel
  have hSpheres := hRadial hBall hy hScalar hCoord hRep hStat hPos hVel
  refine (hPlace L hL z a hz (hnear.trans_le (min_le_right _ _))).2 (fun U _ => ?_)
  funext x
  rw [rotated_conformal_slot]
  change (A.solve t y).1.1 (L⁻¹ • U.symm x) = (A.solve t y).1.1 (L⁻¹ • x)
  exact (hSpheres _ _ (by rw [norm_smul,norm_smul,U.symm.norm_map])).1

end QG.Scalar.Geometry.Dirichlet
