import QG.Scalar.Geometry.Radial.Evolution.RadialADMDilation
import QG.Scalar.Geometry.Radial.Evolution.RadialADMStrongRegularity
import QG.Scalar.Geometry.Radial.Evolution.RadialRepresentation

/-! The ADM integral on a transported selected scalar family comes from
its inverse-dilated strong graph. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped Topology ContDiff

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open QG.Canonical.BH.RegularFlow (Phase coordinates)
open QG.Canonical.BH.FractionSymbol (regularSolve radialScalar)

open private smoothEnergy_congr from QG.Scalar.Geometry.Flow.FlowSelection
open private regularSolve_of_scalar_fields from QG.Scalar.Geometry.Radial.Evolution.RadialSolve
open private conformal_momentum_limit_of_derivative_end from QG.Scalar.Geometry.Radial.Evolution.RadialContinuation

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem inverse_dilated_regularSolve {q : Amp} {L : ℝ} (hL : 0 < L)
    {ψ : ℝ → ℝ} {b : Aux} (hRad : radialScalar q)
    (hSol : regularSolve q (dilatedAux L b) ψ)
    (hy : SmoothEnergy (dilatedEnergy L⁻¹ (toEnergy units q)))
    (hScalar : ScalarOnly (dilatedEnergy L⁻¹ (toEnergy units q)))
    (hStat : Energy.Stationary units (dilatedEnergy L⁻¹ (toEnergy units q)) 0 b)
    (hEnd : ∀ i j : Axis, Tendsto (partialD (b.1.2 i) j)
      (Bornology.cobounded Space3) (𝓝 0)) :
    regularSolve (toAmp units (dilatedEnergy L⁻¹ (toEnergy units q))) b (fun r => ψ (L * r)) := by
  let y := dilatedEnergy L⁻¹ (toEnergy units q)
  let v := toEnergy units (toAmp units y)
  let F (r : ℝ) := ψ (L * r)
  have hEq : v =ᵐ[volume] y := energy_amp_ae y
  have hv : SmoothEnergy v := (smoothEnergy_congr hEq).mpr hy
  have hS : ScalarOnly v := by
    filter_upwards [hEq,hScalar] with k hk hsk
    exact hk.symm ▸ hsk
  have hSt : Energy.Stationary units v 0 b := stationary_congr hEq.symm hStat
  have hnorm (x : Space3) : ‖L • x‖ = L * ‖x‖ := by rw [norm_smul,Real.norm_of_nonneg hL.le]
  have hc (x : Space3) : b.1.1 x = F ‖x‖ ^ 4 - 1 := by
    have h := (hSol.2.2.1 (L • x)).2.1
    change b.1.1 (L⁻¹ • L • x) = _ at h
    simpa only [smul_smul,inv_mul_cancel₀ hL.ne',one_smul,hnorm,F] using h
  have hNon (x : Space3) : 0 ≤ F ‖x‖ := by
    rw [show F ‖x‖ = ψ ‖L • x‖ from congrArg ψ (hnorm x).symm]
    exact (hSol.2.2.1 (L • x)).1.le
  obtain ⟨hφ,hπ⟩ := RegularSlices.fields_congr hEq
  apply regularSolve_of_scalar_fields hv hSt hS hc hNon
  · intro U x
    rw [hφ]
    simp only [y,dilatedEnergy_position (inv_pos.mpr hL),← map_smul]
    exact (radial_scalar_fields hRad U (L⁻¹⁻¹ • x)).1
  · intro U x
    rw [hπ]
    simp only [y,dilatedEnergy_velocity (inv_pos.mpr hL),← map_smul]
    exact congrArg (L⁻¹⁻¹ * ·) (radial_scalar_fields hRad U (L⁻¹⁻¹ • x)).2
  · exact conformal_momentum_limit_of_derivative_end hSt hS hc hNon hEnd

/-- One fixed-date scalar entrance width gives smooth ADM mass along
every parameter family on the original transported chart. The width is
independent of the plane and of its positive dilation parameters. -/
theorem continuation_selected_native_ADM_plane (A : Canonical.BH.Continuation g J) (t : ℝ) (n : ℕ)
    {d : ℝ} (hd : 0 < d) {B : ℕ → ℝ}
    (chart : Canonical.BH.onBranch (A.y t) (A.a t) 6 d B (A.solve t)) :
    ∃ r > (0 : ℝ), ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {I : Set X} (q : X → Amp) (L : X → ℝ) (ψ : X → ℝ → ℝ),
      ContDiffOn ℝ n L I → (∀ z ∈ I, 0 < L z) →
      (∀ z ∈ I, radialScalar (q z) ∧ regularSolve (q z)
        (dilatedSolve (L z) (A.solve t) (toEnergy units (q z))) (ψ z)) →
      let Y (z : X) := dilatedEnergy (L z)⁻¹ (toEnergy units (q z))
      (∀ z ∈ I, SmoothEnergy (Y z) ∧ ScalarOnly (Y z) ∧ xNorm 6 (Y z - A.y t) < r) →
      ContDiffOn ℝ n (fun z => coordinates 6 (Y z)) I →
      ContDiffOn ℝ n (fun z => Canonical.BH.FractionSymbol.mass (ψ z)) I := by
  obtain ⟨e,he,M,hM,hMEq⟩ := continuation_radialADM_smooth_extension A t n
  obtain ⟨r₀,hr₀,K,Z,hZ₀,hZ,hLip,hRep⟩ := continuation_selected_scalar_strong_ball A t n hd chart
  let r := min r₀ (min d (e / ((K : ℝ) + 1)))
  have hDen : 0 < (K : ℝ) + 1 := by positivity
  refine ⟨r,lt_min hr₀ (lt_min hd (div_pos he hDen)),?_⟩
  intro X _ _ I q L ψ hLc hL hSol Y hY hCoord
  let p (z : X) := coordinates 6 (Y z) - coordinates 6 (A.y t)
  let U (z : X) : StrongPhaseSixParameter := (p z,Z (p z))
  have hpNear (z : X) (hz : z ∈ I) : ‖p z‖ < r := by
    rw [show p z = coordinates 6 (Y z - A.y t) from
      (coordinates_sub ((hY z hz).1 6) ((A.lift t).2.1 6)).symm]
    exact (coordinates_norm_le_xNorm (x_sub ((hY z hz).1 6) ((A.lift t).2.1 6))).trans_lt
      (hY z hz).2.2
  have hpMap : MapsTo p I (ball 0 r₀) := fun z hz => by
    rw [mem_ball,dist_zero_right]
    exact (hpNear z hz).trans_le (min_le_left _ _)
  have hpc : ContDiffOn ℝ n p I := hCoord.sub contDiffOn_const
  have hUc : ContDiffOn ℝ n U I := hpc.prodMk (hZ.comp hpc hpMap)
  apply (hLc.mul (hM.comp_contDiffOn hUc)).congr
  intro z hz
  obtain ⟨hy,hScalar,hNear⟩ := hY z hz
  have hNearD := hNear.trans_le ((min_le_right _ _).trans (min_le_left _ _) : r ≤ d)
  have hAux : phaseSixAuxiliary (A.a t) (U z) = A.solve t (Y z) :=
    hRep _ hy hScalar (hNear.trans_le (min_le_left _ _))
  have hU : U z ∈ ball (0 : StrongPhaseSixParameter) e := by
    have hLip' := hLip.dist_le_mul (p z) (hpMap hz) 0 (mem_ball_self hr₀)
    rw [hZ₀,dist_zero_right,dist_zero_right] at hLip'
    have hPrice : ‖p z‖ * ((K : ℝ) + 1) < e :=
      (lt_div_iff₀ hDen).mp ((hpNear z hz).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    rw [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff]
    exact ⟨by nlinarith [K.coe_nonneg,norm_nonneg (p z)], by nlinarith [norm_nonneg (p z)]⟩
  let Q := toAmp units (Y z)
  let Φ (r : ℝ) := ψ z (L z * r)
  have hBack := inverse_dilated_regularSolve (hL z hz) (hSol z hz).1 (hSol z hz).2
    hy hScalar (chart.2 _ hy hNearD).1
    (fun i j => onBranch_partialD_tendsto_cobounded chart hy hNearD (false,some i) j)
  have hSol' : regularSolve Q (phaseSixAuxiliary (A.a t) (U z)) Φ := by
    rw [hAux]
    exact hBack
  have hQ : toEnergy units Q =ᵐ[volume] Y z := energy_amp_ae _
  have hS : ScalarOnly (toEnergy units Q) := by
    filter_upwards [hQ,hScalar] with k hk hsk
    exact hk.symm ▸ hsk
  have hInput : coordinates 6 (A.y t) + (U z).1 = coordinates 6 (toEnergy units Q) := by
    change coordinates 6 (A.y t) + (coordinates 6 (Y z) - coordinates 6 (A.y t)) = _
    rw [show coordinates 6 (A.y t) + (coordinates 6 (Y z) - coordinates 6 (A.y t)) =
      coordinates 6 (Y z) by abel]
    exact SmallBranch.coordinates_congr (hy 6) (hSol'.1 6) hQ.symm
  change _ = L z * M (U z)
  rw [hMEq _ hU Q Φ hInput hS hSol']
  have hScale := radialADM_dilation (inv_pos.mpr (hL z hz)) (ψ z)
  rw [inv_inv] at hScale
  change _ = L z * Canonical.BH.FractionSymbol.mass Φ
  rw [hScale, ← mul_assoc, mul_inv_cancel₀ (hL z hz).ne',one_mul]

end QG.Scalar.Geometry.Dirichlet
