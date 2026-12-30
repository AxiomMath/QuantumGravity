import QG.Scalar.Measurements.Survey.Rim.PilotRimShellMomentum
import QG.Scalar.Measurements.Survey.Rim.PilotRimStationarySlope
import QG.Scalar.Measurements.Survey.Rim.PilotRimFreezeSeed

/-! Read the stationary coefficients of the literal seed and install the
fixed-auxiliary momentum form on the rim axis. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical QG.Canonical.Stations
open QG.Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Canonical.PilotSettings QG.Scalar.Laboratory.NativePilotAdmission
open QG.Scalar.Laboratory.PilotGrazingNewtonMargin QG.Scalar.Laboratory.PilotGrazingAmbient
open Filter Set Metric MeasureTheory Matrix
open scoped Topology

open private rimSeed_energy_scalar from QG.Scalar.Measurements.Survey.Apparatus.PilotRimSeedBranch

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2400000

/-- The actual stationary slice of the seed has zero momentum and shift,
and its conformal and lapse coefficients agree with the radial ADM
coefficients away from the spatial origin. -/
theorem SeedBox.rimShell_background {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
    (Z : SeedBox e hχ b τ center) (hτ : 0 < τ) (E : StationaryEnergy c)
    (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    {θ : Param} (hθ : θ ∈ closedBall center Z.r) :
    let y := energyData c (Z.z θ)
    let a := E.lift y
    inBall E.radius y ∧ SmoothEnergy y ∧ spatialMomentum c y a = 0 ∧ a.2.2 = 0 ∧
      ∃ ψ : Function3, (∀ x, 0 < ψ x) ∧ (∀ n : ℕ, ContDiff ℝ n ψ) ∧
        (∀ x, spatialMetric c y a x = ψ x ^ 4 • (1 : Mat3)) ∧
        ∀ x : Space3, x ≠ 0 → ψ x = (Z.A θ).ψ (0,‖x‖) ∧
          1+a.2.1 x = (Z.A θ).lapse (0,‖x‖) := by
  intro y a
  have hSeed : Seed c χ θ (Z.z θ) := by
    rw [Z.label θ (Z.covers hθ)]
    exact seedLabel_spec c χ θ
  obtain ⟨hy,hStat,hInitial⟩ := rimDiamond_stationary_at_zero (Z.D θ)
  obtain ⟨hConf,hNonneg,hMom,hShift⟩ :=
    rimSeed_stationary_radial e.stationaryBranch hχ hSeed hy hStat
  let ψ : Function3 := fun x => rimSeedConformalAt (e.lift y) ‖x‖
  obtain ⟨hMetric,hψ,hSmooth,_⟩ :=
    conformal_stationary_geometry hStat (rimSeed_energy_scalar hSeed) hConf hNonneg
  have ha : e.lift y = a := congrFun hLift y
  have hMetric' (x : Space3) : spatialMetric c y a x = ψ x ^ 4 • (1 : Mat3) := by
    rw [← ha,hMetric]
    rfl
  refine ⟨⟨hy.1,hy.2.trans_le hRadius⟩, CarrierLabels.smoothLabels c _, ?_, ?_,
    ψ,hψ,hSmooth,hMetric',?_⟩
  · rw [← ha]; exact hMom
  · rw [← ha]; exact hShift
  intro x hx
  have hRegion : (0,‖x‖) ∈ (Z.A θ).region := by
    rw [Z.pilot_region]
    exact ⟨⟨neg_lt_zero.mpr hτ,hτ⟩,mem_univ _⟩
  have he := (Z.A θ).metric 0 x hRegion (norm_pos_iff.mpr hx)
  rw [hInitial x, liftMetric, ha, hMetric', pilotRadialADM] at he
  have hBlock := congrArg spatialBlock he
  rw [Energy.spatialBlock_assemble, Energy.spatialBlock_assemble] at hBlock
  have hPow := congrArg (fun h : Mat3 => h 0 0) hBlock
  have hh₄ : ψ x ^ 4 = (Z.A θ).ψ (0,‖x‖)^4 := by simpa using hPow
  have hψ' := (Z.A θ).ψ_pos _ hRegion
  have hh := (pow_left_inj₀ (hψ x).le hψ'.le (by decide : (4 : ℕ) ≠ 0)).mp hh₄
  refine ⟨hh,?_⟩
  have hPos : (ψ x ^ 4 • (1 : Mat3)).PosDef :=
    (hMetric' x) ▸ (ha ▸ (hStat.margins x).1)
  have hN : 0 < 1+a.2.1 x := ha ▸ (hStat.margins x).2.1
  have hα := congrArg lapseOf he
  rw [Energy.lapseOf_assemble _ _ _ hPos hN,
    Energy.lapseOf_assemble _ _ _ (hBlock ▸ hPos) ((Z.A θ).lapse_pos _ hRegion)] at hα
  exact hα

/-- On the installed momentum axis the fixed-auxiliary action Hessian,
with exactly the required normalization, equals the registered
radial momentum integral. -/
theorem SeedBox.rimShell_momentumFree {c : Constants} {x : Realized c}
    {e : Canonical.Background x} (E : StationaryEnergy c)
    (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius) :
    ∃ d > (0 : ℝ), ∀ {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
      (Z : SeedBox e hχ b τ center) (_hτ : 0 < τ) {θ : Param} (_hθ : θ ∈ closedBall center Z.r),
      xNorm 6 (energyData c (Z.z θ)) < d →
      ∀ {i : Fin 6} (_hi : i ≠ 0) {K : ℝ} (_hK : 0 < K) (f : TT),
      let y₀ := coordinates 2 (energyData c (Z.z θ))
      let q := coordinates 2 (toEnergy c (pilotChosenRimAxis c i K f))
      let H := fderiv ℝ (fderiv ℝ E.A) (y₀,E.w y₀)
      H (q,0) (q,0) / (c.hbar*K) =
        ∫ x, ((Z.A θ).lapse (0,‖x‖) * (Z.A θ).ψ (0,‖x‖)^2) * pilotRimDensity (f,0) x := by
  obtain ⟨r,hr,hFree⟩ := StationaryEnergy.rimShell_momentumFree (c := c)
  obtain ⟨D,hD,hQuad⟩ := E.graph_quadratic
  let d := min (1/D) (r/2)
  refine ⟨d,lt_min (one_div_pos.mpr hD) (half_pos hr),?_⟩
  intro χ hχ b τ center Z hτ θ hθ hsize i hi K hK f y₀ q H
  let y := energyData c (Z.z θ)
  obtain ⟨hy,hs,_,_,ψ,hψ,_,hMetric,hRead⟩ := Z.rimShell_background hτ E hLift hRadius hθ
  have h₂ : xNorm 2 y < d := (lower_X (by decide : 2 ≤ 6) (hs 6)).2.trans_lt hsize
  have hp := coordinates_norm_le_xNorm hy.1
  have hball : coordinates 2 y ∈ ball (0 : Phase) E.radius := by
    rw [mem_ball,dist_zero_right]
    exact hp.trans_lt hy.2
  have hminor : D * ‖coordinates 2 y‖ ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hD).mp ((hp.trans h₂.le).trans (min_le_left _ _))
  have hW : ‖E.w (coordinates 2 y)‖ ≤ ‖coordinates 2 y‖ :=
    (hQuad _ hball).trans (by nlinarith only [hminor,norm_nonneg (coordinates 2 y)])
  have hsmall : xNorm 2 y + ‖E.w (coordinates 2 y)‖ < r := by
    have h := h₂.trans_le (min_le_right (1/D) (r/2))
    linarith only [h,hW,hp]
  have he := hFree E hy hs f ψ hsmall hψ hMetric
  let w := energyData c ((0,0),(f,0))
  let s := Real.sqrt (c.hbar*K)
  have hw : toEnergy c (pilotChosenRimAxis c i K f) = s • w := by
    simp only [pilotChosenRimAxis, hi, ite_false]
    funext k
    simp only [toEnergy,energyData,weightedAmp,Pi.smul_apply,s,w,
      smul_comm (Real.sqrt (c.hbar * ‖k‖))]
    rfl
  have hq : q = s • coordinates 2 w := by
    change coordinates 2 (toEnergy c (pilotChosenRimAxis c i K f)) = _
    rw [hw,coordinates_smul s (CarrierLabels.smoothLabels c _ 2)]
  have hpq : ((q,0) : FieldInput) = s • (coordinates 2 w,0) := by
    rw [hq,Prod.smul_mk,smul_zero]
  have hs₂ : s * s = c.hbar*K := by
    rw [← pow_two, Real.sq_sqrt (mul_nonneg c.quantum.le hK.le)]
  have heq :
      (∫ x, (1+(E.lift y).2.1 x) * ψ x ^ 2 * (∑ i, ∑ j, f.val i j x * f.val i j x)) =
      ∫ x, ((Z.A θ).lapse (0,‖x‖) * (Z.A θ).ψ (0,‖x‖)^2) * pilotRimDensity (f,0) x := by
    apply integral_congr_ae
    filter_upwards [show ∀ᵐ x : Space3 ∂volume, x ≠ 0 from
      compl_mem_ae_iff.2 (measure_singleton 0)] with x hx
    obtain ⟨hψx,hNx⟩ := hRead x hx
    change 1+(E.lift y).2.1 x = (Z.A θ).lapse (0,‖x‖) at hNx
    simp [hψx,hNx,pilotRimDensity]
  change H (coordinates 2 w,0) (coordinates 2 w,0) = _ at he
  rw [hpq]
  simp only [map_smul, _root_.smul_apply, smul_eq_mul]
  rw [← mul_assoc,hs₂,he,heq, mul_div_cancel_left₀ _ (mul_pos c.quantum hK).ne']

end QG.Scalar.Measurements.Stations
