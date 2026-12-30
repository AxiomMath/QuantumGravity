import QG.Scalar.Scattering.UpperClock.Energy.FittedStationaryRotationDensity
import QG.Scalar.Scattering.UpperClock.Energy.FittedStationaryRotationFourier
import QG.Geometry.Constraints.Covariance
import QG.Scalar.Geometry.Dirichlet.TranslationLaw

/-! Small-ball rotation invariance of the selected Einstein stationary energy. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering.FittedStationaryRotation
open ScalarModel Boson QG.Geometry QG.Scalar.Binding QG.Scalar.Records QG.Scalar.Geometry
open Canonical.BH.RegularFlow QG.Scalar.Geometry.Dirichlet
open BindingInternalRotation (spatial)
open private energyData_ray_chart energyData_ray_ball from QG.Scalar.Geometry.Normalization.LabelHessian
open private xNorm_congr from QG.Scalar.Geometry.Spacetime.Restart

private theorem rotated_ball (g : VacancySO3) {r : ℝ} {y : Amp} (hy : inBall r y) :
    inBall r (transformAmp (physicalRotationLorentz g) y) :=
  ⟨rotated_X g hy.1, (rotated_xNorm g hy.1).trans_lt hy.2⟩

private theorem coordinates_mem_ball {r : ℝ} {y : Amp} (hy : inBall r y) :
    coordinates 2 y ∈ Metric.ball (0 : Phase) r := by
  rw [Metric.mem_ball, dist_zero_right]
  exact (coordinates_norm_le_xNorm hy.1).trans_lt hy.2

private theorem stationary_ray_analytic {c : Constants} (B : StationaryEnergy c)
    {y : Amp} (hy : inBall B.radius y) :
    AnalyticOnNhd ℝ (fun t : ℝ => B.E (t • y)) (Set.Icc (0 : ℝ) 1) := by
  intro t ht
  have hty : inBall B.radius (t • y) := ⟨x_smul t hy.1, by
    rw [xNorm_smul t hy.1, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (xNorm_nonneg _ _) ht.2).trans_lt hy.2⟩
  have hcoord : AnalyticAt ℝ (fun s : ℝ => coordinates 2 (s • y)) t := by
    simp only [coordinates_smul _ hy.1]
    exact analyticAt_id.smul analyticAt_const
  exact (B.energy_analytic _ (coordinates_mem_ball hty)).comp
    (f := fun s : ℝ => coordinates 2 (s • y)) hcoord

private theorem stationaryEnergy_rotate_label (c : Constants) (g : VacancySO3) (z : Label)
    (hy : inBall (einsteinStationary c).radius (energyData c z)) :
    (einsteinStationary c).E (transformAmp (physicalRotationLorentz g) (energyData c z)) =
      (einsteinStationary c).E (energyData c z) := by
  let T := axisRotation (spatial g)
  let B := einsteinStationary c
  have hrot := energyData_rotate c g z
  have hw : inBall B.radius (energyData c (T.act z)) := by
    refine ⟨Canonical.CarrierLabels.smoothLabels c (T.act z) 2, ?_⟩
    exact (xNorm_congr hrot).trans_lt (rotated_ball g hy).2
  have hlocal : (fun t : ℝ => B.E (t • energyData c (T.act z))) =ᶠ[𝓝 0]
      (fun t : ℝ => B.E (t • energyData c z)) := by
    filter_upwards [energyData_ray_chart c z, energyData_ray_chart c (T.act z),
      energyData_ray_ball B z, energyData_ray_ball B (T.act z)] with t hsz hsw hbz hbw
    have hs' : smallData (einsteinChart c).radius (T.act (t • z)) := by
      rw [map_smul]
      exact hsw
    have hchart := (T.chart_common (einstein_bounds c) hsz hs').2.2.2.1
    have hT : T.length = 1 := rfl
    rw [map_smul, hT, one_mul] at hchart
    change B.E (t • energyData c (T.act z)) = B.E (t • energyData c z)
    rw [← energyData_smul, ← energyData_smul]
    exact (B.agrees _ hsw hbw).trans (hchart.trans (B.agrees _ hsz hbz).symm)
  have hfull := (stationary_ray_analytic B hw).eqOn_of_preconnected_of_eventuallyEq
    (stationary_ray_analytic B hy) isPreconnected_Icc (Set.left_mem_Icc.mpr zero_le_one) hlocal
  have hlabel : B.E (energyData c (T.act z)) = B.E (energyData c z) := by
    simpa only [one_smul] using hfull (Set.right_mem_Icc.mpr zero_le_one)
  have hEq := Canonical.SmallBranch.coordinates_congr hw.1 (rotated_X g hy.1) hrot
  exact (congrArg B.e hEq).symm.trans hlabel

private theorem coordinate_dist_le {v y : Amp} (hv : X 2 v) (hy : X 2 y) :
    dist (coordinates 2 v) (coordinates 2 y) ≤ xNorm 2 (v - y) := by
  obtain ⟨hX, hEq⟩ := trialShearCoordinates_sub hv hy
  rw [dist_eq_norm, ← hEq]
  exact coordinates_norm_le_xNorm hX

/-- The selected Einstein stationary energy is invariant under the physical
rotation on its entire screened order-two ball. -/
theorem stationaryEnergy_rotation (c : Constants) (g : VacancySO3) {y : Amp}
    (hy : inBall (einsteinStationary c).radius y) :
    (einsteinStationary c).E (transformAmp (physicalRotationLorentz g) y) =
      (einsteinStationary c).E y := by
  let B := einsteinStationary c
  let A := physicalRotationLorentz g
  let δ := B.radius - xNorm 2 y
  let ε (n : ℕ) := δ * (1 / ((n : ℝ) + 1))
  have hδ : 0 < δ := sub_pos.mpr hy.2
  have hε (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have hεδ (n : ℕ) : ε n ≤ δ := by
    change δ * (1 / ((n : ℝ) + 1)) ≤ δ
    exact mul_le_of_le_one_right hδ.le ((div_le_one (by positivity)).2 (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]))
  have heps : Tendsto ε atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul δ
  choose z hz using fun n => energyData_dense c hy.1 (hε n)
  let v (n : ℕ) := energyData c (z n)
  have hv (n : ℕ) : X 2 (v n) := Canonical.CarrierLabels.smoothLabels c (z n) 2
  have hvball (n : ℕ) : inBall B.radius (v n) := by
    refine ⟨hv n, ?_⟩
    have h := xNorm_add_le (trialShearCoordinates_sub (hv n) hy.1).1 hy.1
    rw [sub_add_cancel] at h
    exact h.trans_lt ((add_lt_add_left ((hz n).trans_le (hεδ n)) (xNorm 2 y)).trans_eq
      (sub_add_cancel _ _))
  have hrv : Tendsto (fun n => coordinates 2 (v n)) atTop (𝓝 (coordinates 2 y)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => (coordinate_dist_le (hv n) hy.1).trans (hz n).le) heps
  have hrt : Tendsto (fun n => coordinates 2 (transformAmp A (v n))) atTop
      (𝓝 (coordinates 2 (transformAmp A y))) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) heps
    apply (coordinate_dist_le (rotated_X g (hv n)) (rotated_X g hy.1)).trans
    change xNorm 2 (transformAmpLinear A (v n) - transformAmpLinear A y) ≤ _
    rw [← map_sub]
    exact (rotated_xNorm g (trialShearCoordinates_sub (hv n) hy.1).1).trans_le (hz n).le
  have hl := (B.energy_analytic _ (coordinates_mem_ball (rotated_ball g hy))).continuousAt.tendsto.comp hrt
  have hr := (B.energy_analytic _ (coordinates_mem_ball hy)).continuousAt.tendsto.comp hrv
  apply tendsto_nhds_unique hl
  apply hr.congr'
  exact Eventually.of_forall fun n => (stationaryEnergy_rotate_label c g (z n) (hvball n)).symm

/-- The stationary-energy rotation supplier for the ordered Einstein form
laws, at the radius of the selected stationary branch. -/
theorem stationaryEnergy_rotation_supplier (c : Constants) (g : VacancySO3) :
    ∃ r > (0 : ℝ), ∀ z : Amp, SmoothEnergy z → inBall r z →
      (einsteinStationary c).E (transformAmp (physicalRotationLorentz g) z) =
        (einsteinStationary c).E z :=
  ⟨(einsteinStationary c).radius, (einsteinStationary c).positive,
    fun _ _ hz => stationaryEnergy_rotation c g hz⟩

end QG.Scalar.Scattering.FittedStationaryRotation
