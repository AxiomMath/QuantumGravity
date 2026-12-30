import QG.Scalar.Fields.Newton.Spin.NewtonWickLimit
import QG.Scalar.Laboratory.Newton.Flow.NewtonReferenceTrials
import QG.Scalar.Laboratory.Newton.Shear.NewtonShearScale

/-! The active lower edges see the corrected energy of the actual
forward-sheared trajectory, at every date of the signed wait. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Scattering Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open private opening_radii free_scaled from QG.Scalar.Fields.Newton.Spin.NewtonWickLimit
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private newton_strong_centre_coordinates from QG.Scalar.Laboratory.Newton.Shear.NewtonStrongCentre
open private newton_energy_match from QG.Scalar.Laboratory.Newton.Flow.NewtonGradientMatch

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

/-- The physical inverse shear commutes with the active rescaling.
The upper mass collar is imposed on the sheared point. -/
theorem newton_scaled_remainder {c : Constants} {a b₀ : ℝ} (ha : 0 < a)
    (hSmall : newtonOpeningBudget c * Real.sqrt a ≤ min 1 b₀)
    {y : Amp} (hy : SmoothEnergy y)
    (hY : xNorm 2 y ≤ Real.sqrt (c.mass*a)/4)
    (hZ : xNorm 2 (newtonStrongCentre c y) ≤ Real.sqrt (c.mass*a)/4)
    (hMargin : 7 * normAmp y ^ 2 ≤ 8 * normAmp (newtonStrongCentre c y) ^ 2)
    {s : ℝ} (hs : 1 ≤ s)
    (hu : s * normAmp (newtonStrongCentre c y)^2 ≤ 7/4 * (c.mass*a)) :
    let z := newtonStrongCentre c y
    xNorm 2 (dilatedEnergy s z) < (newton_edge_limit c).choose ∧
      trialEinsteinPhysicalRemainder c (newtonPoint (dilatedEnergy s z)) =
        s * ((einsteinStationary c).E y - normAmp z ^ 2) := by
  intro z
  have hs₀ := zero_lt_one.trans_le hs
  have hr := lt_min_iff.mp (opening_radii hSmall).2
  have hz : X 2 z := (newton_strong_centre_coordinates c (hy 2)).1
  have hU : s * normAmp y ^ 2 ≤ 2 * (c.mass*a) := by
    linarith only [mul_le_mul_of_nonneg_left hMargin hs₀.le,hu]
  have hU' : s * normAmp z ^ 2 ≤ 2 * (c.mass*a) := by
    have hm : 0 < c.mass * a := mul_pos (Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)) ha
    unfold z
    linarith only [hu,hm]
  refine ⟨(newton_scale_ball ha hz hZ hs hU' s ⟨hs, le_rfl⟩).trans_lt hr.1, ?_⟩
  have hScale := newton_stationary_scale_of_bounds (einsteinStationary c) ha hy hY hs hU hr.2
  have hX := (dilatedEnergy_X_of_pos hs₀ hz).1
  rw [newton_point_eq hX]
  let p := coordinates 2 (dilatedEnergy s z)
  change (einsteinStationary c).e (p - trialEinsteinStrongShear c p p) -
    strongFree (trialStrongPoint hX) = _
  rw [← (trialEinsteinInverse_coordinates c hX).2, newton_shear_scale c hs₀ (hy 2),
    free_scaled hz hs₀, hScale, mul_sub]
  rfl

/-- One fit fixes all seven experiments. On every active mass collar
the Taylor limit is the scaled chart energy less the scaled free term. -/
theorem newton_trial_remainder {c : Constants} {C : Chart c} (e : Canonical.Evolution C)
    (T : History → Tangent) (δ : ℝ) {a b₀ : ℝ} (ha : 0 < a)
    (hSmall : newtonOpeningBudget c * Real.sqrt a ≤ min 1 b₀) :
    NewtonTrialFits e T δ (fun z _ t => ∀ u, |u| ≤ t →
      let x := newtonStrongCentre c (e.flow (energyData c z) u)
      ∀ s : ℝ, 5/8 * (c.mass*a) ≤ s * normAmp x ^ 2 →
        s * normAmp x ^ 2 ≤ 7/4 * (c.mass*a) →
        1 ≤ s ∧ xNorm 2 (dilatedEnergy s x) < (newton_edge_limit c).choose ∧
          trialEinsteinPhysicalRemainder c (newtonPoint (dilatedEnergy s x)) =
            s * (C.energy z - normAmp x ^ 2)) := by
  let G := Classical.choice (phaseGradient_exists (einsteinStationary c))
  obtain ⟨M,hM,centre⟩ := newton_strong_centre c
  have hma : 0 < c.mass * a := mul_pos (Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)) ha
  let r := Real.sqrt (c.mass*a) / 4
  have hr : 0 < r := div_pos (Real.sqrt_pos.mpr hma) (by norm_num)
  have cont : ContinuousAt (fun u : ℝ => u + M * u ^ 2) 0 := by fun_prop
  obtain ⟨d,hd,limit⟩ := Metric.eventually_nhds_iff.mp
    (cont.eventually_lt_const (show (0:ℝ) + M * 0 ^ 2 < r by simpa using hr))
  intro p q f V hCal
  filter_upwards [newton_trial_margin e T δ (lt_min hd G.positive) p q f V hCal] with v small
  intro hα ht z h hz he u hu x s hlo hhi
  let y := e.flow (energyData c (v.1 • z)) u
  obtain ⟨hy,hySmooth,_⟩ := he.solves.2 u (abs_le.mp (hu.trans he.horizon.2.le))
  obtain ⟨hY,hMargin⟩ := small hα ht z h hz he u hu
  obtain ⟨hD,hG⟩ := lt_min_iff.mp hY
  have hBound : xNorm 2 y + M * xNorm 2 y ^ 2 < r :=
    limit (by rw [dist_zero_right,Real.norm_of_nonneg (xNorm_nonneg _ _)]; exact hD)
  have hY' : xNorm 2 y ≤ r := (le_add_of_nonneg_right (by positivity)).trans hBound.le
  obtain ⟨hx,_,hDiff⟩ := centre hy.1
  have hX : xNorm 2 x ≤ r := by
    have h := xNorm_add_le hy.1 (x_sub hx hy.1)
    rw [add_sub_cancel] at h
    exact h.trans ((add_le_add le_rfl hDiff).trans hBound.le)
  have hN := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((amplitude_norm_of_X hx).2.trans hX) 2
  change normAmp x ^ 2 ≤ r ^ 2 at hN
  rw [show r ^ 2 = c.mass*a / 16 by unfold r; rw [div_pow,Real.sq_sqrt hma.le]; norm_num] at hN
  have hs : 1 ≤ s := by
    by_contra! h
    linarith only [mul_le_mul_of_nonneg_right h.le (sq_nonneg (normAmp x)),hN,hlo,hma]
  refine ⟨hs,?_⟩
  have hEq : (einsteinStationary c).E y = C.energy (v.1 • z) :=
    (newton_energy_match e G hy ⟨hy.1,hG⟩).symm.trans (he.charges u hu).2.1
  rw [← hEq]
  exact newton_scaled_remainder ha hSmall hySmooth hY' hX hMargin hs hhi

end QG.Scalar.Laboratory
