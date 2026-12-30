import QG.Scalar.Laboratory.Newton.Densities.NewtonScaledGradient
import QG.Scalar.Laboratory.Newton.Densities.NewtonScaledRemainder

/-! The scaled first variation at the seven reference orbits on
the entire closed mass collar. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Scattering Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open private weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private inverseShear inverseShear_apply
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- One extra cap on the dyadic mass scale is enough for all seven
gradient identities. The doubled radius parameter gives strict
interior room at the upper endpoint of the closed collar. -/
theorem newton_trial_gradient {c : Constants} {C : Chart c} (e : Canonical.Evolution C)
    (T : History → Tangent) (δ : ℝ) {a b₀ : ℝ} (ha : 0 < a)
    (hSmall : newtonOpeningBudget c * Real.sqrt a ≤ min 1 b₀)
    (hCap : 3 * Real.sqrt (c.mass*(2*a)) <
      min (einsteinStationary c).radius (newton_scaled_gradient c).choose) :
    NewtonTrialFits e T δ (fun z _ t => ∀ u, |u| ≤ t →
      let y := newtonStrongCentre c (e.flow (energyData c z) u)
      let x := newtonPoint y
      let G := (trialEinsteinPhysicalGradient c).gradient
      ∀ s : ℝ, ∀ hs : 0 < s, 5/8 * (c.mass*a) ≤ s * normAmp y ^ 2 →
        s * normAmp y ^ 2 ≤ 7/4 * (c.mass*a) →
        let D := newtonPhaseDilation hs
        1 ≤ s ∧ ‖D x‖ ≤ 3 * Real.sqrt (c.mass*a) ∧
          trialEinsteinPhysicalRemainder c (D x) = s * (C.energy z - normAmp y ^ 2) ∧
          G (D x) = D (G x)) := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hma := mul_pos hm ha
  let r := Real.sqrt (c.mass*a) / 4
  have hr : 0 < r := by unfold r; positivity
  have hsqrt := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (by linarith only [ha] : a ≤ 2*a) hm.le)
  obtain ⟨M,hM,centre⟩ := newton_strong_centre c
  let B := Real.sqrt (Fintype.card Component)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hc : ContinuousAt (fun u : ℝ => (1+B)*u + M*u^2) 0 := by fun_prop
  obtain ⟨d,hd,small⟩ := Metric.eventually_nhds_iff.mp
    (hc.eventually_lt_const (show (1+B)*0 + M*0^2 < r by simpa using hr))
  obtain ⟨hStation,hGrad⟩ := lt_min_iff.mp hCap
  have hSize : 3 * Real.sqrt (c.mass*a) < (newton_scaled_gradient c).choose :=
    (mul_le_mul_of_nonneg_left hsqrt (by norm_num : (0:ℝ) ≤ 3)).trans_lt hGrad
  intro p q f V hCal
  filter_upwards [newton_trial_margin e T δ hd p q f V hCal,
    newton_trial_remainder e T δ ha hSmall p q f V hCal] with pair hMargin hScale
  intro hα ht z h hz he u hu y x G s hs hlo hhi D
  let v := e.flow (energyData c (pair.1 • z)) u
  have hv : X 2 v := (he.solves.2 u (abs_le.mp (hu.trans he.horizon.2.le))).1.1
  obtain ⟨hy,_,hDiff⟩ := centre hv
  obtain ⟨hV,hRatio⟩ := hMargin hα ht z h hz he u hu
  have hn := xNorm_nonneg 2 v
  have hSmall' : (1+B)*xNorm 2 v + M*xNorm 2 v^2 < r :=
    small (by rw [dist_zero_right,Real.norm_of_nonneg hn]; exact hV)
  have hY : xNorm 2 y ≤ r := by
    have h := xNorm_add_le hv (x_sub hy hv)
    rw [add_sub_cancel] at h
    exact h.trans ((add_le_add le_rfl hDiff).trans (by
      linarith only [hSmall',mul_nonneg hB hn]))
  obtain ⟨hs₁,_,scaled⟩ := hScale hα ht z h hz he u hu s hlo hhi
  have hDX : ‖D x‖ ≤ 3 * Real.sqrt (c.mass*a) := by
    unfold x D
    rw [newton_point_eq hy,newtonPhaseDilation_apply]
    exact (coordinates_norm_le_xNorm (dilatedEnergy_X_of_pos hs hy).1).trans
      (newton_scale_ball ha hy hY hs₁ (by linarith only [hma,hhi]) s ⟨hs₁,le_rfl⟩)
  refine ⟨hs₁,hDX,?_,?_⟩
  · unfold x D
    rw [newton_point_eq hy,newtonPhaseDilation_apply]
    rw [newton_point_eq (dilatedEnergy_X_of_pos hs hy).1] at scaled
    exact scaled
  have hInv : inverseShear c x = trialStrongPoint hv := by
    unfold x
    rw [newton_point_eq hy,inverseShear_apply]
    exact Subtype.ext (congrArg (coordinates 2) (newton_strong_centre_inverse c hv))
  apply (newton_scaled_gradient c).choose_spec.2 (by positivity : 0 < 2*a) hs₁ hStation
  · rw [hInv]
    have hP : ‖trialStrongPoint hv‖ ≤ xNorm 2 v := coordinates_norm_le_xNorm hv
    exact (mul_le_mul_of_nonneg_left hP hB).trans_lt (by
      unfold r at hSmall'
      linarith only [hsqrt,hSmall',hn,mul_nonneg hM (sq_nonneg (xNorm 2 v))])
  · rw [hInv,weakNorm_physical]
    change 7 * normAmp v^2 ≤ 8 * normAmp y^2 at hRatio
    linarith only [mul_le_mul_of_nonneg_left hRatio hs.le,hhi,hma]
  · unfold x
    rw [newton_point_eq hy]
    exact (coordinates_norm_le_xNorm hy).trans_lt (hY.trans_lt
      ((by unfold r; linarith only [Real.sqrt_pos.mpr hma] :
        r < 3 * Real.sqrt (c.mass*a)).trans hSize))
  · exact hDX.trans_lt hSize

end QG.Scalar.Laboratory
