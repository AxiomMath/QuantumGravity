import QG.Scalar.Fields.Newton.Cubic.NewtonShearMargin
import QG.Scalar.Laboratory.Newton.Flow.NewtonOrbit

/-! Reference scaling at a single sheared point of a smooth restart. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering
open Canonical.BH.RegularFlow (coordinates)
open QG.Scalar.Laboratory
open QG.Scalar.Geometry (coordinates_norm_le_xNorm dilatedEnergy lower_X xNorm_add_le xNorm_nonneg)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_X einsteinStationary x_sub)
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open private gradient_near from QG.Scalar.Laboratory.Newton.Flow.NewtonOrbit
open private inverseShear inverseShear_apply strongFree
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakNorm weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

/-- The sheared point of each sufficiently small smooth input supplies the
uncut remainder and gradient identities on the whole closed mass collar. -/
theorem orbit_reference_scale {c : Constants} {a b₀ : ℝ} (ha : 0 < a)
    (hSmall : newtonOpeningBudget c * Real.sqrt a ≤ min 1 b₀)
    (hCap : 3 * Real.sqrt (c.mass*(2*a)) <
      min (einsteinStationary c).radius (newton_scaled_gradient c).choose) :
    ∃ δ > (0 : ℝ), ∀ {y : Amp}, SmoothEnergy y → xNorm 6 y ≤ δ →
      NewtonScaledReference c a (4*Real.sqrt (c.mass*a)) ((einsteinStationary c).E y)
        {newtonPoint (newtonStrongCentre c y)} := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hma : 0 < c.mass * a := mul_pos hm ha
  have hRoot : 0 < Real.sqrt (c.mass*a) := Real.sqrt_pos.mpr hma
  have hRoot₂ : 0 < Real.sqrt (c.mass*(2*a)) := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨r₀, hr₀, hMargin⟩ := newton_shear_margin c ha
  obtain ⟨r₁, hr₁, hNear⟩ := gradient_near c
  obtain ⟨M, hM, hCentre⟩ := newton_strong_centre c
  let B := Real.sqrt (Fintype.card Component)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  let r := min r₁ (Real.sqrt (c.mass*(2*a))/4)
  have hr : 0 < r := lt_min hr₁ (div_pos hRoot₂ (by norm_num))
  have hCont : ContinuousAt (fun u : ℝ => (1+B)*u + M*u^2) 0 := by fun_prop
  obtain ⟨d, hd, hPolynomial⟩ := Metric.eventually_nhds_iff.mp
    (hCont.eventually_lt_const (show (1+B)*0 + M*0^2 < r by simpa using hr))
  obtain ⟨hStation, hGrad⟩ := lt_min_iff.mp hCap
  have hRootLe : Real.sqrt (c.mass*a) ≤ Real.sqrt (c.mass*(2*a)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith only [ha]) hm.le)
  have hGradSize : 3 * Real.sqrt (c.mass*a) < (newton_scaled_gradient c).choose :=
    (mul_le_mul_of_nonneg_left hRootLe (by norm_num)).trans_lt hGrad
  refine ⟨min r₀ (d/2), lt_min hr₀ (half_pos hd), ?_⟩
  intro y hy hδ
  let z := newtonStrongCentre c y
  let x := newtonPoint z
  obtain ⟨hY, hZMargin, hRatio⟩ := hMargin hy (hδ.trans (min_le_left _ _))
  obtain ⟨hz, _, hDiff⟩ := hCentre (hy 2)
  have hZ : xNorm 2 z ≤ Real.sqrt (c.mass*a)/4 := hZMargin.le.trans (by
    rw [← div_div]
    exact div_le_self (by positivity) (le_add_of_nonneg_right (sq_nonneg _)))
  have hn := xNorm_nonneg 2 y
  have hYSmall : xNorm 2 y < d :=
    ((lower_X (by decide : 2 ≤ 6) (hy 6)).2.trans
      (hδ.trans (min_le_right _ _))).trans_lt (half_lt_self hd)
  have hBound : (1+B)*xNorm 2 y + M*xNorm 2 y^2 < r :=
    hPolynomial (by rw [dist_zero_right, Real.norm_of_nonneg hn]; exact hYSmall)
  have hxNear : ‖x‖ ≤ r₁ := by
    have hTriangle : xNorm 2 z ≤ xNorm 2 y + xNorm 2 (z-y) := by
      simpa only [add_sub_cancel] using xNorm_add_le (hy 2) (x_sub hz (hy 2))
    refine (newton_point_norm_le hz).trans (hTriangle.trans ?_)
    have hSum : xNorm 2 y + xNorm 2 (z-y) ≤ (1+B)*xNorm 2 y + M*xNorm 2 y^2 := by
      linarith only [hDiff, mul_nonneg hB hn]
    exact hSum.trans (hBound.le.trans (min_le_left _ _))
  have hFree : strongFree x = normAmp z^2 := by
    change strongFree (newtonPoint z) = _
    rw [newton_point_eq hz, strongFree_weakNorm, weakNorm_physical]
  intro w hw
  have hwEq : w = x := mem_singleton_iff.mp hw
  subst w
  refine ⟨(hNear x hxNear).1, ?_⟩
  intro s hs hRange D
  rw [hFree] at hRange ⊢
  have hFreeBound : normAmp z^2 ≤ c.mass*a/16 := by
    calc
      _ ≤ (Real.sqrt (c.mass*a)/4)^2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) ((amplitude_norm_of_X hz).2.trans hZ) 2
      _ = _ := by rw [div_pow, Real.sq_sqrt hma.le]; norm_num
  have hs₁ : 1 ≤ s := by
    by_contra! h
    linarith only [mul_le_mul_of_nonneg_right h.le (sq_nonneg (normAmp z)), hFreeBound, hRange.1, hma]
  have hScaled : X 2 (dilatedEnergy s z) := (dilatedEnergy_X_of_pos hs hz).1
  have hDX : D x = newtonPoint (dilatedEnergy s z) := by
    change newtonPhaseDilation hs (newtonPoint z) = _
    rw [newton_point_eq hz, newtonPhaseDilation_apply, newton_point_eq hScaled]
  have hDXNorm : ‖D x‖ ≤ 3 * Real.sqrt (c.mass*a) := by
    rw [hDX]
    exact (newton_point_norm_le hScaled).trans
      (newton_scale_ball ha hz hZ hs₁ (by linarith only [hRange.2, hma]) s ⟨hs₁, le_rfl⟩)
  refine ⟨hDXNorm.trans_lt (by linarith only [hRoot]), ?_, ?_⟩
  · rw [hDX]
    exact (newton_scaled_remainder ha hSmall hy hY hZ hRatio hs₁ hRange.2).2
  have hInv : inverseShear c x = trialStrongPoint (hy 2) := by
    change inverseShear c (newtonPoint z) = _
    rw [newton_point_eq hz, inverseShear_apply]
    exact Subtype.ext (congrArg (coordinates 2) (newton_strong_centre_inverse c (hy 2)))
  apply (newton_scaled_gradient c).choose_spec.2 (by positivity : 0 < 2*a) hs₁ hStation
  · rw [hInv]
    have hPoint : ‖trialStrongPoint (hy 2)‖ ≤ xNorm 2 y := coordinates_norm_le_xNorm (hy 2)
    have hProduct : B * xNorm 2 y ≤ (1+B)*xNorm 2 y + M*xNorm 2 y^2 := by
      linarith only [hn, mul_nonneg hM (sq_nonneg (xNorm 2 y))]
    exact (mul_le_mul_of_nonneg_left hPoint hB).trans_lt
      (hProduct.trans_lt (hBound.trans_le (min_le_right _ _)))
  · rw [hInv, weakNorm_physical]
    change 7 * normAmp y^2 ≤ 8 * normAmp z^2 at hRatio
    linarith only [mul_le_mul_of_nonneg_left hRatio hs.le, hRange.2, hma]
  · exact (newton_point_norm_le hz).trans_lt
      (hZ.trans_lt ((by linarith only [hRoot] : Real.sqrt (c.mass*a)/4 < 3 * Real.sqrt (c.mass*a)).trans hGradSize))
  · exact hDXNorm.trans_lt hGradSize

end QG.Scalar.Dynamics.Einstein
