import QG.Scalar.Laboratory.Newton.Flow.NewtonDilationPairing
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelPair
import QG.Scalar.Laboratory.Newton.Flow.NewtonVelocityAccuracy

/-! Rate and gradient of a signed orbit under positive phase dilation. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Scattering QG.Scalar.Laboratory QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Geometry (coordinates_smul dilatedEnergy)
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

private theorem orbit_menu_dilated_point {r : ℝ} (hr : 0 < r) {v : Amp} (hv : X 2 v) :
    newtonPhaseDilation hr (newtonPoint v) = newtonPoint (dilatedEnergy r v) := by
  rw [newton_point_eq hv, newtonPhaseDilation_apply, newton_point_eq (dilatedEnergy_X_of_pos hr hv).1]

private theorem orbit_menu_dilated_field {r : ℝ} (hr : 0 < r) (g : Amp) :
    dilatedEnergy r (vectorField g) = r • vectorField (dilatedEnergy r g) := by
  funext k j
  simp only [dilatedEnergy, vectorField, norm_smul, Real.norm_of_nonneg hr.le,
    Pi.smul_apply, Complex.real_smul, Complex.ofReal_mul]
  ring

/-- The change of clock cancels the dilation factor in the physical velocity. -/
theorem orbit_menu_rate {r : ℝ} (hr : 0 < r) {y : ℝ → Amp} (hy : ∀ s, SmoothEnergy (y s))
    {g : Amp} (hg : SmoothEnergy g) {t : ℝ}
    (hRate : HasDerivAt (newtonPoint ∘ y) (newtonPoint (vectorField g)) t) :
    HasDerivAt (fun s => newtonPoint (dilatedEnergy r (y (s / r))))
      (newtonPoint (vectorField (dilatedEnergy r g))) (r * t) := by
  have hTime : HasDerivAt (fun s : ℝ => s / r) r⁻¹ (r * t) := by
    simpa only [id_eq, one_div] using (hasDerivAt_id' (r * t)).div_const r
  have hRescaled := hRate.scomp_of_eq (r * t) hTime (show t = (r * t) / r by field_simp)
  have hDilated := (newtonPhaseDilation hr).hasFDerivAt.comp_hasDerivAt (r * t) hRescaled
  have hVel := newton_vector_smooth (g := dilatedEnergy r g)
    (fun m => (dilatedEnergy_X_of_pos hr (hg m)).1) 2
  have hSmul : newtonPoint (r • vectorField (dilatedEnergy r g)) =
      r • newtonPoint (vectorField (dilatedEnergy r g)) := by
    simp only [newtonPoint, coordinates_smul r hVel, map_smul]
  rw [map_smul, orbit_menu_dilated_point hr (newton_vector_smooth hg 2),
    orbit_menu_dilated_field hr, hSmul, smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at hDilated
  exact hDilated.congr_of_eventuallyEq (Eventually.of_forall fun s =>
    (orbit_menu_dilated_point hr (hy (s / r) 2)).symm)

/-- A scaled scalar germ transports the full physical gradient, including
its free part, to the dilated energy point. -/
theorem orbit_menu_gradient {r : ℝ} (hr : 0 < r) {y g : Amp}
    (hy : SmoothEnergy y) (hg : SmoothEnergy g) {f F : ↥freeSpace → ℝ}
    (hF : NewtonKernelPair F)
    (hGerm : f =ᶠ[𝓝 (newtonPoint y)] (fun p => r⁻¹ * F (newtonPhaseDilation hr p)))
    (hGrad : newtonPoint g = newtonPoint y + newtonGradient f (newtonPoint y)) :
    newtonPoint (dilatedEnergy r g) =
      newtonPoint (dilatedEnergy r y) + newtonGradient F (newtonPoint (dilatedEnergy r y)) := by
  let z := newtonPoint y
  let G := newtonGradient F (newtonPhaseDilation hr z)
  have hPull : newtonGradient f z = newtonPhaseDilation (inv_pos.mpr hr) G :=
    newton_gradient_eq ((newton_dilated_pair hr (hF (newtonPhaseDilation hr z))).congr_of_eventuallyEq hGerm)
  have hInverse : newtonPhaseDilation hr (newtonPhaseDilation (inv_pos.mpr hr) G) = G := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, inv_inv] using
      DFunLike.congr_fun (newtonPhaseDilation_inverse (inv_pos.mpr hr)) G
  rw [← orbit_menu_dilated_point hr (hg 2), hGrad, map_add]
  change newtonPhaseDilation hr z + newtonPhaseDilation hr (newtonGradient f z) = _
  rw [hPull, hInverse]
  change newtonPhaseDilation hr (newtonPoint y) +
    newtonGradient F (newtonPhaseDilation hr (newtonPoint y)) = _
  rw [orbit_menu_dilated_point hr (hy 2)]

end QG.Scalar.Dynamics.Einstein
