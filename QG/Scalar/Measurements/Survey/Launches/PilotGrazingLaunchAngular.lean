import QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchOdd
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingScreenAdjoint

/-! The exact grazing launch pairs to zero with the scalar and polar angular modes. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open MeasureTheory Metric ScalarModel ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission Barriers
open scoped ContDiff SchwartzMap

set_option autoImplicit false

open private launchWave_smooth from QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchForm
open private launchMassWave from QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchMass
open private grazingComplexFourier_eq_faceFlat from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularVolume
open private screenAngular_dilate from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingOddSphere
open private grazingTensorAngularCoefficient_mul from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingScreenAdjoint

/-- Every positive momentum sphere of the exact launch has only odd tensor modes. -/
theorem pilotGrazingLaunchAngular (χ : ContDiffBump (0 : Space3)) (a : Space3 → ℂ)
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (hAnn : ∀ x ∈ tsupport a, χ.rOut < ‖x‖)
    (b : ℂ) (l : ℝ) (y p : Space3) (m : ℝ)
    (g : Axis × Axis → 𝓢(Space3, ℂ)) (z : Amp)
    (hg : ∀ i j x, g (i,j) x = ((m⁻¹:ℝ):ℂ) * pilotGrazingLaunchTensor χ a b l y p i j x)
    (hz : ∀ k, z k sc = 0 ∧ ∀ i j, z k (tt i j) = faceFlatComplexFourier (g (i,j)) k)
    (j : ModeIndex) (hj : j.type ≠ .odd) {r : ℝ} (hr : 0 < r) :
    (∫ n : Angle, ∑ d : Component, (BH.angularFiber modes j n.val d : ℂ) *
      z (r • n.val) d ∂solid) = 0 := by
  by_cases hs : j.type = .scalar
  · calc
      _ = ∫ _n : Angle, (0:ℂ) ∂solid := by
        apply integral_congr_ae
        exact ae_of_all _ fun n => by
          have hSc (v : Unit) : z (r • n.val) (Sum.inr v) = 0 := by
            cases v
            exact (hz _).1
          simp only [Fintype.sum_sum_type, BH.angularFiber, hs, ite_true, Sum.elim_inl, Sum.elim_inr,
            Complex.ofReal_zero, hSc, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
      _ = _ := by simp
  let u := fun x => a x * launchMassWave b l y p x
  let c : ℂ := ((m⁻¹ : ℝ) : ℂ) * ((l⁻¹ : ℝ) : ℂ)^6
  have hu : ContDiff ℝ ∞ u := ha.mul (launchWave_smooth _ l y p _)
  have huCompact : HasCompactSupport u := hc.mul_right
  have hSupport : tsupport u ⊆ tsupport a := tsupport_mul_subset_left
  have huAnn : ∀ x ∈ tsupport u, χ.rOut < ‖x‖ := fun x hx => hAnn x (hSupport hx)
  let f := huCompact.toSchwartzMap hu
  have hf : (f : Space3 → ℂ) = u := rfl
  have hPhysical (i k : Axis) : g (i,k) = c • grazingSchwartzTensor i k f := by
    ext1 x
    rw [hg]
    change ((m⁻¹ : ℝ) : ℂ) * (((l⁻¹ : ℝ) : ℂ)^6 * grazingCartesianTensor χ i k u x) =
      c * grazingSchwartzTensor i k f x
    rw [pilotGrazingPolynomialCompact χ hu huAnn i k, grazingSchwartzTensor_apply, hf, ← mul_assoc]
  let F := grazingComplexFourier f
  have hF : ContDiff ℝ ∞ (fun x => F (r • x)) := (F.smooth ⊤).comp (contDiff_id.const_smul r)
  have hSphere : (fun (n : Angle) (i k : Axis) => z (r • n.val) (tt i k)) =
      fun n i k => (c * Complex.I * (r:ℂ)) * grazingScreenAngularTensor (fun x => F (r • x)) n.val i k := by
    funext n i k
    have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
    have hnorm : ‖r • n.val‖ = r := by simp [norm_smul, hn, Real.norm_of_nonneg hr.le]
    have hk : r • n.val ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact hr.ne')
    rw [(hz (r • n.val)).2 i k, ← grazingComplexFourier_eq_faceFlat (g (i,k)) (r • n.val),
      hPhysical i k, map_smul grazingComplexFourier c (grazingSchwartzTensor i k f)]
    simp only [smul_apply, smul_eq_mul, grazingComplexFourier_tensor i k f hk]
    change c * (Complex.I * grazingRadiusSquare (r • n.val) *
      grazingScreenAngularTensor F (r • n.val) i k) = _
    rw [grazingRadiusSquare_eq_norm, hnorm, screenAngular_dilate (F.smooth ⊤) hr]
    push_cast
    ring
  calc
    _ = grazingTensorAngularCoefficient j (fun n i k => z (r • n.val) (tt i k)) := by
      unfold grazingTensorAngularCoefficient
      apply integral_congr_ae
      exact ae_of_all _ fun n => by
        simp only [Fintype.sum_sum_type, BH.angularFiber, ite_eq_right hs, Sum.elim_inl, Sum.elim_inr,
          Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, add_zero, Fintype.sum_prod_type, tt]
    _ = 0 := by
      rw [hSphere, grazingTensorAngularCoefficient_mul, grazingTensorAngularCoefficient_screen j hs hF]
      simp only [grazingTensorAngularGain, ite_eq_right hj, Complex.ofReal_zero, zero_mul, mul_zero]

end QG.Scalar.Measurements.Stations
