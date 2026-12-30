import QG.Scalar.Measurements.Stations.AngularModes.StationAngularBox
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularJacobian
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularShell
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularTile
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Exact surface measure in the two signed height and azimuth charts. -/

noncomputable section

open MeasureTheory QG.ScalarModel Set

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private def angularSlab : Set Space3 :=
  {p | p 0 ∈ Ioo (1:ℝ) 2 ∧ p 1 ∈ Ioo (-1:ℝ) 1 ∧ p 2 ∈ Ioo (-(Real.pi/2)) (Real.pi/2)}

private theorem angularSlab_measurable : MeasurableSet angularSlab := by
  have hc (i : Fin 3) := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).measurable
  exact (measurableSet_Ioo.preimage (hc 0)).inter
    ((measurableSet_Ioo.preimage (hc 1)).inter (measurableSet_Ioo.preimage (hc 2)))

private theorem angularSlab_subset : angularSlab ⊆ stationAngularDomain :=
  fun _ h => ⟨zero_lt_one.trans h.1.1,h.2⟩

private theorem angularSlab_image {d : ℝ} (hd : d^2 = 1) :
    stationAngularRay d '' angularSlab = {x : Space3 | ‖x‖ ∈ Ioo (1:ℝ) 2 ∧ 0 < d*x 0} := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨hs,he⟩ := stationAngularRay_coord hd (angularSlab_subset hp)
    have h₀ : ‖stationAngularRay d p‖ = p 0 := congrArg (fun q : Space3 => q 0) he
    exact ⟨h₀.symm ▸ hp.1,hs⟩
  · rintro ⟨hr,hs⟩
    obtain ⟨hp,he⟩ := stationAngularCoord_ray hd hs
    exact ⟨_,⟨hr,hp.2⟩,he⟩

/-- With normalized height as the first variable the area density is one.
The test may have either sign and is supported on one horizontal branch. -/
theorem stationAngularArea {d : ℝ} (hd : d^2 = 1) {f : Function3} (hf : Continuous f)
    (h : ∀ n : Angle, d*n.val 0 ≤ 0 → f n.val = 0) :
    (∫ n : Angle, f n.val ∂solid) =
      ∫ z in Ioo (-1:ℝ) 1, ∫ φ in Ioo (-(Real.pi/2)) (Real.pi/2),
        f (stationAngularPoint d z φ) := by
  have hinj : InjOn (stationAngularRay d) angularSlab :=
    (show LeftInvOn stationAngularCoord (stationAngularRay d) angularSlab from
      fun _ hp => (stationAngularRay_coord hd (angularSlab_subset hp)).2).injOn
  have hr : (∫ r in Ioo (1:ℝ) 2, r^2) ≠ 0 := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2), integral_pow]
    norm_num
  apply mul_left_cancel₀ hr
  rw [← stationAngularShell d hf h, ← angularSlab_image hd,
    integral_image_eq_integral_abs_det_fderiv_smul volume angularSlab_measurable
      (fun p hp => (stationAngularJacobian hd (angularSlab_subset hp)).1.hasFDerivAt.hasFDerivWithinAt)
      hinj]
  let g (r z φ : ℝ) := r^2 * f (stationAngularPoint d z φ)
  have hg : Continuous (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2) :=
    (continuous_fst.pow 2).mul (hf.comp ((stationAngularPoint_continuous d).comp continuous_snd))
  calc
    _ = ∫ p in angularSlab, g (p 0) (p 1) (p 2) := by
      refine setIntegral_congr_fun angularSlab_measurable fun p hp => ?_
      have ha := angularSlab_subset hp
      have h₀ : ‖stationAngularRay d p‖ = p 0 :=
        congrArg (fun q : Space3 => q 0) (stationAngularRay_coord hd ha).2
      rw [(stationAngularJacobian hd ha).2, h₀, stationAngularRay, smul_smul,
        inv_mul_cancel₀ ha.1.ne', one_smul, smul_eq_mul]
    _ = ∫ r in Ioo (1:ℝ) 2, ∫ z in Ioo (-1:ℝ) 1,
        ∫ φ in Ioo (-(Real.pi/2)) (Real.pi/2), g r z φ :=
      stationAngularBox g hg _ _ _ _ _ _
    _ = _ := by
      simp only [g, integral_const_mul, integral_mul_const]

end QG.Scalar.Measurements.Stations
