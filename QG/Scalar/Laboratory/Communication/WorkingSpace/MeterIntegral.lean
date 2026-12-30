import QG.Scalar.Laboratory.Communication.WorkingSpace.MeterFourier
import QG.Spectral.Translations
import Mathlib.MeasureTheory.Integral.Prod

/-! Bochner Fourier synthesis for the bounded joint calculus of the
ten pilot readings, on each vector of the original carrier. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Recognition Boson QG.Spectral QG.Scalar.Laboratory
open private bbSub boundedSub from QG.Spectral.Continuous
open private labOpeningAngle_trig_boundedBorel from QG.Scalar.Laboratory.Controls.LabOpeningAngleOperators

set_option autoImplicit false

variable {H : Hilbert}

theorem meterBoundedChar_continuous (M : Spectral H Values) (v : H.E) :
    Continuous (fun a : Values => M.bounded (gaussChar a) v) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  refine boundedTendsto M gaussBB (gaussBB a) v (C := 1)
    (Eventually.of_forall fun z => ae_of_all _ fun y => (meterGaussChar_norm z y).le) ?_
  exact ae_of_all _ fun y =>
    (meterGaussChar_continuous.comp (continuous_id.prodMk continuous_const)).continuousAt

private theorem meterBoundedChar_norm_le (M : Spectral H Values) (a : Values) (v : H.E) :
    ‖M.bounded (gaussChar a) v‖ ≤ ‖v‖ :=
  ((M.bounded (gaussChar a)).le_opNorm v).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (boundedNorm M (gaussBB a) zero_le_one (fun y => (meterGaussChar_norm a y).le)) (norm_nonneg v))

theorem meterFourierIntegrand_continuous (M : Spectral H Values)
    (f : SchwartzMap MeterFourierSpace ℂ) (z : Values) (v : H.E) :
    Continuous (fun ξ : MeterFourierSpace =>
      meterFourierCoeff f z ξ • M.bounded (gaussChar (meterFrequency ξ)) v) :=
  (meterFourierCoeff_continuous f z).smul ((meterBoundedChar_continuous M v).comp meterFrequency_continuous)

theorem meterFourier_integrable (M : Spectral H Values) {b : MeterFourierSpace → ℂ}
    (hb : Integrable b) (v : H.E) :
    Integrable (fun ξ : MeterFourierSpace => b ξ • M.bounded (gaussChar (meterFrequency ξ)) v) := by
  refine (hb.norm.mul_const ‖v‖).mono'
    (hb.aestronglyMeasurable.smul
      ((meterBoundedChar_continuous M v).comp meterFrequency_continuous).aestronglyMeasurable) ?_
  exact ae_of_all _ fun ξ => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (meterBoundedChar_norm_le M _ v) (norm_nonneg _)

/-- An integrable Fourier coefficient gives the exact Bochner integral
of the joint character operators against every carrier vector. -/
theorem meter_bounded_fourier_integral (M : Spectral H Values)
    {b : MeterFourierSpace → ℂ} (hb : Integrable b) {f : Values → ℂ} (hf : IsBoundedBorel f)
    (hFourier : ∀ y, f y = ∫ ξ : MeterFourierSpace, b ξ * gaussChar (meterFrequency ξ) y)
    (v : H.E) :
    M.bounded f v = ∫ ξ : MeterFourierSpace, b ξ • M.bounded (gaussChar (meterFrequency ξ)) v := by
  let F (ξ : MeterFourierSpace) := M.bounded (gaussChar (meterFrequency ξ))
  let T : Op H := LinearMap.mkContinuous
    { toFun := fun w => ∫ ξ, b ξ • F ξ w
      map_add' := fun u w => by
        simp only [map_add, smul_add]
        exact integral_add (meterFourier_integrable M hb u) (meterFourier_integrable M hb w)
      map_smul' := fun c w => by
        simp only [map_smul, RingHom.id_apply, smul_comm (b _) c, integral_smul] }
    (∫ ξ, ‖b ξ‖) fun w => by
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_mul_const]
      refine integral_mono_ae (meterFourier_integrable M hb w).norm
        (hb.norm.mul_const _) (ae_of_all _ fun ξ => ?_)
      change ‖b ξ • F ξ w‖ ≤ ‖b ξ‖ * ‖w‖
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (meterBoundedChar_norm_le M _ w) (norm_nonneg _)
  have hEq : M.bounded f = T := by
    apply operatorDiag
    intro w
    let μ := M.law w
    let : IsFiniteMeasure μ := M.finite w
    rw [boundedDiag M hf]
    change (∫ y, f y ∂μ) = ⟪w, ∫ ξ, b ξ • F ξ w⟫_ℂ
    rw [← integral_inner (meterFourier_integrable M hb w)]
    simp_rw [hFourier]
    have hProd : Integrable (fun p : MeterFourierSpace × Values =>
        b p.1 * gaussChar (meterFrequency p.1) p.2) (volume.prod μ) := by
      refine (hb.comp_fst μ).norm.mono'
        (hb.aestronglyMeasurable.comp_fst.mul
          (meterGaussChar_continuous.comp
            ((meterFrequency_continuous.comp continuous_fst).prodMk continuous_snd)).aestronglyMeasurable) ?_
      exact ae_of_all _ fun p => by simp only [norm_mul, meterGaussChar_norm, mul_one, le_refl]
    rw [← integral_integral_swap hProd]
    apply integral_congr_ae
    exact ae_of_all _ fun ξ => by
      change (∫ y, b ξ * gaussChar (meterFrequency ξ) y ∂μ) =
        ⟪w, b ξ • M.bounded (gaussChar (meterFrequency ξ)) w⟫_ℂ
      rw [integral_const_mul, inner_smul_right, boundedDiag M (gaussBB _)]
  exact DFunLike.congr_fun hEq v

theorem labOpeningAngleSin_bounded_fourier (M : Spectral H Values) {n : ℕ} (hn : 0 < n)
    (S : ℝ) (tag : ℤ) (t : ℝ) (v : H.E) :
    M.bounded (labOpeningAngleSin n S tag t) v =
      ∫ ξ : MeterFourierSpace,
        meterFourierCoeff (meterSinBump n hn) (meterCenter n S tag t) ξ •
          M.bounded (gaussChar (meterFrequency ξ)) v :=
  meter_bounded_fourier_integral M (meterFourierCoeff_integrable _ _)
    (labOpeningAngle_trig_boundedBorel n S tag t Real.sin Real.continuous_sin Real.abs_sin_le_one)
    (labOpeningAngleSin_fourier hn S tag t) v

theorem labOpeningAngleCos_sub_one_bounded_fourier (M : Spectral H Values) {n : ℕ} (hn : 0 < n)
    (S : ℝ) (tag : ℤ) (t : ℝ) (v : H.E) :
    M.bounded (labOpeningAngleCos n S tag t) v - v =
      ∫ ξ : MeterFourierSpace,
        meterFourierCoeff (meterCosBump n hn) (meterCenter n S tag t) ξ •
          M.bounded (gaussChar (meterFrequency ξ)) v := by
  have hf : IsBoundedBorel (labOpeningAngleCos n S tag t) :=
    labOpeningAngle_trig_boundedBorel n S tag t Real.cos Real.continuous_cos Real.abs_cos_le_one
  have hSub := boundedSub M hf bbOne v
  rw [boundedOne M v] at hSub
  rw [← hSub]
  exact meter_bounded_fourier_integral M (meterFourierCoeff_integrable _ _) (bbSub hf bbOne)
    (labOpeningAngleCos_sub_one_fourier hn S tag t) v

end QG.Scalar.Measurements.Laboratory
