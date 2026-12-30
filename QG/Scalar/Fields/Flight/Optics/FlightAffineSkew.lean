import QG.Scalar.Measurements.NullFaces.Flux.StationProbeAffine

/-! The affine skew against a smooth probe uses only the derivative of its affine representative. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Fields

set_option autoImplicit false

open private stationFluxAffine_image stationFluxAffine_mode
  from QG.Scalar.Measurements.NullFaces.Flux.StationFluxAffine

/-- In each Dirichlet mode the endpoint terms vanish, so the skew
transfers the full radial derivative to the regular probe. -/
theorem flight_affine_skew {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {b : ℝ} (D : Canonical.Null.Diamond e b z)
    {F G : Profile} (hF : energyDomain true D.B F)
    (m : ModeIndex) {g : ℝ → ℝ} (hg : ∀ t ∈ Icc 0 D.B, ContDiffAt ℝ 1 g t)
    (hG : EqOn (G m) g (Ioo 0 D.B)) :
    stationProbeSkew D F G m =
      2 * c.hbar * ∫ t in (0:ℝ)..D.B, F m t * deriv g t := by
  have hB : 0 < D.B := D.regular.2.2.2.2.2.2.1
  have hFAC := hF.2.1 m
  have hgAC : AbsolutelyContinuousOnInterval g 0 D.B := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    rw [uIcc_of_le hB.le]
    exact fun t ht => (hg t ht).contDiffWithinAt
  have hFirst := hgAC.intervalIntegrable_deriv.continuousOn_mul hFAC.continuousOn
  have hSecond := hFAC.intervalIntegrable_deriv.mul_continuousOn hgAC.continuousOn
  have hInt : IntegrableOn (fun t => F m t * deriv g t - deriv (F m) t * g t) (Ioo 0 D.B) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hB.le).mp (hFirst.sub hSecond)
  let gRad (r : ℝ) := Real.sqrt c.hbar * g (D.affine r)
  have hAffine : stationProbeSkew D F G m =
      c.hbar * ∫ t in (0:ℝ)..D.B, F m t * deriv g t - deriv (F m) t * g t := by
    calc
      _ = ∫ r in Ioc 0 D.rim, stationFluxLowSkew (stationProbeAction D F m) gRad r := by
        rw [stationProbeSkew, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
        have hNear : stationProbeAction D G m =ᶠ[𝓝 r] gRad :=
          (isOpen_Ioo.eventually_mem hr).mono fun s hs =>
            congrArg (Real.sqrt c.hbar * ·) (hG (stationFluxAffine_image D ▸ mem_image_of_mem _ hs))
        simp only [stationFluxLowSkew, hNear.eq_of_nhds, hNear.deriv_eq]
      _ = _ := (stationFluxAffine_mode D hFAC hgAC hInt).2
  have hLeft := (hF.1.1 m).2 0 (by simp)
  have hRight := (hF.1.1 m).2 D.B (by simp)
  have hParts := hFAC.integral_mul_deriv_eq_deriv_mul hgAC
  simp only [hLeft, hRight, zero_mul, sub_self, zero_sub] at hParts
  rw [hAffine, intervalIntegral.integral_sub hFirst hSecond, hParts]
  ring

end QG.Scalar.Fields
