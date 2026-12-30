import QG.Scalar.Measurements.Stations.Variation.StationMomentumCoefficients

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null

namespace QG.Scalar.Fields

open QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem flight_frame_time_scale {ψ T R : QuotientPoint → ℝ} {p : QuotientPoint}
    (hr : 0 < p.2) (hψ : 0 < ψ p) (hd : DifferentiableAt ℝ ψ p)
    (hT : DifferentiableAt ℝ T p) (hR : DifferentiableAt ℝ R p) {N : ℝ} (hN : 0 < N) :
    DifferentiableAt ℝ (stationMomentumScale ψ * T) p ∧
    DifferentiableAt ℝ (stationMomentumScale ψ * R) p ∧
    (ψ p ^ 2 * p.2)^3 * (-1 / (N * ψ p ^ 2)) *
      (fderiv ℝ (stationMomentumScale ψ * T) p (0,1) -
        fderiv ℝ (stationMomentumScale ψ * R) p (1,0)) =
      ((p.2 + 4*p.2^2 * fderiv ℝ ψ p (0,1) / ψ p) * T p -
        (4*p.2^2 * fderiv ℝ ψ p (1,0) / ψ p) * R p +
        p.2^2 * (fderiv ℝ R p (1,0) - fderiv ℝ T p (0,1))) / N := by
  let D (q : QuotientPoint) := q.2 * ψ q ^ 4
  have hPow : DifferentiableAt ℝ (fun q : QuotientPoint => ψ q ^ 4) p := hd.pow 4
  have hD : DifferentiableAt ℝ D p := differentiableAt_snd.mul hPow
  have hNe : D p ≠ 0 := mul_ne_zero hr.ne' (pow_ne_zero 4 hψ.ne')
  have hScale : HasFDerivAt (stationMomentumScale ψ)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(D p ^ 2)⁻¹)).comp (fderiv ℝ D p)) p := by
    change HasFDerivAt (fun q => 1 / D q) _ p
    simpa only [one_div, Function.comp_def] using (hasFDerivAt_inv hNe).comp p hD.hasFDerivAt
  have hDen (w : QuotientPoint) : fderiv ℝ D p w =
      w.2 * ψ p ^ 4 + 4 * p.2 * ψ p ^ 3 * fderiv ℝ ψ p w := by
    change fderiv ℝ (fun q : QuotientPoint => q.2 * ψ q ^ 4) p w = _
    rw [fderiv_fun_mul differentiableAt_snd hPow, fderiv_fun_pow 4 hd, fderiv_snd]
    norm_num [_root_.add_apply, _root_.smul_apply, smul_eq_mul, nsmul_eq_mul]
    ring
  have hWeighted (V : QuotientPoint → ℝ) (hV : DifferentiableAt ℝ V p) (w : QuotientPoint) :
      fderiv ℝ (stationMomentumScale ψ * V) p w =
        (D p)⁻¹ * fderiv ℝ V p w + V p * (fderiv ℝ D p w * (-(D p ^ 2)⁻¹)) := by
    rw [fderiv_mul hScale.differentiableAt hV, hScale.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, stationMomentumScale, one_div, D]
  refine ⟨hScale.differentiableAt.mul hT, hScale.differentiableAt.mul hR,?_⟩
  rw [hWeighted T hT (0,1), hWeighted R hR (1,0), hDen (0,1), hDen (1,0)]
  dsimp only [D]
  field_simp [hr.ne',hψ.ne',hN.ne']
  ring

end QG.Scalar.Fields
