import QG.Scalar.Measurements.Stations.Variation.StationMomentumProjection

/-! The weighted original-chart momentum coefficients on the initial slice. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped Classical ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

def stationMomentumScale (ψ : QuotientPoint → ℝ) (p : QuotientPoint) : ℝ :=
  1 / (p.2 * ψ p ^ 4)

theorem stationMomentum_coefficients
    (H : Harmonics) (m : ModeIndex) (hm : m.type = .odd)
    (h : Metric4) {O : Set ℝ} (hO : IsOpen O) (h₀ : (0:ℝ) ∈ O)
    (hs : ∀ i j, ContDiffOn ℝ 1 (fun z => h z i j) (Prod.fst ⁻¹' O))
    (ψ : QuotientPoint → ℝ) {r : ℝ} (hr : 0 < r)
    (hψ : DifferentiableAt ℝ ψ (0,r)) (hp : 0 < ψ (0,r))
    (ht : fderiv ℝ ψ (0,r) (1,0) = 0)
    (V : Vector3)
    (hV : ∀ s : ℝ, 0 < s → ∀ n : Angle, ∀ j : Axis,
      h (0,s • n.val) 0 j.succ = ψ (0,s)^4 * V j (s • n.val))
    {B : ℝ} (hB : HasDerivAt (fun s => (∫ n : Angle, ∑ j : Axis,
      V j (s • n.val) * oddCurl (H.atMode m) n.val j ∂solid) / (s * angular m)) B r) :
    let T := stationMomentumScale ψ * stationMomentumTemporal H m h
    let R := stationMomentumScale ψ * stationMomentumRadial H m h
    let U : Metric3 := fun x => Matrix.of fun i j =>
      d4 (fun z => h z i.succ j.succ) 0 (0,x)
    DifferentiableAt ℝ T (0,r) ∧ DifferentiableAt ℝ R (0,r) ∧
      fderiv ℝ T (0,r) (0,1) - fderiv ℝ R (0,r) (1,0) =
        B - stationChangeMixed H m U r / (r * ψ (0,r)^4) := by
  intro T R U
  obtain ⟨hTemporal,hRadial,hProjection⟩ := stationMomentum_projection H m hm h hO h₀ hs r
  have hDen : DifferentiableAt ℝ (fun p : QuotientPoint => p.2 * ψ p ^ 4) (0,r) :=
    differentiableAt_snd.mul (hψ.pow 4)
  have hNe : r * ψ (0,r)^4 ≠ 0 := mul_ne_zero hr.ne' (pow_ne_zero _ hp.ne')
  have hScale : DifferentiableAt ℝ (stationMomentumScale ψ) (0,r) := by
    unfold stationMomentumScale
    simpa only [one_div] using hDen.fun_inv hNe
  have hTD : DifferentiableAt ℝ T (0,r) := hScale.mul hTemporal
  have hRD : DifferentiableAt ℝ R (0,r) := hScale.mul hRadial
  have hTime : HasDerivAt (fun t : ℝ => (t,r)) (1,0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 r)
  have hRadius : HasDerivAt (fun s : ℝ => ((0 : ℝ),s)) (0,1) r :=
    (hasDerivAt_const r (0 : ℝ)).prodMk (hasDerivAt_id r)
  have hψRadius := hψ.hasFDerivAt.comp_hasDerivAt_of_eq r hRadius rfl
  have hGerm : (fun s => T (0,s)) =ᶠ[𝓝 r]
      (fun s => (∫ n : Angle, ∑ j : Axis,
        V j (s • n.val) * oddCurl (H.atMode m) n.val j ∂solid) / (s * angular m)) := by
    filter_upwards [Ioi_mem_nhds hr, hψRadius.continuousAt.eventually_ne hp.ne'] with s hs hn
    have hsPos : 0 < s := hs
    have hPowerNe : ψ (0,s)^4 ≠ 0 := pow_ne_zero 4 hn
    have hFactor : stationMomentumScale ψ (0,s) * ψ (0,s)^4 = 1 / s := by
      simp only [stationMomentumScale, one_div, _root_.mul_inv_rev]
      rw [mul_comm ((ψ (0,s)^4)⁻¹), mul_assoc, inv_mul_cancel₀ hPowerNe, mul_one]
    have hIntegrand (n : Angle) :
        (∑ j : Axis, h (0,s • n.val) 0 j.succ * oddCurl (H.atMode m) n.val j) =
          ψ (0,s)^4 * ∑ j : Axis, V j (s • n.val) * oddCurl (H.atMode m) n.val j := by
      simp only [hV s hsPos n, mul_assoc, Finset.mul_sum]
    change stationMomentumScale ψ (0,s) * stationMomentumTemporal H m h (0,s) = _
    rw [stationMomentumTemporal, integral_congr_ae (.of_forall hIntegrand), integral_const_mul,
      ← mul_div_assoc, ← mul_assoc, hFactor]
    simp only [div_eq_mul_inv, one_mul, _root_.mul_inv_rev]
    ring
  have hTLine := hTD.hasFDerivAt.comp_hasDerivAt_of_eq r hRadius rfl
  have hTJet : fderiv ℝ T (0,r) (0,1) = B :=
    hTLine.unique (hB.congr_of_eventuallyEq hGerm)
  have hψTime : HasDerivAt (fun t : ℝ => ψ (t,r)) 0 0 := by
    have hLine := hψ.hasFDerivAt.comp_hasDerivAt 0 hTime
    change HasDerivAt (fun t : ℝ => ψ (t,r)) (fderiv ℝ ψ (0,r) (1,0)) 0 at hLine
    rwa [ht] at hLine
  have hDenTime : HasDerivAt (fun t : ℝ => r * ψ (t,r) ^ 4) 0 0 := by
    simpa only [mul_zero] using (hψTime.fun_pow 4).const_mul r
  have hScaleTime : HasDerivAt (fun t : ℝ => stationMomentumScale ψ (t,r)) 0 0 := by
    simpa only [stationMomentumScale, one_div, neg_zero, zero_div] using hDenTime.fun_inv hNe
  have hRawTime : HasDerivAt (fun t : ℝ => stationMomentumRadial H m h (t,r))
      (stationChangeMixed H m U r) 0 := by
    have hLine := hRadial.hasFDerivAt.comp_hasDerivAt 0 hTime
    have hRate : fderiv ℝ (stationMomentumRadial H m h) (0,r) (1,0) =
        stationChangeMixed H m U r := hProjection
    change HasDerivAt (fun t : ℝ => stationMomentumRadial H m h (t,r)) _ 0 at hLine
    rwa [hRate] at hLine
  have hRTime : HasDerivAt (fun t : ℝ => R (t,r))
      (stationChangeMixed H m U r / (r * ψ (0,r)^4)) 0 := by
    simpa only [zero_mul, zero_add, R, Pi.mul_apply, stationMomentumScale,
      one_div_mul_eq_div] using hScaleTime.fun_mul hRawTime
  have hRLine := hRD.hasFDerivAt.comp_hasDerivAt 0 hTime
  exact ⟨hTD, hRD, congrArg₂ (· - ·) hTJet (hRLine.unique hRTime)⟩

end QG.Scalar.Measurements.Stations
