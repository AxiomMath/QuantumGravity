import QG.Scalar.Measurements.NullFaces.MasterFields.StationJointFamily

noncomputable section
open Filter Set
open scoped ContDiff Topology
namespace QG.Scalar.Fields
open ScalarModel ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem flight_frame_ward_ratio {y : Param × ℝ} {p : QuotientPoint} (hp : 0 < p.2)
    {k d : StationJointPoint → ℝ} (hk : ContDiffAt ℝ ∞ k (y,p)) (hd : ContDiffAt ℝ ∞ d (y,p))
    {K V : QuotientPoint → ℝ}
    (hK : ∀ᶠ q in 𝓝 p, K q = k (y,q))
    (hV : ∀ᶠ q in 𝓝 p, V q = q.2+q.2^3*d (y,q)) :
    fderiv ℝ K p (0,1) = fderiv ℝ k (y,p) (0,0,1) ∧
    fderiv ℝ (fun q : QuotientPoint => K q / q.2^2) p (0,1) =
      fderiv ℝ k (y,p) (0,0,1) * (p.2⁻¹)^2 - 2*k (y,p)*(p.2⁻¹)^3 ∧
    fderiv ℝ (fun q : QuotientPoint => V q / q.2) p (0,1) =
      2*p.2*d (y,p)+p.2^2*fderiv ℝ d (y,p) (0,0,1) := by
  let I := ContinuousLinearMap.inr ℝ (Param × ℝ) QuotientPoint
  let s := ContinuousLinearMap.snd ℝ ℝ ℝ
  let k' := (fderiv ℝ k (y,p)).comp I
  let d' := (fderiv ℝ d (y,p)).comp I
  have hEmbed := hasFDerivAt_prodMk_right (𝕜 := ℝ) y p
  have hkSlice : HasFDerivAt (fun q => k (y,q)) k' p :=
    (hk.differentiableAt (by simp)).hasFDerivAt.comp p hEmbed
  have hdSlice : HasFDerivAt (fun q => d (y,q)) d' p :=
    (hd.differentiableAt (by simp)).hasFDerivAt.comp p hEmbed
  have hs : HasFDerivAt (fun q : QuotientPoint => q.2) s p := hasFDerivAt_snd (p := p)
  have hsEval : s (0,1) = 1 := rfl
  have hkEval : k' (0,1) = fderiv ℝ k (y,p) (0,0,1) := rfl
  have hdEval : d' (0,1) = fderiv ℝ d (y,p) (0,0,1) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [(hkSlice.congr_of_eventuallyEq hK).fderiv, hkEval]
  · have hInverse : HasFDerivAt (fun q : QuotientPoint => q.2⁻¹) (-(p.2^2)⁻¹ • s) p :=
      (hasDerivAt_inv hp.ne').comp_hasFDerivAt p hs
    have hRatioEq : (fun q : QuotientPoint => K q / q.2^2) =ᶠ[𝓝 p]
        (fun q : QuotientPoint => k (y,q) * (q.2⁻¹)^2) :=
      hK.mono fun q hq => by
        change K q / q.2^2 = k (y,q) * (q.2⁻¹)^2
        rw [hq, div_eq_mul_inv, inv_pow]
    have hRatio := (hkSlice.fun_mul (hInverse.pow 2)).congr_of_eventuallyEq hRatioEq
    rw [hRatio.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul,
      Nat.reduceSub, pow_one, two_nsmul, inv_pow, hsEval, hkEval, mul_one]
    ring
  · have hPositive : ∀ᶠ q : QuotientPoint in 𝓝 p, 0 < q.2 :=
      continuous_snd.continuousAt.eventually (Ioi_mem_nhds hp)
    have hRatioEq : (fun q : QuotientPoint => V q / q.2) =ᶠ[𝓝 p]
        (fun q : QuotientPoint => 1 + q.2^2 * d (y,q)) := by
      filter_upwards [hV, hPositive] with q hq hpos
      rw [hq]
      field_simp [hpos.ne']
    have hRatio := (((hs.pow 2).fun_mul hdSlice).const_add 1).congr_of_eventuallyEq hRatioEq
    rw [hRatio.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul,
      Nat.reduceSub, pow_one, two_nsmul, hsEval, hdEval, mul_one]
    ring

end QG.Scalar.Fields
