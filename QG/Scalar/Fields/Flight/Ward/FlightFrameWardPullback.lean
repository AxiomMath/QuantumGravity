import QG.ScalarModel.NullFace

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192

theorem flight_frame_ward_pullback {Q : QuotientPoint → QuotientPoint}
    {p : QuotientPoint} (hQ : ContDiffAt ℝ ∞ Q p)
    (hJ : Function.Surjective (fderiv ℝ Q p)) {f : QuotientPoint → ℝ}
    (hf : DifferentiableAt ℝ (f ∘ Q) p) :
    DifferentiableAt ℝ f (Q p) ∧ ∀ {u v}, fderiv ℝ Q p u = v →
      fderiv ℝ f (Q p) v = fderiv ℝ (f ∘ Q) p u := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hDiffQ := hQ.differentiableAt hn
  have hInj : Function.Injective (fderiv ℝ Q p) :=
    (LinearMap.injective_iff_surjective (f := (fderiv ℝ Q p).toLinearMap)).mpr hJ
  let J : QuotientPoint ≃L[ℝ] QuotientPoint :=
    ContinuousLinearEquiv.ofBijective (fderiv ℝ Q p)
      (LinearMap.ker_eq_bot.mpr hInj) (LinearMap.range_eq_top.mpr hJ)
  have hDerivQ : HasFDerivAt Q (J : QuotientPoint →L[ℝ] QuotientPoint) p := by
    simpa only [J, ContinuousLinearEquiv.coe_ofBijective] using hDiffQ.hasFDerivAt
  let R := hQ.localInverse hDerivQ hn
  have hR : R (Q p) = p := hQ.localInverse_apply_image hDerivQ hn
  have hDiffR : DifferentiableAt ℝ R (Q p) :=
    (hQ.to_localInverse hDerivQ hn).differentiableAt hn
  have hRight : ∀ᶠ y in 𝓝 (Q p), Q (R y) = y :=
    (hQ.hasStrictFDerivAt' hDerivQ hn).eventually_right_inverse
  have hAtImage : DifferentiableAt ℝ (f ∘ Q) (R (Q p)) := hR.symm ▸ hf
  have hComp := hAtImage.comp (Q p) hDiffR
  have hPullback : DifferentiableAt ℝ f (Q p) :=
    hComp.congr_of_eventuallyEq (hRight.mono fun _ hy => (congrArg f hy).symm)
  refine ⟨hPullback, ?_⟩
  intro u v huv
  have hChain : fderiv ℝ (f ∘ Q) p =
      (fderiv ℝ f (Q p)).comp (fderiv ℝ Q p) :=
    fderiv_comp (f := Q) (x := p) hPullback hDiffQ
  rw [hChain, ContinuousLinearMap.comp_apply, huv]

end QG.Scalar.Fields
