import QG.Scalar.Measurements.Stations.AngularModes.StationAngularSymbol
import QG.Scalar.Measurements.NullFaces.Flux.PatchLocality
import QG.Geometry.Constraints.Momentum

/-! The angular Laplacian on an amplitude times a real phase. -/

noncomputable section

open Filter QG.ScalarModel
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The coefficient of the phase-shifted cosine after application of the angular Laplacian,
with the overall scale of the phase factored out. -/
def stationAngularTransport (A f : Function3) (x : Space3) : ℝ :=
  A x * QG.Scalar.Laboratory.angularLaplace f x +
    (∑ i : Axis, ∑ k : Axis, x i * x k *
      (partialD A i x * partialD f k x + partialD A k x * partialD f i x)) -
    ∑ i : Axis, 2 * partialD A i x * partialD f i x

private theorem partial_add {F G : Function3} {x : Space3}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) (i : Axis) :
    partialD (fun y => F y + G y) i x = partialD F i x + partialD G i x := by
  simp only [partialD, fderiv_fun_add hF hG, add_apply]

private theorem partial_diff {F : Function3} {x : Space3}
    (hF : ContDiffAt ℝ ∞ F x) (i : Axis) :
    DifferentiableAt ℝ (partialD F i) x := by
  have hPartial : ContDiffAt ℝ 1 (partialD F i) x :=
    (hF.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiffAt_const
  exact hPartial.differentiableAt one_ne_zero

theorem stationAngularTransport_formula {A f : Function3} {x : Space3}
    (hA : ContDiffAt ℝ ∞ A x) (hf : ContDiffAt ℝ ∞ f x) (R θ : ℝ) :
    QG.Scalar.Laboratory.angularLaplace (fun y => A y * Real.cos (R * f y + θ)) x =
      (QG.Scalar.Laboratory.angularLaplace A x + R^2 * stationAngularSymbol f x * A x) *
          Real.cos (R*f x + θ) +
        R * stationAngularTransport A f x * Real.cos (R*f x + θ + Real.pi/2) := by
  let g (y : Space3) := Real.cos (R * f y + θ)
  let s (y : Space3) := -Real.sin (R * f y + θ)
  let w (y : Space3) := A y * g y
  have hCos {y : Space3} (hy : DifferentiableAt ℝ f y) (i : Axis) :
      partialD g i y = (R * partialD f i y) * s y := by
    have hDeriv := ((hy.hasFDerivAt.const_mul R).add_const θ).cos
    change HasFDerivAt g _ y at hDeriv
    rw [partialD, hDeriv.fderiv]
    simp only [smul_apply, smul_eq_mul, s, partialD]
    ring
  have hSin {y : Space3} (hy : DifferentiableAt ℝ f y) (i : Axis) :
      partialD s i y = -(R * partialD f i y) * g y := by
    have hDeriv := ((hy.hasFDerivAt.const_mul R).add_const θ).sin.neg
    change HasFDerivAt s _ y at hDeriv
    rw [partialD, hDeriv.fderiv]
    simp only [neg_apply, smul_apply, smul_eq_mul, g, partialD]
    ring
  have hFirst {y : Space3} (hyA : DifferentiableAt ℝ A y)
      (hyf : DifferentiableAt ℝ f y) (i : Axis) :
      partialD w i y = partialD A i y * g y + A y * (R * partialD f i y * s y) := by
    have hyG : DifferentiableAt ℝ g y := ((hyf.const_mul R).add_const θ).cos
    change partialD (fun z => A z * g z) i y = _
    rw [QG.Geometry.partialD_mul hyA hyG, hCos hyf, add_comm, mul_comm (g y)]
  have hDiffA : DifferentiableAt ℝ A x := hA.differentiableAt (by simp)
  have hDiffF : DifferentiableAt ℝ f x := hf.differentiableAt (by simp)
  have hDiffG : DifferentiableAt ℝ g x := ((hDiffF.const_mul R).add_const θ).cos
  have hDiffS : DifferentiableAt ℝ s x := ((hDiffF.const_mul R).add_const θ).sin.neg
  have hSecond (i k : Axis) :
      partialD (partialD w i) k x =
        (partialD (partialD A i) k x - R^2 * partialD f i x * partialD f k x * A x) * g x +
        R * (partialD A i x * partialD f k x + partialD A k x * partialD f i x +
          A x * partialD (partialD f i) k x) * s x := by
    have hNearA : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 A y :=
      (hA.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
    have hNearF : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 f y :=
      (hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
    have hNear : partialD w i =ᶠ[𝓝 x]
        (fun y => partialD A i y * g y + A y * (R * partialD f i y * s y)) := by
      filter_upwards [hNearA, hNearF] with y hyA hyf
      exact hFirst (hyA.differentiableAt one_ne_zero) (hyf.differentiableAt one_ne_zero) i
    have hGerm := congrArg (fun D : Space3 →L[ℝ] ℝ => D (axis k)) (hNear.fderiv_eq (𝕜 := ℝ))
    change partialD (partialD w i) k x =
      partialD (fun y => partialD A i y * g y + A y * (R * partialD f i y * s y)) k x at hGerm
    have hDA := partial_diff hA i
    have hDR : DifferentiableAt ℝ (fun y => R * partialD f i y) x :=
      (partial_diff hf i).const_mul R
    have hRS : DifferentiableAt ℝ (fun y => R * partialD f i y * s y) x := hDR.mul hDiffS
    have hT₁ : DifferentiableAt ℝ (fun y => partialD A i y * g y) x := hDA.mul hDiffG
    have hT₂ : DifferentiableAt ℝ (fun y => A y * (R * partialD f i y * s y)) x := hDiffA.mul hRS
    rw [hGerm, partial_add hT₁ hT₂,
      QG.Geometry.partialD_mul hDA hDiffG, QG.Geometry.partialD_mul hDiffA hRS,
      QG.Geometry.partialD_mul hDR hDiffS, QG.Geometry.partialD_scale,
      hCos hDiffF, hSin hDiffF]
    ring
  have hLaplace : QG.Scalar.Laboratory.angularLaplace w x =
      (QG.Scalar.Laboratory.angularLaplace A x + R^2 * stationAngularSymbol f x * A x) * g x +
        R * stationAngularTransport A f x * s x := by
    simp only [QG.Scalar.Laboratory.angularLaplace, grad2, stationAngularSymbol, stationAngularTransport, hSecond,
      hFirst hDiffA hDiffF, Fin.sum_univ_three]
    ring
  simpa only [w, g, s, Real.cos_add_pi_div_two] using hLaplace

end QG.Scalar.Measurements.Stations
