import QG.Scalar.Measurements.Survey.Launches.PilotGrazingOddTensor
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingModulate
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingLiteralTensorFourier

/-! Linear combinations in the unrestricted odd tensor formula, and the exact
annular identification for a compact scalar. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set QG.ScalarModel QG.Scalar.Laboratory.NativePilotAdmission
open scoped ContDiff SchwartzMap Topology
open private polynomial_zero_off from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingLiteralTensorFourier

set_option autoImplicit false

theorem pilotGrazingPolynomialLinear (i j : Axis)
    {f g : Space3 → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (a b : ℂ) :
    grazingPolynomialTensor i j (fun x => a*f x + b*g x) =
      fun x => a*grazingPolynomialTensor i j f x + b*grazingPolynomialTensor i j g x := by
  have h : ContDiff ℝ ∞ (fun x => a*f x + b*g x) :=
    (contDiff_const.mul hf).add (contDiff_const.mul hg)
  refine Continuous.ext_on (dense_compl_singleton (0 : Space3))
    ((pilotGrazingOddTensor h).smooth i j).continuous
    ((continuous_const.mul ((pilotGrazingOddTensor hf).smooth i j).continuous).add
      (continuous_const.mul ((pilotGrazingOddTensor hg).smooth i j).continuous)) ?_
  intro x hx
  have hn := norm_pos_iff.mpr (show x ≠ 0 from hx)
  let χ : ContDiffBump (0 : Space3) := ⟨‖x‖/4,‖x‖/2,by positivity,by linarith⟩
  have hχ : χ.rOut < ‖x‖ := half_lt_self hn
  dsimp only
  rw [← grazingCartesianTensor_eq_polynomial_on_annulus χ h hχ,
      ← grazingCartesianTensor_eq_polynomial_on_annulus χ hf hχ,
      ← grazingCartesianTensor_eq_polynomial_on_annulus χ hg hχ]
  exact congrFun (grazingCartesianTensor_linear χ i j hf hg a b) x

theorem pilotGrazingPolynomialModulate (i j : Axis) (l : ℝ) (y p : Space3)
    (f g : 𝓢(Space3, ℂ)) (a b : ℂ) (x : Space3) :
    grazingPolynomialTensor i j (pilotGrazingModulate l y p (a • f + b • g)) x =
    a * grazingPolynomialTensor i j (pilotGrazingModulate l y p f) x +
    b * grazingPolynomialTensor i j (pilotGrazingModulate l y p g) x := by
  have h : pilotGrazingModulate l y p (a • f + b • g) = fun z =>
      a * pilotGrazingModulate l y p f z + b * pilotGrazingModulate l y p g z := by
    funext z
    simp only [pilotGrazingModulate, add_apply, smul_apply, smul_eq_mul]
    ring
  rw [h]
  exact congrFun (pilotGrazingPolynomialLinear i j (pilotGrazingModulate_smooth ..)
    (pilotGrazingModulate_smooth ..) a b) x

theorem pilotGrazingPolynomialCompact (χ : ContDiffBump (0 : Space3))
    {f : Space3 → ℂ} (hf : ContDiff ℝ ∞ f) (hAnn : ∀ x ∈ tsupport f, χ.rOut < ‖x‖)
    (i j : Axis) : grazingCartesianTensor χ i j f = grazingPolynomialTensor i j f := by
  funext x
  by_cases hx : x ∈ tsupport f
  · exact grazingCartesianTensor_eq_polynomial_on_annulus χ hf (hAnn x hx) i j
  · have hZero : ∀ z ∉ tsupport f, f z = 0 := fun _ hz => image_eq_zero_of_notMem_tsupport hz
    rw [grazingCartesianTensor_zero_off χ i j (isClosed_tsupport f) hZero x hx,
      polynomial_zero_off (isClosed_tsupport f) hZero i j x hx]

end QG.Scalar.Measurements.Stations
