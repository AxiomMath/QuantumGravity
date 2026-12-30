import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingSchwartzFourier

/-! The physical Fourier image of the literal odd polynomial tensor is a
pure tangential symmetrized angular derivative with its exact normalization. -/

noncomputable section

open scoped ContDiff LineDeriv SchwartzMap

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel
open private angular_0 angular_1 angular_2 from QG.Scalar.Measurements.Survey.Apparatus.PilotOddCartesian
open private radiusSquare_D from QG.Scalar.Measurements.Survey.Apparatus.PilotOddAngularIdentity
open private angularProjection from QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTensor
open private projectedGradient proj_annulus from QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTTIdentity

set_option autoImplicit false
set_option maxHeartbeats 3000000

local notation "Schwartz" => 𝓢(Space3, ℂ)

private def schwartzAngular (i : Axis) (f : Schwartz) : Schwartz :=
  ![grazingSchwartzX 1 (grazingSchwartzD 2 f) - grazingSchwartzX 2 (grazingSchwartzD 1 f),
    grazingSchwartzX 2 (grazingSchwartzD 0 f) - grazingSchwartzX 0 (grazingSchwartzD 2 f),
    grazingSchwartzX 0 (grazingSchwartzD 1 f) - grazingSchwartzX 1 (grazingSchwartzD 0 f)] i

private def schwartzEulerShift (f : Schwartz) : Schwartz :=
  (2 : ℂ) • f + ∑ i : Axis, grazingSchwartzX i (grazingSchwartzD i f)

private def schwartzLaplace (f : Schwartz) : Schwartz :=
  ∑ i : Axis, grazingSchwartzD i (grazingSchwartzD i f)

@[simp] private theorem schwartzAngular_apply (i : Axis) (f : Schwartz) (k : Space3) :
    schwartzAngular i f k = grazingAngular i f k := by
  fin_cases i <;> simp [schwartzAngular, angular_0, angular_1, angular_2]

private theorem schwartzEulerShift_apply (f : Schwartz) (k : Space3) :
    schwartzEulerShift f k = grazingEulerShift f k := by
  simp [schwartzEulerShift, grazingEulerShift, grazingEuler, smul_eq_mul]

private theorem schwartzLaplace_apply (f : Schwartz) (k : Space3) :
    schwartzLaplace f k = grazingLaplace f k := by
  unfold schwartzLaplace grazingLaplace
  rfl

def grazingSchwartzTensor (i j : Axis) (f : Schwartz) : Schwartz :=
  grazingSchwartzD i (schwartzAngular j (schwartzEulerShift f)) +
    grazingSchwartzD j (schwartzAngular i (schwartzEulerShift f)) -
    (grazingSchwartzX i (schwartzAngular j (schwartzLaplace f)) +
      grazingSchwartzX j (schwartzAngular i (schwartzLaplace f)))

@[simp] theorem grazingSchwartzTensor_apply (i j : Axis) (f : Schwartz) (k : Space3) :
    grazingSchwartzTensor i j f k = grazingPolynomialTensor i j f k := by
  have hEuler : (schwartzEulerShift f : Space3 → ℂ) = grazingEulerShift f :=
    funext (schwartzEulerShift_apply f)
  have hLaplace : (schwartzLaplace f : Space3 → ℂ) = grazingLaplace f :=
    funext (schwartzLaplace_apply f)
  have hAngular (i : Axis) (u : Schwartz) :
      (schwartzAngular i u : Space3 → ℂ) = grazingAngular i u :=
    funext (schwartzAngular_apply i u)
  simp [grazingSchwartzTensor, grazingPolynomialTensor, hAngular, hEuler, hLaplace]

private theorem fourier_XD (i j : Axis) (f : Schwartz) (k : Space3) :
    grazingComplexFourier (grazingSchwartzX i (grazingSchwartzD j f)) k =
      -(grazingCoordinate j k * grazingD i (grazingComplexFourier f) k +
        (if j = i then 1 else 0) * grazingComplexFourier f k) := by
  rw [grazingComplexFourier_X, grazingComplexFourier_D]
  simp only [grazingSchwartzD, LineDeriv.lineDerivOp_smul, smul_smul, ← pow_two, Complex.I_sq,
    neg_one_smul, neg_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  change -grazingD i (grazingSchwartzX j (grazingComplexFourier f)) k = _
  rw [show (grazingSchwartzX j (grazingComplexFourier f) : Space3 → ℂ) =
      fun x => grazingCoordinate j x * grazingComplexFourier f x from funext (grazingSchwartzX_apply _ _),
    grazingD_mul i (grazingCoordinate_smooth j) ((grazingComplexFourier f).smooth ⊤), grazingD_coordinate]
  ring

theorem grazingComplexFourier_angular (i : Axis) (f : Schwartz) :
    grazingComplexFourier (schwartzAngular i f) = schwartzAngular i (grazingComplexFourier f) := by
  ext k
  fin_cases i <;>
    simp [schwartzAngular, map_sub, fourier_XD] <;> ring

private theorem fourier_eulerShift (f : Schwartz) :
    (grazingComplexFourier (schwartzEulerShift f) : Space3 → ℂ) =
      fun k => -grazingComplexFourier f k - grazingEuler (grazingComplexFourier f) k := by
  funext k
  simp [schwartzEulerShift, grazingEuler, Fin.sum_univ_three, fourier_XD, smul_eq_mul]
  ring

private theorem fourier_laplace (f : Schwartz) :
    (grazingComplexFourier (schwartzLaplace f) : Space3 → ℂ) =
      fun k => -grazingRadiusSquare k * grazingComplexFourier f k := by
  funext k
  simp [schwartzLaplace, grazingComplexFourier_D, grazingRadiusSquare,
    Fin.sum_univ_three, smul_eq_mul]
  linear_combination (grazingComplexFourier f k) * (grazingCoordinate 0 k ^ 2 +
    grazingCoordinate 1 k ^ 2 + grazingCoordinate 2 k ^ 2) * Complex.I_sq

private theorem fourier_angular_eulerShift (j : Axis) (f : Schwartz) :
    (grazingComplexFourier (schwartzAngular j (schwartzEulerShift f)) : Space3 → ℂ) =
      fun k => -(grazingAngular j (grazingComplexFourier f) k +
        grazingEuler (grazingAngular j (grazingComplexFourier f)) k) := by
  let F := grazingComplexFourier f
  have hA (i : Axis) (g : Schwartz) :
      (schwartzAngular i g : Space3 → ℂ) = grazingAngular i g :=
    funext (schwartzAngular_apply i g)
  have hneg (g : Space3 → ℂ) : grazingAngular j (fun k => -g k) =
      fun k => -grazingAngular j g k := by
    funext k
    simp only [grazingAngular, grazingD_neg, mul_neg, Finset.sum_neg_distrib]
  rw [grazingComplexFourier_angular, hA, fourier_eulerShift]
  change grazingAngular j (fun k => -F k - grazingEuler F k) = _
  rw [show (fun k => -F k - grazingEuler F k) = fun k => -(F k + grazingEuler F k)
      from funext (fun k => by ring), hneg, grazingAngular_add j (F.smooth ⊤)
      (grazingEuler_smooth (F.smooth ⊤)), grazingAngular_euler (F.smooth ⊤)]

private theorem fourier_angular_laplace (j : Axis) (f : Schwartz) :
    (grazingComplexFourier (schwartzAngular j (schwartzLaplace f)) : Space3 → ℂ) =
      fun k => -grazingRadiusSquare k * grazingAngular j (grazingComplexFourier f) k := by
  have hA (i : Axis) (g : Schwartz) :
      (schwartzAngular i g : Space3 → ℂ) = grazingAngular i g :=
    funext (schwartzAngular_apply i g)
  rw [grazingComplexFourier_angular, hA, fourier_laplace,
    grazingAngular_mul j (grazingRadiusSquare_smooth.neg) ((grazingComplexFourier f).smooth ⊤)]
  have hR : grazingAngular j (fun k => -grazingRadiusSquare k) = fun _ => 0 := by
    funext k
    have h : grazingAngular j (fun k => -grazingRadiusSquare k) k =
        -grazingAngular j grazingRadiusSquare k := by
      simp only [grazingAngular, grazingD_neg, mul_neg, Finset.sum_neg_distrib]
    rw [h, grazingAngular_radiusSquare, neg_zero]
  simp [hR]

private theorem fourier_tensor_entries (i j : Axis) (f : Schwartz) (k : Space3) :
    let B (j : Axis) := grazingAngular j (grazingComplexFourier f)
    grazingComplexFourier (grazingSchwartzTensor i j f) k = Complex.I *
      (grazingRadiusSquare k * (grazingD i (B j) k + grazingD j (B i) k) -
        (grazingCoordinate i k * (grazingEuler (B j) k - B j k) +
          grazingCoordinate j k * (grazingEuler (B i) k - B i k))) := by
  dsimp only
  let B (j : Axis) := grazingAngular j (grazingComplexFourier f)
  have hB (i : Axis) : ContDiff ℝ ∞ (B i) := grazingAngular_smooth ((grazingComplexFourier f).smooth ⊤) i
  simp only [grazingSchwartzTensor, map_add, map_sub, grazingComplexFourier_D,
    grazingComplexFourier_X, add_apply, sub_apply, smul_apply, smul_eq_mul,
    grazingSchwartzX_apply, grazingSchwartzD_apply]
  simp_rw [fourier_angular_laplace, fourier_angular_eulerShift]
  change Complex.I * (grazingCoordinate i k * (-(B j k + grazingEuler (B j) k))) +
      Complex.I * (grazingCoordinate j k * (-(B i k + grazingEuler (B i) k))) -
      (Complex.I * grazingD i (fun y => -grazingRadiusSquare y * B j y) k +
        Complex.I * grazingD j (fun y => -grazingRadiusSquare y * B i y) k) =
    Complex.I * (grazingRadiusSquare k * (grazingD i (B j) k + grazingD j (B i) k) -
      (grazingCoordinate i k * (grazingEuler (B j) k - B j k) +
        grazingCoordinate j k * (grazingEuler (B i) k - B i k)))
  simp only [grazingD_mul _ (grazingRadiusSquare_smooth.neg) (hB _),
    grazingD_neg, radiusSquare_D]
  ring

/-- Exact transform of the odd tensor before any norm estimate, cutoff, Gram correction or
radial half-power multiplier. The two screen projections act on the same momentum k as the
physical Fourier components. -/
theorem grazingComplexFourier_tensor (i j : Axis) (f : Schwartz) {k : Space3} (hk : k ≠ 0) :
    grazingComplexFourier (grazingSchwartzTensor i j f) k =
      Complex.I * grazingRadiusSquare k * ∑ a : Axis, ∑ b : Axis,
        (Project k i a : ℂ) * (Project k j b : ℂ) *
          (grazingD a (grazingAngular b (grazingComplexFourier f)) k +
            grazingD b (grazingAngular a (grazingComplexFourier f)) k) := by
  let B (j : Axis) := grazingAngular j (grazingComplexFourier f)
  have hB (i : Axis) : ContDiff ℝ ∞ (B i) := grazingAngular_smooth ((grazingComplexFourier f).smooth ⊤) i
  let χ : ContDiffBump (0 : Space3) :=
    ⟨‖k‖/4, ‖k‖/2, by positivity, by have := norm_pos_iff.mpr hk; linarith⟩
  have hχ : χ.rOut < ‖k‖ := by dsimp only [χ]; have := norm_pos_iff.mpr hk; linarith
  have hP (i j : Axis) : (angularProjection χ i j k : ℂ) = (Project k i j : ℂ) := by
    rw [proj_annulus χ hχ.le, grazingRadiusSquare_eq_norm]
    by_cases hij : i = j <;> simp [Project, kr, grazingCoordinate, div_eq_mul_inv, hij] <;> ring
  have hproj := projectedGradient B hB
    (grazingAngular_radial_zero (grazingComplexFourier f)) χ hχ i j
  simp_rw [hP] at hproj
  rw [fourier_tensor_entries]
  change _ = Complex.I * grazingRadiusSquare k * ∑ a : Axis, ∑ b : Axis,
    (Project k i a : ℂ) * (Project k j b : ℂ) *
      (grazingD a (B b) k + grazingD b (B a) k)
  rw [hproj]
  have hR : grazingRadiusSquare k ≠ 0 := by
    rw [grazingRadiusSquare_eq_norm]
    exact Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_pos_iff.mpr hk).ne')
  field_simp
  ring

end QG.Scalar.Laboratory.NativePilotAdmission
