import QG.Scalar.Measurements.Survey.Apparatus.PilotOddCartesian

/-! The exact angular Laplacian and Euler commutation identities used
to convert the annular operator to a polynomial Cartesian tensor. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel
open private angular_0 angular_1 angular_2 d20 d21 d10 from QG.Scalar.Measurements.Survey.Apparatus.PilotOddCartesian

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def grazingRadiusSquare (x : Space3) : ℂ := ∑ i : Axis, grazingCoordinate i x ^ 2

@[fun_prop] theorem grazingRadiusSquare_smooth : ContDiff ℝ ∞ grazingRadiusSquare :=
  ContDiff.sum fun i _ => (grazingCoordinate_smooth i).pow _

theorem grazingRadiusSquare_eq_norm (x : Space3) : grazingRadiusSquare x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [grazingRadiusSquare, grazingCoordinate]

theorem grazingAngular_add (i : Axis) {f g : Space3 → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    grazingAngular i (fun y => f y + g y) = fun x => grazingAngular i f x + grazingAngular i g x := by
  funext x
  simp only [grazingAngular, grazingD_add _ hf hg, mul_add, Finset.sum_add_distrib]

theorem grazingAngular_sub (i : Axis) {f g : Space3 → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    grazingAngular i (fun y => f y - g y) = fun x => grazingAngular i f x - grazingAngular i g x := by
  funext x
  simp only [grazingAngular, grazingD_sub _ hf hg, mul_sub, Finset.sum_sub_distrib]

theorem grazingAngular_mul (i : Axis) {f g : Space3 → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    grazingAngular i (fun y => f y * g y) =
      fun x => f x * grazingAngular i g x + g x * grazingAngular i f x := by
  funext x
  simp only [grazingAngular, grazingD_mul _ hf hg, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by ring)
    (Finset.sum_congr rfl fun _ _ => by ring)

theorem grazingAngular_const (i : Axis) (a : ℂ) :
    grazingAngular i (fun _ => a) = fun _ => 0 := by
  funext x
  simp [grazingAngular, grazingD_const]

private theorem radiusSquare_D (i : Axis) (x : Space3) :
    grazingD i grazingRadiusSquare x = 2 * grazingCoordinate i x := by
  unfold grazingRadiusSquare
  fin_cases i <;> norm_num <;> simp (disch := first | assumption | fun_prop)
    [Fin.sum_univ_three, pow_two, grazingD_coordinate, grazingD_mul, grazingD_add]
  all_goals ring

theorem grazingAngular_radiusSquare (i : Axis) : grazingAngular i grazingRadiusSquare = fun _ => 0 := by
  funext x
  fin_cases i <;> norm_num <;> simp only [angular_0, angular_1, angular_2, radiusSquare_D] <;> ring

private theorem grazingAngularSquare (f : Space3 → ℂ) (hf : ContDiff ℝ ∞ f) (x : Space3) :
    ∑ i : Axis, grazingAngular i (grazingAngular i f) x =
      grazingRadiusSquare x * grazingLaplace f x - grazingEuler (grazingEuler f) x - grazingEuler f x := by
  unfold grazingEuler
  simp (disch := first | assumption | fun_prop) only [grazingRadiusSquare, grazingLaplace, grazingEuler,
    Fin.sum_univ_three, angular_0, angular_1, angular_2, grazingD_mul, grazingD_sub, grazingD_add,
    grazingD_coordinate, d20, d21, d10]
  norm_num
  ring

def grazingShiftedAngular (f : Space3 → ℂ) : Space3 → ℂ :=
  fun x => -(∑ i : Axis, grazingAngular i (grazingAngular i f) x) - 2 * f x

@[fun_prop] theorem grazingShiftedAngular_smooth {f : Space3 → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (grazingShiftedAngular f) :=
  (ContDiff.sum fun i _ => grazingAngular_smooth (grazingAngular_smooth hf i) i).neg.sub
    (contDiff_const.mul hf)

private theorem shifted_scalar_identity (f : Space3 → ℂ) (hf : ContDiff ℝ ∞ f) :
    (fun x => grazingShiftedAngular f x + grazingRadiusSquare x * grazingLaplace f x) =
      fun x => grazingEuler (grazingEulerShift f) x - grazingEulerShift f x := by
  funext x
  rw [grazingShiftedAngular, grazingAngularSquare f hf]
  unfold grazingEulerShift grazingEuler
  simp (disch := first | assumption | fun_prop) only [grazingEulerShift, grazingEuler, Fin.sum_univ_three,
    grazingD_add, grazingD_mul, grazingD_const]
  ring

theorem grazingShiftedAngular_radial (f : Space3 → ℂ) (hf : ContDiff ℝ ∞ f) (i : Axis) (x : Space3) :
    grazingAngular i (grazingShiftedAngular f) x + grazingRadiusSquare x * grazingAngular i (grazingLaplace f) x =
      grazingEuler (grazingAngular i (grazingEulerShift f)) x - grazingAngular i (grazingEulerShift f) x := by
  have h := congrFun (congrArg (grazingAngular i) (shifted_scalar_identity f hf)) x
  rw [grazingAngular_add _ (grazingShiftedAngular_smooth hf)
      (grazingRadiusSquare_smooth.mul (grazingLaplace_smooth hf)),
    grazingAngular_mul _ grazingRadiusSquare_smooth (grazingLaplace_smooth hf),
    grazingAngular_radiusSquare, grazingAngular_sub _
      (grazingEuler_smooth (grazingEulerShift_smooth hf)) (grazingEulerShift_smooth hf),
    grazingAngular_euler (grazingEulerShift_smooth hf)] at h
  simpa only [mul_zero, add_zero] using h

end QG.Scalar.Laboratory.NativePilotAdmission
