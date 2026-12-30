import QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTensorBank
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Cartesian polynomial expression for the same odd compact tensor,
and its ordinary Euclidean divergence and trace identities. -/

noncomputable section

open scoped ContDiff Topology

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open private crossMatrix_smooth from QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTensor

def grazingD (i : Axis) (f : (Space3 → ℂ)) : (Space3 → ℂ) :=
  fun x => fderiv ℝ f x (axis i)

@[fun_prop] theorem grazingD_smooth {f : (Space3 → ℂ)} (hf : ContDiff ℝ ∞ f) (i : Axis) :
    ContDiff ℝ ∞ (grazingD i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

def grazingCoordinate (i : Axis) : (Space3 → ℂ) := fun x => (x i : ℂ)

@[fun_prop] theorem grazingCoordinate_smooth (i : Axis) : ContDiff ℝ ∞ (grazingCoordinate i) :=
  Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

theorem grazingD_coordinate (k i : Axis) (x : Space3) :
    grazingD k (grazingCoordinate i) x = if i = k then 1 else 0 := by
  let L : Space3 →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj i)
  have hL : grazingCoordinate i = L := rfl
  rw [grazingD, hL, L.fderiv]
  by_cases h : i = k <;> simp [L, axis, h]

theorem grazingD_add (i : Axis) {f g : (Space3 → ℂ)} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : Space3) :
    grazingD i (fun y => f y + g y) x = grazingD i f x + grazingD i g x := by
  unfold grazingD
  rw [fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x), add_apply]

theorem grazingD_sub (i : Axis) {f g : (Space3 → ℂ)} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : Space3) :
    grazingD i (fun y => f y - g y) x = grazingD i f x - grazingD i g x := by
  unfold grazingD
  rw [fderiv_fun_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x), sub_apply]

theorem grazingD_mul (i : Axis) {f g : (Space3 → ℂ)} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : Space3) :
    grazingD i (fun y => f y * g y) x = f x * grazingD i g x + g x * grazingD i f x := by
  unfold grazingD
  rw [fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  simp [smul_eq_mul]

theorem grazingD_const (i : Axis) (a : ℂ) (x : Space3) : grazingD i (fun _ => a) x = 0 := by
  simp [grazingD]

theorem grazingD_neg (i : Axis) (f : (Space3 → ℂ)) (x : Space3) :
    grazingD i (fun y => -f y) x = -grazingD i f x := by
  unfold grazingD
  rw [fderiv_fun_neg]
  rfl

theorem grazingD_fun_add (i : Axis) {f g : Space3 → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    grazingD i (fun y => f y + g y) = fun x => grazingD i f x + grazingD i g x :=
  funext (grazingD_add i hf hg)

theorem grazingD_fun_sub (i : Axis) {f g : Space3 → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    grazingD i (fun y => f y - g y) = fun x => grazingD i f x - grazingD i g x :=
  funext (grazingD_sub i hf hg)

theorem grazingD_fun_mul (i : Axis) {f g : Space3 → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    grazingD i (fun y => f y * g y) = fun x => f x * grazingD i g x + g x * grazingD i f x :=
  funext (grazingD_mul i hf hg)

theorem grazingD_fun_const (i : Axis) (a : ℂ) : grazingD i (fun _ => a) = fun _ => 0 :=
  funext (grazingD_const i a)

theorem grazingD_fun_coordinate (i j : Axis) :
    grazingD i (grazingCoordinate j) = fun _ => if j = i then 1 else 0 :=
  funext (grazingD_coordinate i j)

theorem grazingD_sum (i : Axis) {I : Type*} (s : Finset I) (f : I → (Space3 → ℂ))
    (hf : ∀ j ∈ s, ContDiff ℝ ∞ (f j)) (x : Space3) :
    grazingD i (fun y => ∑ j ∈ s, f j y) x = ∑ j ∈ s, grazingD i (f j) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [grazingD_const]
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    rw [grazingD_add i (hf j (Finset.mem_insert_self _ _))
      (ContDiff.sum fun k hk => hf k (Finset.mem_insert_of_mem hk)), ih]
    exact fun k hk => hf k (Finset.mem_insert_of_mem hk)

private theorem d_comm (i j : Axis) {f : (Space3 → ℂ)} (hf : ContDiff ℝ ∞ f) :
    grazingD i (grazingD j f) = grazingD j (grazingD i f) := by
  funext x
  have hD : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero) x
  have he (a b : Axis) :
      grazingD a (grazingD b f) x = fderiv ℝ (fderiv ℝ f) x (axis a) (axis b) := by
    unfold grazingD
    rw [fderiv_clm_apply hD (differentiableAt_const _)]
    simp
  rw [he, he]
  exact (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) _ _

def grazingEuler (f : (Space3 → ℂ)) : (Space3 → ℂ) :=
  fun x => ∑ i : Axis, grazingCoordinate i x * grazingD i f x

def grazingLaplace (f : (Space3 → ℂ)) : (Space3 → ℂ) :=
  fun x => ∑ i : Axis, grazingD i (grazingD i f) x

def grazingAngular (i : Axis) (f : (Space3 → ℂ)) : (Space3 → ℂ) :=
  fun x => ∑ j : Axis, (Null.crossMatrix x i j : ℂ) * grazingD j f x

def grazingEulerShift (f : (Space3 → ℂ)) : (Space3 → ℂ) :=
  fun x => 2 * f x + grazingEuler f x

@[fun_prop] theorem grazingEuler_smooth {f : (Space3 → ℂ)} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (grazingEuler f) :=
  ContDiff.sum fun _ _ => (grazingCoordinate_smooth _).mul (grazingD_smooth hf _)

@[fun_prop] theorem grazingLaplace_smooth {f : (Space3 → ℂ)} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (grazingLaplace f) :=
  ContDiff.sum fun _ _ => grazingD_smooth (grazingD_smooth hf _) _

@[fun_prop] theorem grazingCrossCoefficient_smooth (i j : Axis) :
    ContDiff ℝ ∞ (fun x : Space3 => (Null.crossMatrix x i j : ℂ)) := by
  exact Complex.ofRealCLM.contDiff.comp (crossMatrix_smooth i j)

@[fun_prop] theorem grazingAngular_smooth {f : (Space3 → ℂ)} (hf : ContDiff ℝ ∞ f) (i : Axis) :
    ContDiff ℝ ∞ (grazingAngular i f) :=
  ContDiff.sum fun j _ => (grazingCrossCoefficient_smooth i j).mul (grazingD_smooth hf _)

@[fun_prop] theorem grazingEulerShift_smooth {f : (Space3 → ℂ)} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (grazingEulerShift f) :=
  (contDiff_const.mul hf).add (grazingEuler_smooth hf)

private theorem angular_0 (f : (Space3 → ℂ)) : grazingAngular 0 f =
    fun x => grazingCoordinate 1 x * grazingD 2 f x - grazingCoordinate 2 x * grazingD 1 f x := by
  funext x
  simp [grazingAngular, grazingCoordinate, Null.crossMatrix, Fin.sum_univ_three]
  ring

private theorem angular_1 (f : (Space3 → ℂ)) : grazingAngular 1 f =
    fun x => grazingCoordinate 2 x * grazingD 0 f x - grazingCoordinate 0 x * grazingD 2 f x := by
  funext x
  simp [grazingAngular, grazingCoordinate, Null.crossMatrix, Fin.sum_univ_three]
  ring

private theorem angular_2 (f : (Space3 → ℂ)) : grazingAngular 2 f =
    fun x => grazingCoordinate 0 x * grazingD 1 f x - grazingCoordinate 1 x * grazingD 0 f x := by
  funext x
  simp [grazingAngular, grazingCoordinate, Null.crossMatrix, Fin.sum_univ_three]
  ring

private theorem d20 {f : (Space3 → ℂ)} (hf : ContDiff ℝ ∞ f) : grazingD 2 (grazingD 0 f) = grazingD 0 (grazingD 2 f) :=
  d_comm _ _ hf
private theorem d21 {f : (Space3 → ℂ)} (hf : ContDiff ℝ ∞ f) : grazingD 2 (grazingD 1 f) = grazingD 1 (grazingD 2 f) :=
  d_comm _ _ hf
private theorem d10 {f : (Space3 → ℂ)} (hf : ContDiff ℝ ∞ f) : grazingD 1 (grazingD 0 f) = grazingD 0 (grazingD 1 f) :=
  d_comm _ _ hf

theorem grazingAngular_radial_zero (f : (Space3 → ℂ)) (x : Space3) :
    ∑ i : Axis, grazingCoordinate i x * grazingAngular i f x = 0 := by
  simp only [Fin.sum_univ_three, angular_0, angular_1, angular_2]
  ring

theorem grazingAngular_div_zero {f : (Space3 → ℂ)} (hf : ContDiff ℝ ∞ f) (x : Space3) :
    ∑ i : Axis, grazingD i (grazingAngular i f) x = 0 := by
  simp (disch := first | assumption | fun_prop) only [Fin.sum_univ_three, angular_0, angular_1, angular_2,
    grazingD_sub, grazingD_mul, grazingD_coordinate, d20, d21, d10]
  norm_num

theorem grazingLaplace_angular {f : (Space3 → ℂ)} (hf : ContDiff ℝ ∞ f) (i : Axis) :
    grazingLaplace (grazingAngular i f) = grazingAngular i (grazingLaplace f) := by
  funext x
  unfold grazingLaplace
  fin_cases i <;> norm_num <;> simp (disch := first | assumption | fun_prop) only [grazingLaplace, Fin.sum_univ_three,
    angular_0, angular_1, angular_2, grazingD_fun_sub, grazingD_fun_mul, grazingD_fun_add, grazingD_fun_coordinate,
    grazingD_fun_const, d20, d21, d10] <;> norm_num <;> ring

theorem grazingLaplace_eulerShift {f : (Space3 → ℂ)} (hf : ContDiff ℝ ∞ f) :
    grazingLaplace (grazingEulerShift f) = fun x => 4 * grazingLaplace f x + grazingEuler (grazingLaplace f) x := by
  funext x
  unfold grazingEulerShift grazingEuler grazingLaplace
  simp (disch := first | assumption | fun_prop) only [grazingEulerShift, grazingLaplace, grazingEuler, Fin.sum_univ_three,
    grazingD_fun_sub, grazingD_fun_mul, grazingD_fun_add, grazingD_fun_coordinate, grazingD_fun_const, d20, d21, d10]
  norm_num
  ring

theorem grazingAngular_euler {f : (Space3 → ℂ)} (hf : ContDiff ℝ ∞ f) (i : Axis) :
    grazingAngular i (grazingEuler f) = grazingEuler (grazingAngular i f) := by
  funext x
  unfold grazingEuler
  fin_cases i <;> norm_num <;> simp (disch := first | assumption | fun_prop) only [grazingEuler, Fin.sum_univ_three,
    angular_0, angular_1, angular_2, grazingD_fun_mul, grazingD_fun_sub, grazingD_fun_add,
    grazingD_fun_coordinate, d20, d21, d10] <;> norm_num <;> ring

def grazingPolynomialTensor (i j : Axis) (f : (Space3 → ℂ)) : (Space3 → ℂ) :=
  fun x => grazingD i (grazingAngular j (grazingEulerShift f)) x +
    grazingD j (grazingAngular i (grazingEulerShift f)) x -
    (grazingCoordinate i x * grazingAngular j (grazingLaplace f) x +
      grazingCoordinate j x * grazingAngular i (grazingLaplace f) x)

theorem grazingPolynomialTensor_symm (i j : Axis) (f : (Space3 → ℂ)) :
    grazingPolynomialTensor i j f = grazingPolynomialTensor j i f := by
  funext x
  unfold grazingPolynomialTensor
  ring

theorem grazingPolynomialTensor_trace {f : (Space3 → ℂ)} (hf : ContDiff ℝ ∞ f) (x : Space3) :
    ∑ i : Axis, grazingPolynomialTensor i i f x = 0 := by
  have hD := grazingAngular_div_zero (grazingEulerShift_smooth hf) x
  have hR := grazingAngular_radial_zero (grazingLaplace f) x
  calc
    _ = 2 * (∑ i : Axis, grazingD i (grazingAngular i (grazingEulerShift f)) x) -
        2 * (∑ i : Axis, grazingCoordinate i x * grazingAngular i (grazingLaplace f) x) := by
      simp only [Fin.sum_univ_three, grazingPolynomialTensor]
      ring
    _ = 0 := by rw [hD, hR]; ring

theorem grazingPolynomialTensor_div {f : (Space3 → ℂ)} (hf : ContDiff ℝ ∞ f) (j : Axis) (x : Space3) :
    ∑ i : Axis, grazingD i (grazingPolynomialTensor i j f) x = 0 := by
  let B (k : Axis) := grazingAngular k (grazingEulerShift f)
  let A (k : Axis) := grazingAngular k (grazingLaplace f)
  have hB (k : Axis) : ContDiff ℝ ∞ (B k) := by dsimp [B]; fun_prop
  have hA (k : Axis) : ContDiff ℝ ∞ (A k) := by dsimp [A]; fun_prop
  have hdivB : (fun y => ∑ i : Axis, grazingD i (B i) y) = fun _ => 0 := by
    funext y
    exact grazingAngular_div_zero (grazingEulerShift_smooth hf) y
  have hdivA : (∑ i : Axis, grazingD i (A i) x) = 0 :=
    grazingAngular_div_zero (grazingLaplace_smooth hf) x
  have hLap : grazingLaplace (B j) x = 4 * A j x + grazingEuler (A j) x := by
    dsimp only [B, A]
    rw [grazingLaplace_angular (grazingEulerShift_smooth hf), grazingLaplace_eulerShift hf]
    have hsum := grazingAngular_euler (grazingLaplace_smooth hf) j
    have hh := congrFun hsum x
    rw [← hh]
    fin_cases j <;> norm_num <;> simp (disch := first | assumption | fun_prop) only [angular_0, angular_1, angular_2,
      grazingD_mul, grazingD_add, grazingD_const] <;> ring
  have hMiddle : (∑ i : Axis, grazingD i (grazingD j (B i)) x) = 0 := by
    simp_rw [d_comm _ j (hB _)]
    rw [← grazingD_sum _ _ _ (fun i _ => grazingD_smooth (hB i) i), hdivB, grazingD_const]
  have hCoord : (∑ i : Axis, grazingD i (fun y => grazingCoordinate i y * A j y) x) =
      grazingEuler (A j) x + 3 * A j x := by
    simp (disch := first | assumption | fun_prop) only [grazingEuler, grazingD_mul, grazingD_coordinate, ite_eq_left, mul_one,
      Fin.sum_univ_three]
    norm_num; ring
  have hCoord' : (∑ i : Axis, grazingD i (fun y => grazingCoordinate j y * A i y) x) = A j x := by
    simp_rw [grazingD_mul _ (grazingCoordinate_smooth j) (hA _), grazingD_coordinate,
      Finset.sum_add_distrib, ← Finset.mul_sum, hdivA, mul_zero, zero_add, mul_ite, mul_one, mul_zero]
    simp
  calc
    _ = grazingLaplace (B j) x +
        (∑ i : Axis, grazingD i (grazingD j (B i)) x) -
        ((∑ i : Axis, grazingD i (fun y => grazingCoordinate i y * A j y) x) +
          (∑ i : Axis, grazingD i (fun y => grazingCoordinate j y * A i y) x)) := by
      change (∑ i : Axis, grazingD i (fun y => grazingD i (B j) y + grazingD j (B i) y -
        (grazingCoordinate i y * A j y + grazingCoordinate j y * A i y)) x) = _
      simp (disch := first | assumption | fun_prop) only [grazingLaplace, grazingD_sub, grazingD_add,
        Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = 0 := by rw [hLap, hMiddle, hCoord, hCoord']; ring

end QG.Scalar.Laboratory.NativePilotAdmission
