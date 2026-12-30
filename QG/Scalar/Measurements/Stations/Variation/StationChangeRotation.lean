import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection
import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleCanonical
import QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorDerivatives

/-! A Cartesian component of an odd curl is a rotated homogeneous harmonic. -/

noncomputable section

open MeasureTheory Metric Set Matrix QG.ScalarModel QG.ScalarModel.Null QG.Geometry
open QG.Scalar.Laboratory QG.Scalar.Barriers
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private rotationDeriv rotationDeriv_smooth coordinate_smooth coordinate_partial
  from QG.Scalar.Measurements.Area.Focusing.AngularGreen
open private crossMatrix_mul_Project from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleCanonical
open private flatFaceSpherePartial_tangential from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection

set_option autoImplicit false

private theorem stationChange_curl_rotation (F : Function3) (i : Axis) :
    (fun x => oddCurl F x i) = -rotationDeriv (i+1) (i+2) F := by
  funext x
  have hCurl : (oddCurl F x).ofLp = (-crossMatrix x) *ᵥ (fun k => partialD F k x) := by
    change (-crossMatrix x) *ᵥ (Project x *ᵥ fun k => partialD F k x) = _
    rw [mulVec_mulVec, neg_mul, crossMatrix_mul_Project]
  rw [show oddCurl F x i = ((-crossMatrix x) *ᵥ (fun k => partialD F k x)) i from congrFun hCurl i]
  fin_cases i <;> norm_num [rotationDeriv, crossMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    <;> ring

private theorem stationChange_grad2_coordinate {F : Function3} (hF : ContDiff ℝ 2 F)
    (i : Axis) (x : Space3) :
    grad2 (fun y => y i * F y) x = x i * grad2 F x + 2 * partialD F i x := by
  have hFd : Differentiable ℝ F := hF.differentiable (by decide)
  have hc : Differentiable ℝ (fun y : Space3 => y i) :=
    (coordinate_smooth i 1).differentiable one_ne_zero
  have hFirst (k : Axis) :
      partialD (fun y => y i * F y) k =
        fun y => y i * partialD F k y + (if i = k then 1 else 0) * F y := by
    funext y
    rw [partialD_mul (hc y) (hFd y), coordinate_partial, mul_comm (F y)]
  have hSecond (k : Axis) :
      partialD (partialD (fun y => y i * F y) k) k x =
        x i * partialD (partialD F k) k x + 2 * (if i = k then partialD F k x else 0) := by
    let v : ℝ := if i = k then 1 else 0
    have hD := (partialD_smooth (m := 1) hF k).differentiable one_ne_zero x
    have hAdd : partialD (fun y => y i * partialD F k y + v * F y) k x =
        partialD (fun y => y i * partialD F k y) k x + partialD (fun y => v * F y) k x := by
      change fderiv ℝ (fun y => y i * partialD F k y + v * F y) x (axis k) =
        fderiv ℝ (fun y => y i * partialD F k y) x (axis k) +
          fderiv ℝ (fun y => v * F y) x (axis k)
      rw [fderiv_fun_add (f := fun y => y i * partialD F k y) (g := fun y => v * F y)
        ((hc x).mul hD) ((hFd x).const_mul v), _root_.add_apply]
    rw [hFirst k]
    change partialD (fun y => y i * partialD F k y + v * F y) k x = _
    rw [hAdd, partialD_mul (hc x) hD, coordinate_partial, partialD_scale]
    dsimp only [v]
    split_ifs <;> ring
  simp only [grad2, hSecond, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem stationChange_rotation_harmonic {F : Function3} (hF : ContDiff ℝ 3 F)
    (hH : grad2 F = 0) (i j : Axis) :
    grad2 (-rotationDeriv i j F) = 0 := by
  let P (x : Space3) := x i * partialD F j x
  let R (x : Space3) := x j * partialD F i x
  have hP : ContDiff ℝ 2 P :=
    (coordinate_smooth i 2).mul (partialD_smooth (m := 2) hF j)
  have hR : ContDiff ℝ 2 R :=
    (coordinate_smooth j 2).mul (partialD_smooth (m := 2) hF i)
  have hSub {u v : Function3} {x : Space3} (hu : DifferentiableAt ℝ u x)
      (hv : DifferentiableAt ℝ v x) (k : Axis) :
      partialD (u-v) k x = partialD u k x - partialD v k x := by
    unfold partialD
    rw [fderiv_sub hu hv, _root_.sub_apply]
  have hFirst (k : Axis) : partialD (R-P) k = partialD R k - partialD P k :=
    funext fun x => hSub (hR.differentiable (by decide) x) (hP.differentiable (by decide) x) k
  have hLap (x : Space3) : grad2 (R-P) x = grad2 R x - grad2 P x := by
    have hSecond (k : Axis) :
        partialD (partialD R k - partialD P k) k x =
          partialD (partialD R k) k x - partialD (partialD P k) k x :=
      hSub ((partialD_smooth (m := 1) hR k).differentiable one_ne_zero x)
        ((partialD_smooth (m := 1) hP k).differentiable one_ne_zero x) k
    simp only [grad2, hFirst, hSecond, Finset.sum_sub_distrib]
  funext x
  rw [show -rotationDeriv i j F = R-P from funext fun y => neg_sub _ _, hLap]
  dsimp only [R, P]
  rw [stationChange_grad2_coordinate (partialD_smooth (m := 2) hF i),
    stationChange_grad2_coordinate (partialD_smooth (m := 2) hF j),
    partialD_harmonic hF hH i, partialD_harmonic hF hH j,
    partialD_comm (hF.of_le (by decide)) i j]
  simp

theorem stationChange_rotation (H : Harmonics) (j m : ModeIndex)
    (hm : m.type = .odd) (i : Axis) :
    let f := fun x => oddCurl (H.atMode j) x i
    let g := fun x => oddCurl (H.atMode m) x i
    (∫ n : Angle, ∑ k : Axis, flatFaceSpherePartial f k n.val *
      flatFaceSpherePartial g k n.val ∂solid) =
      angular m * ∫ n : Angle, f n.val * g n.val ∂solid := by
  intro f g
  let F := H.atMode m
  have hf : ContDiff ℝ 1 f := by
    change ContDiff ℝ 1 (fun x => oddCurl (H.atMode j) x i)
    rw [stationChange_curl_rotation]
    exact (rotationDeriv_smooth (m := 1) (H.smooth j.degree j.component 2) _ _).neg
  have hg : ContDiff ℝ 3 g := by
    change ContDiff ℝ 3 (fun x => oddCurl F x i)
    rw [stationChange_curl_rotation]
    exact (rotationDeriv_smooth (m := 3) (H.smooth m.degree m.component 4) _ _).neg
  have hF : ContDiff ℝ 3 F := H.smooth m.degree m.component 3
  have hG0 : grad2 g = 0 := by
    change grad2 (fun x => oddCurl F x i) = 0
    rw [stationChange_curl_rotation]
    exact stationChange_rotation_harmonic hF (H.harmonic m.degree m.component) _ _
  have hm₂ : 2 ≤ m.degree := m.high (by simp [hm])
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm₂
  have hd' : m.degree = d+2 := by omega
  have hFHom (s : ℝ) (y : Space3) : F (s • y) = s^(d+2) * F y := by
    have he := H.homogeneous m.degree m.component s y
    change F (s • y) = s^m.degree * F y at he
    rw [hd'] at he
    exact he
  have hGHom (s : ℝ) (x : Space3) : g (s • x) = s^(d+2) * g x := by
    change oddCurl F (s • x) i = s^(d+2) * oddCurl F x i
    change (fun y => oddCurl F y i) (s • x) = s^(d+2) * (fun y => oddCurl F y i) x
    rw [stationChange_curl_rotation]
    have hPart (k : Axis) := partialD_homogeneous (l := d+1) (hF.of_le (by decide)) hFHom k s x
    simp only [Pi.neg_apply, rotationDeriv, PiLp.smul_apply, smul_eq_mul, hPart, pow_succ]
    ring
  have hEigen : ((d:ℝ)+2) * (((d:ℝ)+2)+1) = angular m := by
    simp only [Null.angular, hd', Nat.cast_add, Nat.cast_ofNat]
  have hDiv (n : Angle) : flatFaceSphereDiv (partialD g) n.val * f n.val =
      -angular m * (f n.val * g n.val) := by
    rw [flatFaceSphereDiv_harmonicGradient hg hGHom hG0 n.val, hEigen]
    ring
  have hTangent (n : Angle) :
      (∑ k : Axis, partialD g k n.val * flatFaceSpherePartial f k n.val) =
      ∑ k : Axis, flatFaceSpherePartial f k n.val * flatFaceSpherePartial g k n.val := by
    have hn := mem_sphere_zero_iff_norm.mp n.property
    have hTerm (k : Axis) :
        flatFaceSpherePartial f k n.val * flatFaceSpherePartial g k n.val =
          partialD g k n.val * flatFaceSpherePartial f k n.val -
            (∑ l : Axis, n.val l * partialD g l n.val) *
              (n.val k * flatFaceSpherePartial f k n.val) := by
      change flatFaceSpherePartial f k n.val *
          (partialD g k n.val - n.val k * ∑ l : Axis, n.val l * partialD g l n.val) = _
      ring
    simp only [hTerm, Finset.sum_sub_distrib, ← Finset.mul_sum,
      flatFaceSpherePartial_tangential f hn, mul_zero, sub_zero]
  have hGrad (k : Axis) : ContDiffOn ℝ 1 (partialD g k) univ :=
    (partialD_smooth (m := 1) (hg.of_le (by decide)) k).contDiffOn
  have hAdj := flatFaceSphereDiv_adjoint (v := partialD g) (f := f) isOpen_univ
    (subset_univ _) hGrad hf.contDiffOn
  rw [integral_congr_ae (.of_forall hDiv), integral_congr_ae (.of_forall hTangent),
    integral_const_mul, neg_mul, neg_inj] at hAdj
  exact hAdj.symm

end QG.Scalar.Measurements.Stations
