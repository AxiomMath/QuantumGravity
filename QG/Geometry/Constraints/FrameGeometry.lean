import QG.Geometry.Constraints.Frame

/-! Compatibility, curvature, and scalar contraction for an orthonormal frame. -/

noncomputable section
open Matrix
namespace QG.Geometry
open ScalarModel

namespace OrthoFrame

variable {h F e : Metric3} (H : OrthoFrame h F e)
include H

theorem symm (x : Space3) : (h x).IsSymm := by
  rw [← H.square x]
  exact isSymm_transpose_mul_self _

theorem inverse (x : Space3) : (h x)⁻¹ = e x * (e x)ᵀ := by
  apply Matrix.inv_eq_right_inv
  rw [← H.square x, mul_assoc (F x)ᵀ, ← mul_assoc (F x), H.left x, one_mul,
    ← transpose_mul, H.right x, transpose_one]

theorem coframe_deriv (i : Axis) (x : Space3) :
    matD F i x = F x * christ h i x - omega h F e i x * F x := by
  unfold omega
  rw [mul_assoc, H.right x, mul_one]
  abel

theorem frame_deriv (i : Axis) (x : Space3) :
    matD e i x = e x * omega h F e i x - christ h i x * e x := by
  have hprod : matD e i x * F x + e x * matD F i x = 0 := by
    rw [← matD_mul (H.frame.of_le (by decide)) (H.coframe.of_le (by decide)),
      show (fun y => e y * F y) = (fun _ => 1) from funext H.right, matD_const]
  calc
    matD e i x = (matD e i x * F x) * e x := by rw [mul_assoc, H.left x, mul_one]
    _ = _ := by
      rw [eq_neg_of_add_eq_zero_left hprod, H.coframe_deriv i x, neg_mul, mul_sub, sub_mul,
        neg_sub, ← mul_assoc (e x) (F x), H.right x, one_mul,
        ← mul_assoc (e x) (omega h F e i x), mul_assoc (e x * omega h F e i x), H.left x, mul_one]

private theorem metric_deriv (i : Axis) (x : Space3) :
    matD h i x = (christ h i x)ᵀ * h x + h x * christ h i x := by
  have hl (a b : Axis) : (h x * christ h i x) a b =
      (entryD h i a b x + entryD h b a i x - entryD h a i b x) / 2 :=
    lower_gamma (isUnit_iff_ne_zero.mpr (H.det x).ne') a i b
  have ht (a b : Axis) : ((christ h i x)ᵀ * h x) a b = (h x * christ h i x) b a := by
    change ((christ h i x)ᵀ * h x) a b = ((h x * christ h i x)ᵀ) a b
    rw [transpose_mul, (H.symm x).eq]
  have hd (k a b : Axis) : entryD h k a b x = entryD h k b a x := by
    unfold entryD
    rw [show (fun y => h y a b) = (fun y => h y b a) from funext fun y => (H.symm y).apply b a]
  ext a b
  rw [Matrix.add_apply, ht, hl, hl]
  change entryD h i a b x = _
  rw [hd i b a, hd a b i, hd b i a]
  ring

theorem skew (i : Axis) (x : Space3) : (omega h F e i x)ᵀ = -omega h F e i x := by
  have hF : MatSmooth 1 F := H.coframe.of_le (by decide)
  have hdiff : matD h i x = (matD F i x)ᵀ * F x + (F x)ᵀ * matD F i x := by
    rw [← show (fun y => (F y)ᵀ * F y) = h from funext H.square,
      matD_mul hF.transpose hF, matD_transpose]
  have hconj : (F x)ᵀ * ((omega h F e i x)ᵀ + omega h F e i x) * F x = 0 := by
    calc
      _ = (christ h i x)ᵀ * ((F x)ᵀ * F x) + ((F x)ᵀ * F x) * christ h i x -
          ((matD F i x)ᵀ * F x + (F x)ᵀ * matD F i x) := by
        rw [H.coframe_deriv i x]
        simp only [transpose_sub, transpose_mul]
        noncomm_ring
      _ = 0 := by rw [← hdiff, H.square x, ← H.metric_deriv i x, sub_self]
  have heT : (e x)ᵀ * (F x)ᵀ = 1 := by rw [← transpose_mul, H.left x, transpose_one]
  apply eq_neg_of_add_eq_zero_left
  calc
    _ = (e x)ᵀ * ((F x)ᵀ * ((omega h F e i x)ᵀ + omega h F e i x) * F x) * e x := by
      simp only [← mul_assoc, heT, one_mul]
      rw [mul_assoc, H.left x, mul_one]
    _ = 0 := by rw [hconj, mul_zero, zero_mul]

theorem smooth_omega (i : Axis) : MatSmooth 1 (omega h F e i) :=
  (((H.coframe.of_le (by decide)).mul (H.christoffel i)).sub (H.coframe.diff i)).mul
    (H.frame.of_le (by decide))

theorem torsion (i j k : Axis) (x : Space3) : gamma3 h x i j k = gamma3 h x i k j := by
  have he : (fun y => h y j k) = fun y => h y k j :=
    funext fun y => (H.symm y).apply k j
  simp only [gamma3, he]
  apply congrArg (· / 2)
  exact Finset.sum_congr rfl fun b _ => by ring

theorem frame_curvature (i j : Axis) (x : Space3) :
    curvature (omega h F e) i j x = F x * curvature (christ h) i j x * e x := by
  have hF : MatSmooth 1 F := H.coframe.of_le (by decide)
  have hdiff (a b : Axis) : matD (matD F b) a x =
      matD F a x * christ h b x + F x * matD (christ h b) a x -
        (matD (omega h F e b) a x * F x + omega h F e b x * matD F a x) := by
    rw [show matD F b = (fun y => F y * christ h b y - omega h F e b y * F y) from
        funext (H.coframe_deriv b),
      matD_sub (hF.mul (H.christoffel b)) ((H.smooth_omega b).mul hF),
      matD_mul hF (H.christoffel b), matD_mul (H.smooth_omega b) hF]
  have hprod : curvature (omega h F e) i j x * F x = F x * curvature (christ h) i j x := by
    calc
      _ = F x * curvature (christ h) i j x +
          (matD (matD F i) j x - matD (matD F j) i x) := by
        rw [hdiff j i, hdiff i j, H.coframe_deriv i x, H.coframe_deriv j x]
        unfold curvature
        noncomm_ring
      _ = _ := by rw [matD_comm H.coframe i j x, sub_self, add_zero]
  calc
    _ = (curvature (omega h F e) i j x * F x) * e x := by rw [mul_assoc, H.left x, mul_one]
    _ = _ := by rw [hprod]

private theorem ricci_trace (i j : Axis) (x : Space3) :
    (∑ k, curvature (christ h) k j x k i) = ricci3 h x i j := by
  unfold ricci3
  refine Finset.sum_congr rfl fun k _ => ?_
  have h₁ : (fun y => gamma3 h y k j i) = fun y => gamma3 h y k i j :=
    funext (H.torsion k j i)
  have h₂ : (fun y => gamma3 h y k k i) = fun y => gamma3 h y k i k :=
    funext (H.torsion k k i)
  simp only [curvature, Matrix.add_apply, Matrix.sub_apply, matD_apply, christ, Matrix.of_apply,
    Matrix.mul_apply]
  rw [h₁, h₂, ← Finset.sum_sub_distrib]
  simp only [H.torsion _ j i x, H.torsion _ k i x]

omit H in
private theorem frame_contraction (E A : Mat3) (i j : Axis) :
    (∑ a, ∑ b, E i a * E j b * A a b) = (E * A * Eᵀ) i j := by
  simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

theorem scalar_curvature (x : Space3) :
    (∑ i, ∑ j, ∑ a, ∑ b, e x i a * e x j b * curvature (omega h F e) i j x a b) =
      scalar3 h x := by
  calc
    _ = ∑ i, ∑ j, (curvature (christ h) i j x * (h x)⁻¹) i j := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [H.frame_curvature i j x, frame_contraction, H.inverse x]
      simp only [← mul_assoc, H.right x, one_mul]
    _ = ∑ l, ∑ j, (h x)⁻¹ l j * ∑ i, curvature (christ h) i j x i l := by
      simp only [Matrix.mul_apply, Finset.mul_sum]
      calc
        _ = ∑ j, ∑ i, ∑ l, curvature (christ h) i j x i l * (h x)⁻¹ l j := Finset.sum_comm
        _ = ∑ j, ∑ l, ∑ i, curvature (christ h) i j x i l * (h x)⁻¹ l j :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ l, ∑ j, ∑ i, curvature (christ h) i j x i l * (h x)⁻¹ l j := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ = _ := by simp only [H.ricci_trace, scalar3]

end OrthoFrame
end QG.Geometry
