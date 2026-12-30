import QG.Geometry.Constraints.Frame

/-! The exact divergence and bulk terms of densitized scalar curvature. -/

noncomputable section
open Matrix
namespace QG.Geometry
open ScalarModel

def densInv (h : Metric3) (x : Space3) : Mat3 :=
  Real.sqrt (h x).det • (h x)⁻¹

def connFlux (C : Mat3) (G : Axis → Axis → Axis → ℝ) (k : Axis) : ℝ :=
  (∑ i, ∑ j, C i j * G k i j) - ∑ i, ∑ j, C i k * G j i j

def connBulk (C : Mat3) (G : Axis → Axis → Axis → ℝ) : ℝ :=
  ∑ i, ∑ j, C i j * ∑ k, ∑ l, (G k j l * G l i k - G k k l * G l i j)

private theorem smooth_det {n : ℕ} {h : Metric3} (hh : MatSmooth n h) :
    ContDiff ℝ n (fun y => (h y).det) := by
  have hprod (σ : Equiv.Perm Axis) (s : Finset Axis) :
      ContDiff ℝ n (fun y => ∏ i ∈ s, h y (σ i) i) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (contDiff_const (c := (1 : ℝ)))
    | @insert i s hi ih =>
      simpa only [Finset.prod_insert hi] using (hh (σ i) i).mul ih
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (hprod σ Finset.univ)

private theorem smooth_inverse {n : ℕ} {h : Metric3} (hh : MatSmooth n h)
    (hp : ∀ x, 0 < (h x).det) : MatSmooth n (fun y => (h y)⁻¹) := by
  intro a b
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((smooth_det hh).inv fun y => (hp y).ne').mul (smooth_det ?_)
  intro i j
  by_cases hi : i = b
  · subst i
    simp only [Matrix.updateRow_self]
    exact contDiff_const
  · simpa only [Matrix.updateRow_ne hi] using hh i j

theorem densInv_smooth {h : Metric3} (hh : MatSmooth 2 h) (hp : ∀ x, 0 < (h x).det) :
    MatSmooth 1 (densInv h) := by
  have h₁ : MatSmooth 1 h := hh.of_le (by decide)
  intro a b
  exact ((smooth_det h₁).sqrt fun x => (hp x).ne').mul (smooth_inverse h₁ hp a b)

theorem christ_smooth {h : Metric3} (hh : MatSmooth 2 h) (hp : ∀ x, 0 < (h x).det)
    (i : Axis) : MatSmooth 1 (christ h i) := by
  intro a b
  simp only [christ, Matrix.of_apply, gamma3, div_eq_mul_inv]
  have hd (r s k : Axis) : ContDiff ℝ 1 (partialD (fun y => h y r s) k) :=
    partialD_smooth (hh r s) k
  exact ContDiff.mul (ContDiff.sum fun l _ => (smooth_inverse (hh.of_le (by decide)) hp a l).mul
    (((hd l b i).add (hd l i b)).sub (hd i b l))) contDiff_const

theorem gamma_symm {h : Metric3} (hs : ∀ x, (h x).IsSymm)
    (a i j : Axis) (x : Space3) : gamma3 h x a i j = gamma3 h x a j i := by
  have he : (fun y => h y i j) = fun y => h y j i := funext fun y => (hs y).apply j i
  simp only [gamma3, he]
  apply congrArg (· / 2)
  exact Finset.sum_congr rfl fun l _ => by ring

private theorem metric_christ {h : Metric3} {x : Space3} (hs : ∀ x, (h x).IsSymm)
    (hu : IsUnit (h x).det) (k : Axis) :
    matD h k x = (christ h k x)ᵀ * h x + h x * christ h k x := by
  have hl (a b : Axis) : (h x * christ h k x) a b =
      (entryD h k a b x + entryD h b a k x - entryD h a k b x) / 2 :=
    lower_gamma hu a k b
  have ht (a b : Axis) : ((christ h k x)ᵀ * h x) a b = (h x * christ h k x) b a := by
    change ((christ h k x)ᵀ * h x) a b = ((h x * christ h k x)ᵀ) a b
    rw [transpose_mul, (hs x).eq]
  have hd (k a b : Axis) : entryD h k a b x = entryD h k b a x := by
    unfold entryD
    rw [show (fun y => h y a b) = (fun y => h y b a) from funext fun y => (hs y).apply b a]
  ext a b
  rw [Matrix.add_apply, ht, hl, hl]
  change entryD h k a b x = _
  rw [hd k b a, hd a b k, hd b k a]
  ring

private theorem matD_inverse {h : Metric3} (hh : MatSmooth 1 h) (hs : ∀ x, (h x).IsSymm)
    (hp : ∀ x, 0 < (h x).det) (k : Axis) (x : Space3) :
    matD (fun y => (h y)⁻¹) k x = -(christ h k x * (h x)⁻¹ + (h x)⁻¹ * (christ h k x)ᵀ) := by
  have hu (y : Space3) : IsUnit (h y).det := isUnit_iff_ne_zero.mpr (hp y).ne'
  have hprod : matD h k x * (h x)⁻¹ + h x * matD (fun y => (h y)⁻¹) k x = 0 := by
    rw [← matD_mul hh (smooth_inverse hh hp),
      show (fun y => h y * (h y)⁻¹) = (fun _ => 1) from funext fun y => mul_nonsing_inv _ (hu y),
      matD_const]
  calc
    _ = (h x)⁻¹ * (h x * matD (fun y => (h y)⁻¹) k x) := by
      rw [← mul_assoc, nonsing_inv_mul _ (hu x), one_mul]
    _ = -(((h x)⁻¹ * matD h k x) * (h x)⁻¹) := by
      rw [eq_neg_of_add_eq_zero_right hprod, mul_neg, mul_assoc]
    _ = _ := by
      rw [metric_christ hs (hu x) k]
      simp only [mul_add, add_mul, mul_assoc, mul_nonsing_inv _ (hu x), mul_one]
      rw [← mul_assoc (h x)⁻¹ (h x), nonsing_inv_mul _ (hu x), one_mul, add_comm]

theorem matD_densInv {h : Metric3} (hh : MatSmooth 2 h) (hs : ∀ x, (h x).IsSymm)
    (hp : ∀ x, 0 < (h x).det) (k i j : Axis) (x : Space3) :
    matD (densInv h) k x i j = ∑ l, (gamma3 h x l k l * densInv h x i j -
      gamma3 h x i k l * densInv h x l j - gamma3 h x j k l * densInv h x i l) := by
  have h₁ : MatSmooth 1 h := hh.of_le (by decide)
  let v := fun y => Real.sqrt (h y).det
  have hv : ContDiff ℝ 1 v := (smooth_det h₁).sqrt fun y => (hp y).ne'
  change partialD (fun y => v y * (h y)⁻¹ i j) k x = _
  rw [partialD_mul (f := v) (hv.differentiable one_ne_zero x)
    ((smooth_inverse h₁ hp).differentiable le_rfl i j x),
    show partialD (fun y => (h y)⁻¹ i j) k x = matD (fun y => (h y)⁻¹) k x i j from rfl,
    matD_inverse h₁ hs hp k x]
  have hd : partialD v k x = v x * ∑ l, gamma3 h x l k l := partialD_volume h₁ hs hp k x
  rw [hd]
  simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply, transpose_apply,
    christ, Matrix.of_apply, densInv, Matrix.smul_apply, smul_eq_mul, v, Finset.sum_sub_distrib]
  simp only [Finset.mul_sum, mul_neg, mul_add]
  have ha : (∑ l, gamma3 h x l k l * (Real.sqrt (h x).det * (h x)⁻¹ i j)) =
      ∑ l, (h x)⁻¹ i j * (Real.sqrt (h x).det * gamma3 h x l k l) :=
    Finset.sum_congr rfl fun l _ => by ring
  have hb : (∑ l, gamma3 h x i k l * (Real.sqrt (h x).det * (h x)⁻¹ l j)) =
      ∑ l, Real.sqrt (h x).det * (gamma3 h x i k l * (h x)⁻¹ l j) :=
    Finset.sum_congr rfl fun l _ => by ring
  have hc : (∑ l, gamma3 h x j k l * (Real.sqrt (h x).det * (h x)⁻¹ i l)) =
      ∑ l, Real.sqrt (h x).det * ((h x)⁻¹ i l * gamma3 h x j k l) :=
    Finset.sum_congr rfl fun l _ => by ring
  rw [ha, hb, hc]
  ring

private theorem rotate_three (f : Axis → Axis → Axis → ℝ) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ j, ∑ k, ∑ i, f i j k := calc
  _ = ∑ j, ∑ i, ∑ k, f i j k := Finset.sum_comm
  _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem rotate_four (f : Axis → Axis → Axis → Axis → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ j, ∑ k, ∑ l, ∑ i, f i j k l := calc
  _ = ∑ j, ∑ i, ∑ k, ∑ l, f i j k l := Finset.sum_comm
  _ = _ := Finset.sum_congr rfl fun j _ => rotate_three (fun i k l => f i j k l)

theorem density_products (C : Mat3) (G D : Axis → Axis → Axis → ℝ)
    (hC : C.IsSymm) (hG : ∀ a i j, G a i j = G a j i)
    (hD : ∀ k i j, D k i j = ∑ l, (G l k l * C i j - G i k l * C l j - G j k l * C i l)) :
    (∑ k, ∑ i, ∑ j, D k i j * G k i j) - (∑ k, ∑ i, ∑ j, D k i k * G j i j) =
      -2 * connBulk C G := by
  let P := ∑ k, ∑ i, ∑ j, ∑ l, C i j * (G k k l * G l i j)
  let Q := ∑ k, ∑ i, ∑ j, ∑ l, C i j * (G k j l * G l i k)
  have hbulk : connBulk C G = Q - P := by
    simp only [connBulk, Q, P, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
    rw [rotate_three (fun k i j => ∑ l, C i j * (G k j l * G l i k)),
      rotate_three (fun k i j => ∑ l, C i j * (G k k l * G l i j))]
  have htrace : (∑ k, ∑ i, ∑ j, ∑ l, G l k l * C i j * G k i j) = P := calc
    _ = ∑ l, ∑ k, ∑ i, ∑ j, G l k l * C i j * G k i j :=
      (rotate_four (fun l k i j => G l k l * C i j * G k i j)).symm
    _ = ∑ l, ∑ i, ∑ j, ∑ k, G l k l * C i j * G k i j :=
      Finset.sum_congr rfl fun l _ => rotate_three (fun k i j => G l k l * C i j * G k i j)
    _ = P := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by
        rw [hG k l k]
        ring
  have hfirst : (∑ k, ∑ i, ∑ j, ∑ l, G i k l * C l j * G k i j) = Q := calc
    _ = ∑ k, ∑ j, ∑ l, ∑ i, G i k l * C l j * G k i j :=
      Finset.sum_congr rfl fun k _ => rotate_three (fun i j l => G i k l * C l j * G k i j)
    _ = ∑ k, ∑ l, ∑ j, ∑ i, G i k l * C l j * G k i j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = Q := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by
        rw [hG l k i, hG k l j]
        ring
  have hsecond : (∑ k, ∑ i, ∑ j, ∑ l, G j k l * C i l * G k i j) = Q := calc
    _ = ∑ k, ∑ j, ∑ i, ∑ l, G j k l * C i l * G k i j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, ∑ l, G i k l * C l j * G k i j :=
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by
          rw [hC.apply l j, hG k j i]
    _ = Q := hfirst
  have ha : (∑ k, ∑ i, ∑ j, D k i j * G k i j) = P - Q - Q := by
    simp only [hD, Finset.sum_mul, sub_mul, Finset.sum_sub_distrib, htrace, hfirst, hsecond]
  have hdiv (i : Axis) : (∑ k, D k i k) = -(∑ k, ∑ l, G i k l * C l k) := by
    have he : (∑ k, ∑ l, G l k l * C i k) = ∑ k, ∑ l, G k k l * C i l := calc
      _ = ∑ l, ∑ k, G l k l * C i k := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hG k l k]
    simp only [hD, Finset.sum_sub_distrib, he]
    abel
  have hb : (∑ k, ∑ i, ∑ j, D k i k * G j i j) = -P := calc
    _ = ∑ i, ∑ j, ∑ k, D k i k * G j i j := rotate_three _
    _ = -(∑ i, ∑ j, ∑ k, ∑ l, G i k l * C l k * G j i j) := by
      simp only [← Finset.sum_mul, hdiv, neg_mul, Finset.sum_neg_distrib]
    _ = -P := by
      congr 1
      calc
        _ = ∑ j, ∑ k, ∑ l, ∑ i, G i k l * C l k * G j i j := rotate_four _
        _ = ∑ j, ∑ l, ∑ k, ∑ i, G i k l * C l k * G j i j :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = P := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by
            rw [hG l j i, hG k l k]
            ring
  rw [ha, hb, hbulk]
  ring

theorem partialD_sum_products {f g : Axis → Axis → Function3} {x : Space3}
    (hf : ∀ i j, DifferentiableAt ℝ (f i j) x) (hg : ∀ i j, DifferentiableAt ℝ (g i j) x)
    (k : Axis) : partialD (fun y => ∑ i, ∑ j, f i j y * g i j y) k x =
      ∑ i, ∑ j, (f i j x * partialD (g i j) k x + g i j x * partialD (f i j) k x) := by
  rw [partialD_sum _ (f := fun i y => ∑ j, f i j y * g i j y)
    (fun i _ => DifferentiableAt.fun_sum fun j _ => (hf i j).mul (hg i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [partialD_sum _ (f := fun j y => f i j y * g i j y) (fun j _ => (hf i j).mul (hg i j))]
  exact Finset.sum_congr rfl fun j _ => partialD_mul (hf i j) (hg i j) k

private theorem partialD_connFlux {h : Metric3} (hh : MatSmooth 2 h)
    (hp : ∀ x, 0 < (h x).det) (k : Axis) (x : Space3) :
    partialD (fun y => connFlux (densInv h y) (gamma3 h y) k) k x =
      (∑ i, ∑ j, (densInv h x i j * partialD (fun y => gamma3 h y k i j) k x +
        gamma3 h x k i j * matD (densInv h) k x i j)) -
      (∑ i, ∑ j, (densInv h x i k * partialD (fun y => gamma3 h y j i j) k x +
        gamma3 h x j i j * matD (densInv h) k x i k)) := by
  have hc (i j : Axis) := (densInv_smooth hh hp).differentiable le_rfl i j x
  have hg (a i j : Axis) : DifferentiableAt ℝ (fun y => gamma3 h y a i j) x :=
    (christ_smooth hh hp i).differentiable le_rfl a j x
  let A : Function3 := fun y => ∑ i, ∑ j, densInv h y i j * gamma3 h y k i j
  let B : Function3 := fun y => ∑ i, ∑ j, densInv h y i k * gamma3 h y j i j
  have hA : DifferentiableAt ℝ A x :=
    DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => (hc i j).mul (hg k i j)
  have hB : DifferentiableAt ℝ B x :=
    DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => (hc i k).mul (hg j i j)
  change partialD (fun y => A y - B y) k x = _
  have hsub : partialD (fun y => A y - B y) k x = partialD A k x - partialD B k x := by
    simp only [partialD, fderiv_fun_sub hA hB, _root_.sub_apply]
  rw [hsub]
  exact congrArg₂ (· - ·)
    (partialD_sum_products (fun i j => hc i j) (fun i j => hg k i j) k)
    (partialD_sum_products (fun i _ => hc i k) (fun i j => hg j i j) k)

theorem curvatureVolume_eq_div_connFlux_add_connBulk {h : Metric3} (hh : MatSmooth 2 h)
    (hs : ∀ x, (h x).IsSymm) (hp : ∀ x, 0 < (h x).det) (x : Space3) :
    curvatureVolume h x = divergence (fun k y => connFlux (densInv h y) (gamma3 h y) k) x +
      connBulk (densInv h x) (gamma3 h x) := by
  let C := densInv h x
  let G := gamma3 h x
  let D (k i j : Axis) := matD (densInv h) k x i j
  let dΓ (k a i j : Axis) := partialD (fun y => gamma3 h y a i j) k x
  let L := (∑ k, ∑ i, ∑ j, C i j * dΓ k k i j) - (∑ k, ∑ i, ∑ j, C i k * dΓ k j i j)
  have hvol : curvatureVolume h x = L - connBulk C G := by
    have hcurv : curvatureVolume h x = ∑ i, ∑ j, C i j * ricci3 h x i j := by
      simp only [curvatureVolume, scalar3, C, densInv, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
        mul_assoc]
    rw [hcurv]
    change (∑ i, ∑ j, C i j * ∑ k, (dΓ k k i j - dΓ j k i k +
      ∑ l, (G k k l * G l i j - G k j l * G l i k))) = L - connBulk C G
    simp only [L, connBulk, Finset.mul_sum, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    have ha : (∑ i, ∑ j, ∑ k, C i j * dΓ k k i j) = ∑ k, ∑ i, ∑ j, C i j * dΓ k k i j :=
      (rotate_three fun k i j => C i j * dΓ k k i j).symm
    have hb : (∑ i, ∑ j, ∑ k, C i j * dΓ j k i k) = ∑ k, ∑ i, ∑ j, C i k * dΓ k j i j :=
      Finset.sum_comm
    rw [ha, hb]
    ring
  have hflux : divergence (fun k y => connFlux (densInv h y) (gamma3 h y) k) x =
      L + ((∑ k, ∑ i, ∑ j, D k i j * G k i j) - (∑ k, ∑ i, ∑ j, D k i k * G j i j)) := by
    simp only [divergence, partialD_connFlux hh hp, L, D, G, C, dΓ, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    have hcomm (k i j a b c : Axis) :
        gamma3 h x a b c * matD (densInv h) k x i j =
          matD (densInv h) k x i j * gamma3 h x a b c := mul_comm _ _
    simp only [hcomm]
    ring
  have hC : C.IsSymm := by
    change (Real.sqrt (h x).det • (h x)⁻¹)ᵀ = Real.sqrt (h x).det • (h x)⁻¹
    rw [transpose_smul, (hs x).inv.eq]
  have hD := density_products C G D hC (fun a i j => gamma_symm hs a i j x)
    (fun k i j => matD_densInv hh hs hp k i j x)
  rw [hvol, hflux, hD]
  ring

end QG.Geometry
