import QG.Geometry.Hamiltonian.CurvatureBulk

/-! The exact two-metric curvature identity with boundary flux in the
difference of the Christoffel symbols. -/

noncomputable section
open Matrix
namespace QG.Geometry
open ScalarModel

private abbrev Connection := Axis → Axis → Axis → ℝ

private def densityDerivative (C : Mat3) (G : Connection) (k i j : Axis) : ℝ :=
  ∑ l, (G l k l * C i j - G i k l * C l j - G j k l * C i l)

private def fluxProduct (D G : Connection) : ℝ :=
  (∑ k, ∑ i, ∑ j, D k i j * G k i j) - ∑ k, ∑ i, ∑ j, D k i k * G j i j

private theorem sum_rotate_three (f : Axis → Axis → Axis → ℝ) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ j, ∑ k, ∑ i, f i j k := calc
  _ = ∑ j, ∑ i, ∑ k, f i j k := Finset.sum_comm
  _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem sum_reverse_three (f : Axis → Axis → Axis → ℝ) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ j, ∑ i, f i j k :=
  (sum_rotate_three f).trans Finset.sum_comm

private theorem sum_densityDerivative (C : Mat3) (G : Connection)
    (hG : ∀ a i j, G a i j = G a j i) (i : Axis) :
    (∑ k, densityDerivative C G k i k) = -(∑ k, ∑ l, G i k l * C l k) := by
  have he : (∑ k, ∑ l, G l k l * C i k) = ∑ k, ∑ l, G k k l * C i l := calc
    _ = ∑ l, ∑ k, G l k l * C i k := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hG k l k]
  simp only [densityDerivative, Finset.sum_sub_distrib, he]
  abel

private theorem density_flux_symmetric (C : Mat3) (G H : Connection) (hC : C.IsSymm)
    (hG : ∀ a i j, G a i j = G a j i) (hH : ∀ a i j, H a i j = H a j i) :
    fluxProduct (densityDerivative C G) H = fluxProduct (densityDerivative C H) G := by
  let T (A B : Connection) := ∑ k, ∑ i, ∑ j, ∑ l, A l k l * C i j * B k i j
  let P (A B : Connection) := ∑ k, ∑ i, ∑ j, ∑ l, A i k l * C l j * B k i j
  have hP : P G H = P H G := calc
    _ = ∑ i, ∑ k, ∑ j, ∑ l, G i k l * C l j * H k i j := Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ l, ∑ j, G i k l * C l j * H k i j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by
        rw [hC.apply l j]
        ring
  have hformula (A B : Connection) (hA : ∀ a i j, A a i j = A a j i)
      (hB : ∀ a i j, B a i j = B a j i) :
      fluxProduct (densityDerivative C A) B = T A B + T B A - (P A B + P A B) := by
    have hp : (∑ k, ∑ i, ∑ j, ∑ l, A j k l * C i l * B k i j) = P A B := calc
      _ = ∑ k, ∑ j, ∑ i, ∑ l, A j k l * C i l * B k i j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by
          rw [hC.apply l j, hB k j i]
    have hb : (∑ k, ∑ i, ∑ j, densityDerivative C A k i k * B j i j) = -T B A := calc
      _ = ∑ i, ∑ j, ∑ k, densityDerivative C A k i k * B j i j := sum_rotate_three _
      _ = -(∑ i, ∑ j, ∑ k, ∑ l, A i k l * C l k * B j i j) := by
        simp only [← Finset.sum_mul, sum_densityDerivative C A hA, neg_mul, Finset.sum_neg_distrib]
      _ = -T B A := by
        congr 1
        calc
          _ = ∑ i, ∑ l, ∑ k, ∑ j, A i k l * C l k * B j i j :=
            Finset.sum_congr rfl fun i _ => sum_reverse_three (fun j k l => A i k l * C l k * B j i j)
          _ = T B A := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by
              rw [hA k j i]
              ring
    rw [fluxProduct, hb]
    simp only [densityDerivative, Finset.sum_mul, sub_mul, Finset.sum_sub_distrib, hp]
    change T A B - P A B - P A B - -T B A = _
    ring
  rw [hformula G H hG hH, hformula H G hH hG, hP]
  ring

private theorem density_flux_polarized (C : Mat3) (G H : Connection) (hC : C.IsSymm)
    (hG : ∀ a i j, G a i j = G a j i) (hH : ∀ a i j, H a i j = H a j i) :
    fluxProduct (densityDerivative C G) H = connBulk C G + connBulk C H - connBulk C (G + H) := by
  have hadd (k i j : Axis) : densityDerivative C (G + H) k i j =
      densityDerivative C G k i j + densityDerivative C H k i j := by
    simp only [densityDerivative, Pi.add_apply, add_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    ring
  have hsum : fluxProduct (densityDerivative C (G + H)) (G + H) =
      fluxProduct (densityDerivative C G) G + fluxProduct (densityDerivative C H) H +
        fluxProduct (densityDerivative C G) H + fluxProduct (densityDerivative C H) G := by
    simp only [fluxProduct, hadd, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
    ring
  have hself (A : Connection) (hA : ∀ a i j, A a i j = A a j i) :
      fluxProduct (densityDerivative C A) A = -2 * connBulk C A :=
    density_products C A (densityDerivative C A) hC hA fun _ _ _ => rfl
  have hGH (a i j : Axis) : (G + H) a i j = (G + H) a j i := by
    simp only [Pi.add_apply, hG a i j, hH a i j]
  rw [hself _ hGH, hself G hG, hself H hH, ← density_flux_symmetric C G H hC hG hH] at hsum
  linarith

private theorem connBulk_sub (C : Mat3) (G H : Connection) :
    connBulk C (G - H) = 2 * connBulk C G + 2 * connBulk C H - connBulk C (G + H) := by
  simp only [connBulk, Pi.add_apply, Pi.sub_apply, add_mul, mul_add, sub_mul, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

private def connectionDerivative (C : Mat3) (dG : Axis → Connection) : ℝ :=
  (∑ k, ∑ i, ∑ j, C i j * dG k k i j) - ∑ k, ∑ i, ∑ j, C i k * dG k j i j

private theorem ricci_contract (C : Mat3) (h : Metric3) (x : Space3) :
    (∑ i, ∑ j, C i j * ricci3 h x i j) =
      connectionDerivative C (fun k a i j => partialD (fun y => gamma3 h y a i j) k x) -
        connBulk C (gamma3 h x) := by
  let dΓ (k a i j : Axis) := partialD (fun y => gamma3 h y a i j) k x
  let G := gamma3 h x
  change (∑ i, ∑ j, C i j * ∑ k, (dΓ k k i j - dΓ j k i k +
    ∑ l, (G k k l * G l i j - G k j l * G l i k))) = connectionDerivative C dΓ - connBulk C G
  simp only [connectionDerivative, connBulk, Finset.mul_sum, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have ha : (∑ i, ∑ j, ∑ k, C i j * dΓ k k i j) = ∑ k, ∑ i, ∑ j, C i j * dΓ k k i j :=
    (sum_rotate_three fun k i j => C i j * dΓ k k i j).symm
  have hb : (∑ i, ∑ j, ∑ k, C i j * dΓ j k i k) = ∑ k, ∑ i, ∑ j, C i k * dΓ k j i j :=
    Finset.sum_comm
  rw [ha, hb]
  ring

private theorem partialD_flux {C : Metric3} {A : Space3 → Connection} {x : Space3}
    (hC : ∀ i j, DifferentiableAt ℝ (fun y => C y i j) x)
    (hA : ∀ a i j, DifferentiableAt ℝ (fun y => A y a i j) x) (k : Axis) :
    partialD (fun y => connFlux (C y) (A y) k) k x =
      (∑ i, ∑ j, (C x i j * partialD (fun y => A y k i j) k x +
        A x k i j * matD C k x i j)) -
      ∑ i, ∑ j, (C x i k * partialD (fun y => A y j i j) k x +
        A x j i j * matD C k x i k) := by
  let a : Function3 := fun y => ∑ i, ∑ j, C y i j * A y k i j
  let b : Function3 := fun y => ∑ i, ∑ j, C y i k * A y j i j
  have ha : DifferentiableAt ℝ a x :=
    DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => (hC i j).mul (hA k i j)
  have hb : DifferentiableAt ℝ b x :=
    DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => (hC i k).mul (hA j i j)
  change partialD (fun y => a y - b y) k x = _
  have hd : partialD (fun y => a y - b y) k x = partialD a k x - partialD b k x := by
    simp only [partialD, fderiv_fun_sub ha hb, _root_.sub_apply]
  rw [hd]
  exact congrArg₂ (· - ·)
    (partialD_sum_products (fun i j => hC i j) (fun i j => hA k i j) k)
    (partialD_sum_products (fun i _ => hC i k) (fun i j => hA j i j) k)

theorem curvatureVolume_sub_eq {h g : Metric3} (hh : MatSmooth 2 h) (hg : MatSmooth 2 g)
    (hhs : ∀ x, (h x).IsSymm) (hgs : ∀ x, (g x).IsSymm)
    (hhp : ∀ x, 0 < (h x).det) (hgp : ∀ x, 0 < (g x).det) (x : Space3) :
    let D (y : Space3) (a i j : Axis) := gamma3 h y a i j - gamma3 g y a i j
    curvatureVolume h x - curvatureVolume g x =
      (∑ i, ∑ j, (densInv h x i j - densInv g x i j) * ricci3 g x i j) +
        divergence (fun k y => connFlux (densInv h y) (D y) k) x +
        connBulk (densInv h x) (D x) := by
  let C := densInv h x
  let G := gamma3 h x
  let D (y : Space3) (a i j : Axis) := gamma3 h y a i j - gamma3 g y a i j
  let dD (k a i j : Axis) := partialD (fun y => D y a i j) k x
  have hC (i j : Axis) := (densInv_smooth hh hhp).differentiable le_rfl i j x
  have hΓh (a i j : Axis) : DifferentiableAt ℝ (fun y => gamma3 h y a i j) x :=
    (christ_smooth hh hhp i).differentiable le_rfl a j x
  have hΓg (a i j : Axis) : DifferentiableAt ℝ (fun y => gamma3 g y a i j) x :=
    (christ_smooth hg hgp i).differentiable le_rfl a j x
  have hD (a i j : Axis) : DifferentiableAt ℝ (fun y => D y a i j) x :=
    (hΓh a i j).sub (hΓg a i j)
  have hΓsub : G - D x = gamma3 g x := by
    funext a i j
    simp only [Pi.sub_apply, G, D, sub_sub_cancel]
  have hlin : connectionDerivative C dD =
      connectionDerivative C (fun k a i j => partialD (fun y => gamma3 h y a i j) k x) -
      connectionDerivative C (fun k a i j => partialD (fun y => gamma3 g y a i j) k x) := by
    have hd (k a i j : Axis) : dD k a i j =
        partialD (fun y => gamma3 h y a i j) k x - partialD (fun y => gamma3 g y a i j) k x := by
      simp only [dD, D, partialD, fderiv_fun_sub (hΓh a i j) (hΓg a i j), _root_.sub_apply]
    simp only [connectionDerivative, hd, mul_sub, Finset.sum_sub_distrib]
    ring
  have hRicci : (∑ i, ∑ j, C i j * ricci3 h x i j) - (∑ i, ∑ j, C i j * ricci3 g x i j) =
      connectionDerivative C dD - connBulk C G + connBulk C (G - D x) := by
    rw [ricci_contract C h x, ricci_contract C g x, hlin, hΓsub]
    ring
  have hflux : divergence (fun k y => connFlux (densInv h y) (D y) k) x =
      connectionDerivative C dD + fluxProduct (densityDerivative C G) (D x) := by
    have hDC : (fun k i j => matD (densInv h) k x i j) = densityDerivative C G :=
      funext fun k => funext fun i => funext fun j => matD_densInv hh hhs hhp k i j x
    have hcomm (k i j a b c : Axis) :
        D x a b c * matD (densInv h) k x i j = matD (densInv h) k x i j * D x a b c := mul_comm _ _
    calc
      _ = connectionDerivative C dD + fluxProduct (fun k i j => matD (densInv h) k x i j) (D x) := by
        simp only [divergence, partialD_flux hC hD, connectionDerivative, fluxProduct, C, dD,
          Finset.sum_sub_distrib, Finset.sum_add_distrib, hcomm]
        ring
      _ = _ := by rw [hDC]
  have hCs : C.IsSymm := by
    change (Real.sqrt (h x).det • (h x)⁻¹)ᵀ = Real.sqrt (h x).det • (h x)⁻¹
    rw [transpose_smul, (hhs x).inv.eq]
  have hGs (a i j : Axis) : G a i j = G a j i := gamma_symm hhs a i j x
  have hDs (a i j : Axis) : D x a i j = D x a j i := by
    simp only [D, gamma_symm hhs a i j x, gamma_symm hgs a i j x]
  have hvol (m : Metric3) : curvatureVolume m x = ∑ i, ∑ j, densInv m x i j * ricci3 m x i j := by
    simp only [curvatureVolume, scalar3, densInv, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
      mul_assoc]
  change curvatureVolume h x - curvatureVolume g x =
    (∑ i, ∑ j, (C i j - densInv g x i j) * ricci3 g x i j) +
      divergence (fun k y => connFlux (densInv h y) (D y) k) x + connBulk C (D x)
  calc
    _ = (∑ i, ∑ j, (C i j - densInv g x i j) * ricci3 g x i j) +
        ((∑ i, ∑ j, C i j * ricci3 h x i j) - (∑ i, ∑ j, C i j * ricci3 g x i j)) := by
      simp only [hvol, sub_mul, Finset.sum_sub_distrib, C]
      ring
    _ = _ := by
      rw [hRicci, hflux, density_flux_polarized C G (D x) hCs hGs hDs, connBulk_sub]
      ring

end QG.Geometry
