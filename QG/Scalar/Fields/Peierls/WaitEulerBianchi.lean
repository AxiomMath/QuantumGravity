import QG.Scalar.Fields.Slices.WaitBianchiBackground

/-! The scalar stress contribution to the contracted differential identity. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry.ADM (connection_local)
open QG.Scalar.Geometry.Gauge (d4_mul gamma_apply matrixD_apply)

def scalarCovariantHessianEntry (g : Metric4) (φ : Function4) (k j : Index) (p : Four) : ℝ :=
  d4 (d4 φ j) k p - ∑ a, connection g p a k j * d4 φ a p

theorem scalarCovariantHessianEntry_symm {g : Metric4} {φ : Function4} {p : Four}
    (hφ : ContDiffAt ℝ 2 φ p) (hgs : ∀ᶠ q in 𝓝 p, (g q).IsSymm)
    (hu : IsUnit (g p).det) (k j : Index) :
    scalarCovariantHessianEntry g φ k j p = scalarCovariantHessianEntry g φ j k p := by
  have ht (a : Index) : connection g p a k j = connection g p a j k :=
    (connection_local hgs hu).2 k j a
  have hd := (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hmix : d4 (d4 φ j) k p = d4 (d4 φ k) j p := by
    unfold d4
    simp [fderiv_clm_apply hd (differentiableAt_const _)]
    exact hφ.isSymmSndFDerivAt (by norm_num) _ _
  simp only [scalarCovariantHessianEntry, hmix, ht]

/-- The covariant derivative of the Ricci defect with the scalar gradient moved to the left. -/
def ricciScalarCovariantDerivative (γ : ℝ) (g : Metric4) (φ : Function4)
    (k b j : Index) (p : Four) : ℝ :=
  ricciCovariantDerivative g k b j p -
    γ / 2 * (scalarCovariantHessianEntry g φ k b p * d4 φ j p + d4 φ b p * scalarCovariantHessianEntry g φ k j p)

theorem ricciScalarCovariantDerivative_eq {g : Metric4} {φ : Function4} {p : Four}
    (hφ : ContDiffAt ℝ 2 φ p) (γ : ℝ) (k b j : Index)
    (hR : DifferentiableAt ℝ (fun q => ricci g q b j) p) :
    ricciScalarCovariantDerivative γ g φ k b j p =
      d4 (fun q => ricci g q b j - γ / 2 * (d4 φ b q * d4 φ j q)) k p -
        ∑ a, (connection g p a k b * (ricci g p a j - γ / 2 * (d4 φ a p * d4 φ j p)) +
          connection g p a k j * (ricci g p b a - γ / 2 * (d4 φ b p * d4 φ a p))) := by
  have hdiff (a : Index) : DifferentiableAt ℝ (d4 φ a) p :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).clm_apply
      (g := fun _ : Four => unit4 a) contDiffAt_const).differentiableAt one_ne_zero
  let B (q : Four) := d4 φ b q * d4 φ j q
  have hB : DifferentiableAt ℝ B p := (hdiff b).mul (hdiff j)
  have hD : d4 (fun q => ricci g q b j - γ / 2 * B q) k p =
      d4 (fun q => ricci g q b j) k p - γ / 2 * d4 B k p := by
    dsimp only [d4]
    rw [fderiv_fun_sub hR (hB.const_mul _), fderiv_const_mul hB]
    rfl
  have hprod : d4 B k p = d4 (d4 φ b) k p * d4 φ j p + d4 φ b p * d4 (d4 φ j) k p :=
    d4_mul (hdiff b) (hdiff j) k
  rw [hD, hprod]
  simp only [ricciScalarCovariantDerivative, ricciCovariantDerivative, scalarCovariantHessianEntry, matrixD_apply,
    mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hA : (∑ a, γ / 2 * (connection g p a k b * d4 φ a p * d4 φ j p)) =
      ∑ a, connection g p a k b * (γ / 2 * (d4 φ a p * d4 φ j p)) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have hB' : (∑ a, γ / 2 * (d4 φ b p * (connection g p a k j * d4 φ a p))) =
      ∑ a, connection g p a k j * (γ / 2 * (d4 φ b p * d4 φ a p)) :=
    Finset.sum_congr rfl fun _ _ => by ring
  simp only [mul_add, mul_sub, Finset.mul_sum]
  rw [hA, hB']
  ring

private theorem scalarGradient_contraction {G H : Tensor} (hG : G.IsSymm) (hH : H.IsSymm)
    (v : Form4) (k : Index) :
    (∑ b, ∑ j, G b j * (H j b * v k + v b * H j k -
      (H k b * v j + v b * H k j) / 2)) = (∑ b, ∑ j, G b j * H j b) * v k := by
  have hs : (∑ b, ∑ j, G b j * (H k b * v j)) =
      ∑ b, ∑ j, G b j * (v b * H j k) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by
      rw [hG.apply b j, hH.apply j k, mul_comm (H j k) (v b)]
  have ht : (∑ b, ∑ j, G b j * (v b * H k j)) =
      ∑ b, ∑ j, G b j * (v b * H j k) := by
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by
      rw [hH.apply k j]
  calc
    _ = (∑ b, ∑ j, G b j * (H j b * v k)) + (∑ b, ∑ j, G b j * (v b * H j k)) -
        ((∑ b, ∑ j, G b j * (H k b * v j)) + (∑ b, ∑ j, G b j * (v b * H k j))) / 2 := by
      simp only [mul_sub, mul_add, ← mul_div_assoc, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.sum_div]
    _ = _ := by
      rw [hs, ht]
      simp only [← mul_assoc, ← Finset.sum_mul]
      ring

/-- The pointwise Einstein–scalar contracted identity on a smooth nonsingular metric domain. -/
theorem einsteinScalar_contracted_of_open_metric {g : Metric4} {φ : Function4}
    {S : Set Four} (hS : IsOpen S) (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hs : ∀ q ∈ S, (g q).IsSymm) (hu : ∀ q ∈ S, IsUnit (g q).det)
    {p : Four} (hp : p ∈ S) (hφ : ContDiffAt ℝ 2 φ p) (γ : ℝ) (k : Index) :
    (∑ b, ∑ j, (g p)⁻¹ b j * (ricciScalarCovariantDerivative γ g φ j b k p -
      ricciScalarCovariantDerivative γ g φ k b j p / 2)) =
      -γ / 2 * box g φ p * d4 φ k p := by
  let G := (g p)⁻¹
  let H : Tensor := Matrix.of fun i j => scalarCovariantHessianEntry g φ i j p
  let v : Form4 := fun i => d4 φ i p
  have hG : G.IsSymm := by
    change ((g p)⁻¹)ᵀ = (g p)⁻¹
    rw [Matrix.transpose_nonsing_inv, (hs p hp).eq]
  have hH : H.IsSymm := IsSymm.ext fun i j =>
    scalarCovariantHessianEntry_symm hφ (Filter.mem_of_superset (hS.mem_nhds hp) (fun q hq => hs q hq)) (hu p hp) j i
  have hR := bianchi_contract_of_open_metric hS hg hs hu hp k
  have hgrad := scalarGradient_contraction hG hH v k
  have hbox : box g φ p = ∑ b, ∑ j, G b j * H j b := by
    unfold box
    apply Finset.sum_congr rfl
    intro b _
    exact Finset.sum_congr rfl fun j _ => by
      change G b j * scalarCovariantHessianEntry g φ b j p = G b j * H j b
      rw [hH.apply b j]
      rfl
  have hL (b j : Index) : ricciScalarCovariantDerivative γ g φ j b k p -
      ricciScalarCovariantDerivative γ g φ k b j p / 2 =
      (ricciCovariantDerivative g j b k p - ricciCovariantDerivative g k b j p / 2) -
        γ / 2 * (H j b * v k + v b * H j k - (H k b * v j + v b * H k j) / 2) := by
    simp only [ricciScalarCovariantDerivative, H, v, Matrix.of_apply]
    ring
  have hpull (A B C : Index → Index → ℝ) :
      (∑ b, ∑ j, G b j * (A b j - B b j / 2 - C b j)) =
        (∑ b, ∑ j, G b j * A b j) - (∑ b, ∑ j, G b j * B b j) / 2 -
          ∑ b, ∑ j, G b j * C b j := by
    simp only [mul_sub, ← mul_div_assoc, Finset.sum_sub_distrib, ← Finset.sum_div]
  simp only [hL]
  rw [hpull]
  have hD : (∑ b, ∑ j, G b j * (γ / 2 * (H j b * v k + v b * H j k -
      (H k b * v j + v b * H k j) / 2))) = γ / 2 * box g φ p * v k := by
    calc
      _ = γ / 2 * (∑ b, ∑ j, G b j * (H j b * v k + v b * H j k -
          (H k b * v j + v b * H k j) / 2)) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [hgrad, ← hbox, mul_assoc]
  change (∑ b, ∑ j, G b j * ricciCovariantDerivative g j b k p) -
    (∑ b, ∑ j, G b j * ricciCovariantDerivative g k b j p) / 2 -
      (∑ b, ∑ j, G b j * (γ / 2 * (H j b * v k + v b * H j k -
        (H k b * v j + v b * H k j) / 2))) = -γ / 2 * box g φ p * v k
  rw [hD]
  change (∑ b, ∑ j, G b j * ricciCovariantDerivative g k b j p) =
    2 * ∑ b, ∑ j, G b j * ricciCovariantDerivative g j b k p at hR
  rw [hR]
  ring

end QG.Scalar.Fields
