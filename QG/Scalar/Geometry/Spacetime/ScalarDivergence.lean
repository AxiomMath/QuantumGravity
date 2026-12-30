import QG.Scalar.Geometry.Spacetime.ADMScalarCurrent
import QG.Scalar.Geometry.Spacetime.MetricDifferential

/-! The spacetime wave operator in divergence form, local to a smooth slab. -/

noncomputable section
open Filter QG.ScalarModel Matrix
open scoped Classical Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.ADM

open Gauge (d4_mul d4_sum gamma matrixD)

private theorem gamma_local {g G : Metric4} {x : Four} (he : G =ᶠ[𝓝 x] g) :
    (∀ i, matrixD G i x = matrixD g i x) ∧ (∀ i, gamma G i x = gamma g i x) := by
  have hd (i a b : Index) :
      d4 (fun p => G p a b) i x = d4 (fun p => g p a b) i x :=
    congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 i)) ((he.fun_comp fun M => M a b).fderiv_eq)
  exact ⟨fun i => Matrix.ext (hd i), fun i => Matrix.ext fun a b => by
    simp only [Gauge.gamma_apply, connection, he.eq_of_nhds, hd]⟩

/-- The coordinate connection is compatible with a metric symmetric near the point. -/
theorem connection_local {g : Metric4} {x : Four} (hs : ∀ᶠ p in 𝓝 x, (g p).IsSymm)
    (hn : IsUnit (g x).det) :
    (∀ i, matrixD g i x = (gamma g i x)ᵀ * g x + g x * gamma g i x) ∧
      ∀ i j a, gamma g i x a j = gamma g j x a i := by
  let G : Metric4 := fun p => (2 : ℝ)⁻¹ • (g p + (g p)ᵀ)
  have hG (p : Four) : (G p)ᵀ = G p := by
    simp only [G, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  have he : G =ᶠ[𝓝 x] g := hs.mono fun p hp => by
    rw [show G p = (2 : ℝ)⁻¹ • (g p + (g p)ᵀ) from rfl, hp.eq, ← two_smul ℝ,
      smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
  obtain ⟨hd, hγ⟩ := gamma_local he
  refine ⟨fun i => ?_, fun i j a => ?_⟩
  · simpa only [hd, hγ, he.eq_of_nhds] using
      Gauge.gamma_compatible hG i x (by simpa only [he.eq_of_nhds] using hn)
  · simpa only [hγ] using Gauge.gamma_torsion hG i j a x

private def densityInv (g : Metric4) (x : Four) : Tensor := massElement (g x) • (g x)⁻¹

private theorem densityInv_differentiableAt {g : Metric4} {x : Four}
    (hg : DifferentiableAt ℝ g x) (hn : (g x).det < 0) :
    DifferentiableAt ℝ (densityInv g) x :=
  (massElement_differentiableAt hg hn).smul
    (matrix_inv_differentiableAt hg (isUnit_iff_ne_zero.mpr hn.ne))

private theorem densityInv_entry_differentiableAt {g : Metric4} {x : Four}
    (hg : DifferentiableAt ℝ g x) (hn : (g x).det < 0) (i j : Index) :
    DifferentiableAt ℝ (fun p => densityInv g p i j) x := by
  let e : Tensor →ₗ[ℝ] ℝ :=
    { toFun := fun M => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact e.toContinuousLinearMap.differentiableAt.comp x (densityInv_differentiableAt hg hn)

private theorem d4_densityInv {g : Metric4} {x : Four}
    (hg : DifferentiableAt ℝ g x) (hn : (g x).det < 0)
    (hc : ∀ i, matrixD g i x = (gamma g i x)ᵀ * g x + g x * gamma g i x)
    (i : Index) :
    matrixD (densityInv g) i x =
      massElement (g x) • ((gamma g i x).trace • (g x)⁻¹ -
        (g x)⁻¹ * (gamma g i x)ᵀ - gamma g i x * (g x)⁻¹) := by
  let B := (g x)⁻¹
  let A := gamma g i x
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr hn.ne
  have htrace : (B * matrixD g i x).trace / 2 = A.trace := by
    rw [hc i, Matrix.mul_add, ← Matrix.mul_assoc B (g x) A, nonsing_inv_mul _ hu, one_mul,
      Matrix.trace_add, ← Matrix.mul_assoc, Matrix.trace_mul_comm (B * Aᵀ) (g x),
      ← Matrix.mul_assoc (g x) B Aᵀ, mul_nonsing_inv _ hu, one_mul,
      Matrix.trace_transpose]
    ring
  have hprod : B * matrixD g i x * B = B * Aᵀ + A * B := by
    rw [hc i, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc B Aᵀ (g x),
      Matrix.mul_assoc (B * Aᵀ) (g x) B, mul_nonsing_inv _ hu, mul_one,
      ← Matrix.mul_assoc B (g x) A, nonsing_inv_mul _ hu, one_mul]
  have hInv := matrix_inv_differentiableAt hg hu
  ext a b
  have hentry : DifferentiableAt ℝ (fun p => (g p)⁻¹ a b) x := by
    let e : Tensor →ₗ[ℝ] ℝ :=
      { toFun := fun M => M a b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact e.toContinuousLinearMap.differentiableAt.comp x hInv
  change d4 (fun p => massElement (g p) * (g p)⁻¹ a b) i x = _
  rw [d4_mul (massElement_differentiableAt hg hn) hentry, d4_massElement hg hn, htrace]
  change _ + massElement (g x) * matrixD (fun p => (g p)⁻¹) i x a b = _
  rw [matrixD_inv hg hu, hprod]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply, smul_eq_mul]
  ring

private theorem densityInv_divergence {g : Metric4} {x : Four}
    (hg : DifferentiableAt ℝ g x) (hn : (g x).det < 0)
    (hs : ∀ᶠ p in 𝓝 x, (g p).IsSymm) (j : Index) :
    ∑ i, d4 (fun p => densityInv g p i j) i x =
      -(massElement (g x) * ∑ i, ∑ k, (g x)⁻¹ i k * gamma g i x j k) := by
  obtain ⟨hc, ht⟩ := connection_local hs (isUnit_iff_ne_zero.mpr hn.ne)
  change ∑ i, matrixD (densityInv g) i x i j = _
  simp only [d4_densityInv hg hn hc, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have htr : (∑ i, (gamma g i x).trace * (g x)⁻¹ i j) =
      ∑ i, ∑ k, gamma g i x i k * (g x)⁻¹ k j := by
    simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [ht k i i]
  rw [htr]
  ring

private theorem gradient_differentiableAt {φ : Function4} {x : Four}
    (hφ : ContDiffAt ℝ 2 φ x) (i : Index) : DifferentiableAt ℝ (d4 φ i) x :=
  ((hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero

private theorem scalarCurrent_eq (g : Metric4) (φ : Function4) (i : Index) :
    scalarCurrent g φ i = fun p => ∑ j, densityInv g p i j * d4 φ j p := by
  funext p
  simp only [scalarCurrent, mulVec, dotProduct, Finset.mul_sum, densityInv, Matrix.smul_apply,
    smul_eq_mul, mul_assoc]

theorem scalarCurrent_differentiableAt {g : Metric4} {φ : Function4} {x : Four}
    (hg : DifferentiableAt ℝ g x) (hn : (g x).det < 0) (hφ : ContDiffAt ℝ 2 φ x)
    (i : Index) : DifferentiableAt ℝ (scalarCurrent g φ i) x := by
  rw [scalarCurrent_eq]
  exact DifferentiableAt.fun_sum fun j _ => (densityInv_entry_differentiableAt hg hn i j).mul
    (gradient_differentiableAt hφ j)

theorem scalarCurrent_divergence {g : Metric4} {φ : Function4} {x : Four}
    (hg : DifferentiableAt ℝ g x) (hn : (g x).det < 0)
    (hs : ∀ᶠ p in 𝓝 x, (g p).IsSymm) (hφ : ContDiffAt ℝ 2 φ x) :
    ∑ i, d4 (scalarCurrent g φ i) i x = massElement (g x) * box g φ x := by
  simp only [scalarCurrent_eq]
  have hp (i : Index) : d4 (fun p => ∑ j, densityInv g p i j * d4 φ j p) i x =
      ∑ j, (d4 (fun p => densityInv g p i j) i x * d4 φ j x +
        densityInv g x i j * d4 (d4 φ j) i x) := by
    exact (d4_sum (f := fun j p => densityInv g p i j * d4 φ j p) Finset.univ
      (fun j _ => (densityInv_entry_differentiableAt hg hn i j).mul
        (gradient_differentiableAt hφ j)) i).trans
      (Finset.sum_congr rfl fun j _ => d4_mul (densityInv_entry_differentiableAt hg hn i j)
        (gradient_differentiableAt hφ j) i)
  simp only [hp, Finset.sum_add_distrib]
  have h₁ : (∑ i, ∑ j, d4 (fun p => densityInv g p i j) i x * d4 φ j x) =
      -(massElement (g x) *
        ∑ i, ∑ j, (g x)⁻¹ i j * ∑ k, connection g x k i j * d4 φ k x) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, densityInv_divergence hg hn hs, neg_mul,
      Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
    apply congrArg (fun v : ℝ => -(massElement (g x) * v))
    calc
      _ = ∑ i, ∑ k, ∑ j, ((g x)⁻¹ i j * gamma g i x k j) * d4 φ k x := by
        simp only [Finset.sum_mul]
        exact Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i _ => by
        rw [Finset.sum_comm]
        simp only [Gauge.gamma_apply, Finset.mul_sum, mul_assoc]
  rw [h₁]
  simp only [densityInv, Matrix.smul_apply, smul_eq_mul, box, mul_sub,
    Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  ring

end QG.Scalar.Geometry.ADM
