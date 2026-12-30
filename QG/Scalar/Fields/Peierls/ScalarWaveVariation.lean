import QG.Scalar.Geometry.Spacetime.GaugeScalar

/-! First variation and gauge reduction of the scalar wave equation. -/

noncomputable section

open Filter Matrix
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry.Gauge

def affineMetric (g m : Metric4) (t : ℝ) : Metric4 := fun p => g p + t • m p

def affineScalar (φ ψ : Function4) (t : ℝ) : Function4 := fun p => φ p + t * ψ p

@[simp] theorem affineMetric_zero (g m : Metric4) : affineMetric g m 0 = g := by
  funext p
  simp [affineMetric]

@[simp] theorem affineScalar_zero (φ ψ : Function4) : affineScalar φ ψ 0 = φ := by
  funext p
  simp [affineScalar]

/-- Entrywise differentiation of the actual nonsingular matrix inverse along a real ray. -/
theorem hasDerivAt_inverseMetric_entry (g m : Tensor) (hg : IsUnit g.det) (i j : Index) :
    HasDerivAt (fun t : ℝ => (g + t • m)⁻¹ i j) ((-raise g m) i j) 0 := by
  let G := g.nonsingInvUnit hg
  have hray := ((hasDerivAt_id' (0 : ℝ)).smul_const m).const_add g
  rw [one_smul] at hray
  have hinv := hasFDerivAt_ringInverse (𝕜 := ℝ) G
  have hzero : g + (0 : ℝ) • m = (G : Tensor) := by simp [G, Matrix.nonsingInvUnit]
  have hinv' := hinv
  rw [← hzero] at hinv'
  have h := hinv'.comp_hasDerivAt (0 : ℝ) hray
  let E : Tensor →ₗ[ℝ] ℝ :=
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he := E.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h
  change HasDerivAt (fun t : ℝ => (Ring.inverse (g + t • m)) i j)
    ((-raise g m) i j) 0 at he
  simpa only [← Matrix.nonsing_inv_eq_ringInverse] using he

theorem d4_affine {φ ψ : Function4} {p : Four}
    (hφ : DifferentiableAt ℝ φ p) (hψ : DifferentiableAt ℝ ψ p) (t : ℝ) (i : Index) :
    d4 (affineScalar φ ψ t) i p = d4 φ i p + t * d4 ψ i p := by
  unfold d4 affineScalar
  rw [fderiv_fun_add hφ (hψ.const_mul t), fderiv_const_mul hψ]
  rfl

theorem differentiableAt_d4 {φ : Function4} {p : Four}
    (hφ : ContDiffAt ℝ 2 φ p) (i : Index) : DifferentiableAt ℝ (d4 φ i) p :=
  ((hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero

theorem d4_d4_affine {φ ψ : Function4} {p : Four} (hφ : ContDiffAt ℝ 2 φ p)
    (hψ : ContDiffAt ℝ 2 ψ p) (t : ℝ) (i j : Index) :
    d4 (d4 (affineScalar φ ψ t) j) i p = d4 (d4 φ j) i p + t * d4 (d4 ψ j) i p := by
  have he : d4 (affineScalar φ ψ t) j =ᶠ[𝓝 p] affineScalar (d4 φ j) (d4 ψ j) t := by
    filter_upwards [hφ.eventually (by simp), hψ.eventually (by simp)] with q hqφ hqψ
    exact d4_affine (hqφ.differentiableAt two_ne_zero) (hqψ.differentiableAt two_ne_zero) t j
  calc
    _ = d4 (affineScalar (d4 φ j) (d4 ψ j) t) i p :=
      congrArg (fun F : Four →L[ℝ] ℝ => F (unit4 i)) (he.fderiv_eq (𝕜 := ℝ))
    _ = _ := d4_affine (differentiableAt_d4 hφ j) (differentiableAt_d4 hψ j) t i

theorem hasDerivAt_affine_value (s d : ℝ) :
    HasDerivAt (fun t : ℝ => s + t * d) d 0 := by
  simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const d).const_add s

/-- The numerator with all indices down in the coordinate formula for the connection. -/
def connectionNumerator (g : Metric4) (p : Four) (b i j : Index) : ℝ :=
  matrixD g i p b j + matrixD g j p b i - matrixD g b p i j

theorem connection_eq_sum (g : Metric4) (p : Four) (a i j : Index) :
    connection g p a i j = (∑ b, (g p)⁻¹ a b * connectionNumerator g p b i j) / 2 := rfl

/-- The first variation of the connection, with one contravariant index. -/
def connectionVariation (g m : Metric4) (p : Four) (a i j : Index) : ℝ :=
  (∑ b, ((-raise (g p) (m p)) a b * connectionNumerator g p b i j +
    (g p)⁻¹ a b * connectionNumerator m p b i j)) / 2

theorem hasDerivAt_connection_affine {g m : Metric4} {p : Four}
    (hg : ∀ a b, DifferentiableAt ℝ (fun q => g q a b) p)
    (hm : ∀ a b, DifferentiableAt ℝ (fun q => m q a b) p)
    (hd : IsUnit (g p).det) (a i j : Index) :
    HasDerivAt (fun t => connection (affineMetric g m t) p a i j)
      (connectionVariation g m p a i j) 0 := by
  have hnum (b : Index) : HasDerivAt (fun t => connectionNumerator (affineMetric g m t) p b i j)
      (connectionNumerator m p b i j) 0 := by
    have he (t : ℝ) : connectionNumerator (affineMetric g m t) p b i j =
        connectionNumerator g p b i j + t * connectionNumerator m p b i j := by
      simp only [connectionNumerator, matrixD_apply]
      change d4 (affineScalar (fun q => g q b j) (fun q => m q b j) t) i p +
        d4 (affineScalar (fun q => g q b i) (fun q => m q b i) t) j p -
        d4 (affineScalar (fun q => g q i j) (fun q => m q i j) t) b p = _
      rw [d4_affine (hg b j) (hm b j), d4_affine (hg b i) (hm b i), d4_affine (hg i j) (hm i j)]
      ring
    simp only [he]
    exact hasDerivAt_affine_value ..
  have hinv (b : Index) :
      HasDerivAt (fun t => (affineMetric g m t p)⁻¹ a b) ((-raise (g p) (m p)) a b) 0 :=
    hasDerivAt_inverseMetric_entry (g p) (m p) hd a b
  simpa only [connection_eq_sum, connectionVariation, affineMetric_zero, Pi.mul_apply] using
    (HasDerivAt.fun_sum fun b _ => (hinv b).mul (hnum b)).div_const 2

/-- The contraction of the varied connection with the background inverse metric.
The index in this definition is raised. -/
def contractedConnectionVariation (g m : Metric4) (p : Four) (a : Index) : ℝ :=
  ∑ i, ∑ j, (g p)⁻¹ i j * connectionVariation g m p a i j

private theorem hasDerivAt_scalarHessian_affine {g m : Metric4} {φ ψ : Function4} {p : Four}
    (hg : ∀ a b, DifferentiableAt ℝ (fun q => g q a b) p)
    (hm : ∀ a b, DifferentiableAt ℝ (fun q => m q a b) p)
    (hd : IsUnit (g p).det) (hφ : ContDiffAt ℝ 2 φ p) (hψ : ContDiffAt ℝ 2 ψ p)
    (i j : Index) :
    HasDerivAt (fun t => scalarHessian (affineMetric g m t) (affineScalar φ ψ t) p i j)
      (scalarHessian g ψ p i j - ∑ a, connectionVariation g m p a i j * d4 φ a p) 0 := by
  have hfirst (a : Index) : HasDerivAt (fun t => d4 (affineScalar φ ψ t) a p) (d4 ψ a p) 0 := by
    simp only [d4_affine (hφ.differentiableAt two_ne_zero) (hψ.differentiableAt two_ne_zero)]
    exact hasDerivAt_affine_value ..
  have hsecond : HasDerivAt (fun t => d4 (d4 (affineScalar φ ψ t) j) i p) (d4 (d4 ψ j) i p) 0 := by
    simp only [d4_d4_affine hφ hψ]
    exact hasDerivAt_affine_value ..
  have hconn := HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) =>
    (hasDerivAt_connection_affine hg hm hd a i j).mul (hfirst a)
  convert hsecond.sub hconn using 1
  · rfl
  · simp only [scalarHessian, Matrix.of_apply, affineMetric_zero, affineScalar_zero,
      Finset.sum_add_distrib, gamma_apply]
    ring

/-- The metric and scalar first variation of the exact covariant wave operator. -/
def scalarWaveVariation (g m : Metric4) (φ ψ : Function4) (p : Four) : ℝ :=
  box g ψ p - contract (raise (g p) (m p)) (scalarHessian g φ p) -
    ∑ a, contractedConnectionVariation g m p a * d4 φ a p

theorem hasDerivAt_box_affine {g m : Metric4} {φ ψ : Function4} {p : Four}
    (hg : ∀ a b, DifferentiableAt ℝ (fun q => g q a b) p)
    (hm : ∀ a b, DifferentiableAt ℝ (fun q => m q a b) p)
    (hd : IsUnit (g p).det) (hφ : ContDiffAt ℝ 2 φ p) (hψ : ContDiffAt ℝ 2 ψ p) :
    HasDerivAt (fun t => box (affineMetric g m t) (affineScalar φ ψ t) p)
      (scalarWaveVariation g m φ ψ p) 0 := by
  have hcontract :
      (∑ i, ∑ j, (g p)⁻¹ i j * ∑ a, connectionVariation g m p a i j * d4 φ a p) =
        ∑ a, contractedConnectionVariation g m p a * d4 φ a p := by
    simp only [Finset.mul_sum, contractedConnectionVariation, Finset.sum_mul]
    calc
      _ = ∑ i, ∑ a, ∑ j, (g p)⁻¹ i j * (connectionVariation g m p a i j * d4 φ a p) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a, ∑ i, ∑ j, (g p)⁻¹ i j * (connectionVariation g m p a i j * d4 φ a p) :=
        Finset.sum_comm
      _ = _ := by simp only [mul_assoc]
  have h := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
    HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
      (hasDerivAt_inverseMetric_entry (g p) (m p) hd i j).mul
        (hasDerivAt_scalarHessian_affine hg hm hd hφ hψ i j)
  convert h using 1
  · rfl
  · simp only [scalarWaveVariation, box_eq_contract, contract, affineMetric_zero, affineScalar_zero,
      zero_smul, add_zero, Matrix.neg_apply, neg_mul, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib, hcontract]
    ring

/-- The raised gauge vector selected for the coupled Einstein–scalar system. -/
def scalarWaveGauge (γ : ℝ) (g m : Metric4) (φ ψ : Function4) (p : Four) : Form4 :=
  fun a => contractedConnectionVariation g m p a -
    γ * ψ p * ((g p)⁻¹ *ᵥ fun b => d4 φ b p) a

theorem scalarWaveVariation_add_gauge (γ : ℝ) (g m : Metric4)
    (φ ψ : Function4) (p : Four) :
    scalarWaveVariation g m φ ψ p + (∑ a, scalarWaveGauge γ g m φ ψ p a * d4 φ a p) =
      box g ψ p - contract (raise (g p) (m p)) (scalarHessian g φ p) -
        γ * ψ p * contract (g p)⁻¹ (scalarGradientSquare φ p) := by
  simp only [scalarWaveVariation, scalarWaveGauge, contract, scalarGradientSquare, Matrix.of_apply,
    Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  have hc (a : Index) :
      (∑ b, γ * ψ p * ((g p)⁻¹ a b * d4 φ b p) * d4 φ a p) =
        ∑ b, γ * ψ p * ((g p)⁻¹ a b * (d4 φ a p * d4 φ b p)) :=
    Finset.sum_congr rfl fun b _ => by ring
  simp_rw [hc]
  ring

theorem scalarWaveVariation_add_gauge_coordinate (γ : ℝ) (g m : Metric4)
    (φ ψ : Function4) (p : Four) :
    scalarWaveVariation g m φ ψ p + (∑ a, scalarWaveGauge γ g m φ ψ p a * d4 φ a p) =
      (∑ i, ∑ j, (g p)⁻¹ i j * d4 (d4 ψ j) i p) -
        (∑ a, (∑ i, ∑ j, (g p)⁻¹ i j * connection g p a i j) * d4 ψ a p) -
        contract (raise (g p) (m p)) (scalarHessian g φ p) -
        γ * ψ p * contract (g p)⁻¹ (scalarGradientSquare φ p) := by
  rw [scalarWaveVariation_add_gauge]
  congr 1
  congr 1
  simp only [box, mul_sub, Finset.sum_sub_distrib]
  congr 1
  simp only [Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ i, ∑ a, ∑ j, (g p)⁻¹ i j * (connection g p a i j * d4 ψ a p) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ j, (g p)⁻¹ i j * (connection g p a i j * d4 ψ a p) :=
      Finset.sum_comm
    _ = _ := by simp only [mul_assoc]

/-- Covariant derivative of the metric variation, in its two covariant slots. -/
def covariantMetricVariation (g m : Metric4) (p : Four) (i : Index) : Tensor :=
  matrixD m i p - (gamma g i p)ᵀ * m p - m p * gamma g i p

private def connectionLower (g : Metric4) (p : Four) (i : Index) : Tensor :=
  Matrix.of fun b j => connectionNumerator g p b i j / 2

private theorem gamma_eq_inverse_mul_lower (g : Metric4) (p : Four) (i : Index) :
    gamma g i p = (g p)⁻¹ * connectionLower g p i := by
  ext a j
  simp only [gamma_apply, connection_eq_sum, Matrix.mul_apply, connectionLower, Matrix.of_apply,
    mul_div_assoc, Finset.sum_div]

private theorem covariantMetricVariation_expand {g m : Metric4} {p : Four}
    (hm : (m p).IsSymm)
    (ht : ∀ a i j, connection g p a i j = connection g p a j i) (b i j : Index) :
    (covariantMetricVariation g m p i b j + covariantMetricVariation g m p j b i -
      covariantMetricVariation g m p b i j) / 2 =
      connectionLower m p i b j - (m p * gamma g i p) b j := by
  simp only [covariantMetricVariation, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    gamma_apply, connectionLower, Matrix.of_apply, connectionNumerator]
  have h₁ : (∑ a, connection g p a i b * m p a j) =
      ∑ a, connection g p a b i * m p a j := by simp only [ht _ i b]
  have h₂ : (∑ a, connection g p a j b * m p a i) =
      ∑ a, m p i a * connection g p a b j :=
    Finset.sum_congr rfl fun a _ => by rw [ht a j b, hm.apply a i, mul_comm]
  have h₃ : (∑ a, m p b a * connection g p a j i) =
      ∑ a, m p b a * connection g p a i j := by simp only [ht _ j i]
  rw [h₁, h₂, h₃]
  ring

private theorem connectionVariation_matrix (g m : Metric4) (p : Four) (i : Index) :
    (Matrix.of fun a j => connectionVariation g m p a i j) =
      (g p)⁻¹ * (connectionLower m p i - m p * gamma g i p) := by
  calc
    _ = (-raise (g p) (m p)) * connectionLower g p i +
        (g p)⁻¹ * connectionLower m p i := by
      ext a j
      simp only [connectionVariation, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply,
        connectionLower, mul_div_assoc, Finset.sum_div, Finset.sum_add_distrib, add_div]
    _ = _ := by
      rw [gamma_eq_inverse_mul_lower, raise, Matrix.mul_sub, Matrix.neg_mul]
      simp only [Matrix.mul_assoc, sub_eq_add_neg, add_comm]

/-- Covariant formula for the varied Levi-Civita connection. -/
theorem connectionVariation_eq_covariant {g m : Metric4} {p : Four} (hm : (m p).IsSymm)
    (ht : ∀ a i j, connection g p a i j = connection g p a j i) (a i j : Index) :
    connectionVariation g m p a i j =
      (∑ b, (g p)⁻¹ a b * (covariantMetricVariation g m p i b j +
        covariantMetricVariation g m p j b i - covariantMetricVariation g m p b i j)) / 2 := by
  have he := congrArg (fun A : Tensor => A a j) (connectionVariation_matrix g m p i)
  change connectionVariation g m p a i j =
    ∑ b, (g p)⁻¹ a b * (connectionLower m p i b j - (m p * gamma g i p) b j) at he
  rw [he]
  simp only [Finset.sum_div, mul_div_assoc, covariantMetricVariation_expand hm ht]

private theorem covariantMetricVariation_symm {m : Metric4} {p : Four}
    (hm : ∀ᶠ q in 𝓝 p, (m q).IsSymm) (g : Metric4) (i : Index) :
    (covariantMetricVariation g m p i).IsSymm := by
  have hd : (matrixD m i p).IsSymm := by
    ext a b
    have he : (fun q => m q a b) =ᶠ[𝓝 p] fun q => m q b a := hm.mono fun _ h => h.apply b a
    exact congrArg (fun F : Four →L[ℝ] ℝ => F (unit4 i)) (he.fderiv_eq (𝕜 := ℝ)).symm
  show (covariantMetricVariation g m p i)ᵀ = covariantMetricVariation g m p i
  rw [covariantMetricVariation, Matrix.transpose_sub, Matrix.transpose_sub,
    Matrix.transpose_mul, Matrix.transpose_mul, hd.eq, hm.self_of_nhds.eq, Matrix.transpose_transpose]
  abel

theorem connection_torsion_of_eventually_symm {g : Metric4} {p : Four}
    (hg : ∀ᶠ q in 𝓝 p, (g q).IsSymm) (a i j : Index) :
    connection g p a i j = connection g p a j i := by
  have he : (fun q => g q i j) =ᶠ[𝓝 p] fun q => g q j i := hg.mono fun _ h => h.apply j i
  have hD (b : Index) : matrixD g b p i j = matrixD g b p j i :=
    congrArg (fun F : Four →L[ℝ] ℝ => F (unit4 b)) (he.fderiv_eq (𝕜 := ℝ))
  simp only [connection_eq_sum, connectionNumerator, hD, add_comm]

/-- Lowering the index of the contracted connection variation yields the divergence
of the trace reversal, expressed with covariant derivatives in both terms. -/
theorem lowered_contractedConnectionVariation {g m : Metric4} {p : Four}
    (hg : ∀ᶠ q in 𝓝 p, (g q).IsSymm) (hm : ∀ᶠ q in 𝓝 p, (m q).IsSymm)
    (hd : IsUnit (g p).det) (b : Index) :
    (g p *ᵥ contractedConnectionVariation g m p) b =
      (∑ i, ∑ j, (g p)⁻¹ i j * covariantMetricVariation g m p i j b) -
        (∑ i, ∑ j, (g p)⁻¹ i j * covariantMetricVariation g m p b i j) / 2 := by
  let D := covariantMetricVariation g m p
  have ht := connection_torsion_of_eventually_symm hg
  have hsym (i j : Index) : D i b j = D i j b :=
    (covariantMetricVariation_symm hm g i).apply j b
  have hl (i j : Index) :
      (∑ a, g p b a * connectionVariation g m p a i j) =
        (D i b j + D j b i - D b i j) / 2 := by
    have he := congrArg (fun A : Tensor => (g p * A) b j) (connectionVariation_matrix g m p i)
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hd] at he
    exact he.trans (covariantMetricVariation_expand hm.self_of_nhds ht b i j).symm
  have hs :
      (∑ i, ∑ j, (g p)⁻¹ i j * D j b i) = ∑ i, ∑ j, (g p)⁻¹ i j * D i j b := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hg.self_of_nhds.inv.apply i j, hsym]
  have hc :
      (g p *ᵥ contractedConnectionVariation g m p) b =
        ∑ i, ∑ j, (g p)⁻¹ i j * (∑ a, g p b a * connectionVariation g m p a i j) := by
    simp only [Matrix.mulVec, dotProduct, contractedConnectionVariation, Finset.mul_sum]
    calc
      _ = ∑ i, ∑ a, ∑ j, g p b a * ((g p)⁻¹ i j * connectionVariation g m p a i j) :=
        Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ a, g p b a * ((g p)⁻¹ i j * connectionVariation g m p a i j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun a _ => by ring
  rw [hc]
  change _ = (∑ i, ∑ j, (g p)⁻¹ i j * D i j b) - (∑ i, ∑ j, (g p)⁻¹ i j * D b i j) / 2
  simp only [hl, ← mul_div_assoc, ← Finset.sum_div]
  simp only [mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hs]
  simp_rw [hsym]
  ring

/-- The covariant gauge vector in the scalar reduction. -/
theorem lowered_scalarWaveGauge (γ : ℝ) {g m : Metric4} (φ ψ : Function4) {p : Four}
    (hg : ∀ᶠ q in 𝓝 p, (g q).IsSymm) (hm : ∀ᶠ q in 𝓝 p, (m q).IsSymm)
    (hd : IsUnit (g p).det) (b : Index) :
    (g p *ᵥ scalarWaveGauge γ g m φ ψ p) b =
      (∑ i, ∑ j, (g p)⁻¹ i j * covariantMetricVariation g m p i j b) -
        (∑ i, ∑ j, (g p)⁻¹ i j * covariantMetricVariation g m p b i j) / 2 -
        γ * ψ p * d4 φ b p := by
  let dφ : Form4 := fun a => d4 φ a p
  change (g p *ᵥ (contractedConnectionVariation g m p -
    (γ * ψ p) • ((g p)⁻¹ *ᵥ dφ))) b = _
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd,
    Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    lowered_contractedConnectionVariation hg hm hd b]

end QG.Scalar.Fields
