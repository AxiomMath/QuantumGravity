import QG.Scalar.Fields.Peierls.WaitEulerLagrange
import QG.Scalar.Fields.Peierls.WaitGaugeEulerCovariance
import QG.Scalar.Integration.Charts.CurrentCovariance

/-! Coordinate Komar density for the Einstein–scalar action. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields
open QG.Scalar.Geometry.ADM (connection_local contDiffAt_metric_iff)
open QG.Scalar.Geometry.Gauge (coordinate coordinate_apply d4_mul d4_sum gamma_apply
  matrixD_apply linear_expansion ricci_eq_scalarDyad_of_fieldEq)
open private densityInv densityInv_entry_differentiableAt d4_densityInv
  from QG.Scalar.Geometry.Spacetime.ScalarDivergence

open private parameter_det_smooth parameter_inv_smooth parameter_connection_smooth
  from QG.Scalar.Fields.Peierls.WaitAffineRegularity
open private massElement_ray from QG.Scalar.Fields.Reconstruction.StressVariation
open private lie_entry_smooth from QG.Scalar.Fields.Peierls.WaitGaugeEulerCovariance
open private traceAdjust_traceAdjust from QG.Scalar.Geometry.Spacetime.HarmonicEinstein
open private boundaryFlux_direction_germ from QG.Scalar.Integration.Charts.CurrentCovariance

set_option autoImplicit false
set_option maxHeartbeats 2500000

/-- The vector derivative with the upper vector index and lower derivative index. -/
def faceVectorDerivative (g : Metric4) (X : Four → Four) (i a : Index) (q : Four) : ℝ :=
  d4 (fun p => at4 (X p) a) i q + ∑ b, connection g q a i b * at4 (X q) b

/-- The derivative of the original vector derivative, including its covariant slot. -/
def faceVectorHessian (g : Metric4) (X : Four → Four) (i j a : Index) (q : Four) : ℝ :=
  d4 (faceVectorDerivative g X j a) i q +
    ∑ b, (connection g q a i b * faceVectorDerivative g X j b q -
      connection g q b i j * faceVectorDerivative g X b a q)

private theorem faceVectorComponent_contDiffAt {X : Four → Four} {q : Four} {n : ℕ∞ω}
    (hX : ContDiffAt ℝ n X q) (a : Index) :
    ContDiffAt ℝ n (fun p => at4 (X p) a) q := by
  simpa only [Function.comp_def, coordinate_apply] using
    (coordinate a).contDiff.contDiffAt.comp q hX

private theorem faceD4_add {f k : Function4} {q : Four}
    (hf : DifferentiableAt ℝ f q) (hk : DifferentiableAt ℝ k q) (i : Index) :
    d4 (fun p => f p + k p) i q = d4 f i q + d4 k i q := by
  unfold d4
  rw [fderiv_fun_add hf hk]
  rfl

private theorem faceD4_sub {f k : Function4} {q : Four}
    (hf : DifferentiableAt ℝ f q) (hk : DifferentiableAt ℝ k q) (i : Index) :
    d4 (fun p => f p - k p) i q = d4 f i q - d4 k i q := by
  unfold d4
  rw [fderiv_fun_sub hf hk]
  rfl

private theorem faceD4_const_mul {f : Function4} {q : Four}
    (hf : DifferentiableAt ℝ f q) (a : ℝ) (i : Index) :
    d4 (fun p => a * f p) i q = a * d4 f i q := by
  unfold d4
  rw [fderiv_const_mul hf]
  rfl

private theorem faceD4_comm {f : Function4} {q : Four} (hf : ContDiffAt ℝ 2 f q)
    (i j : Index) : d4 (d4 f i) j q = d4 (d4 f j) i q := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  unfold d4
  simp [fderiv_clm_apply hd (differentiableAt_const _)]
  exact hf.isSymmSndFDerivAt (by norm_num) _ _

private theorem faceD4_vectorDerivative {g : Metric4} {X : Four → Four} {q : Four}
    (hX : ContDiffAt ℝ 2 X q)
    (hΓ : ∀ a i j, DifferentiableAt ℝ (fun p => connection g p a i j) q)
    (i j a : Index) :
    d4 (faceVectorDerivative g X j a) i q =
      d4 (d4 (fun p => at4 (X p) a) j) i q +
        ∑ b, (d4 (fun p => connection g p a j b) i q * at4 (X q) b +
          connection g q a j b * d4 (fun p => at4 (X p) b) i q) := by
  have hX₁ (a : Index) :=
    (faceVectorComponent_contDiffAt hX a).differentiableAt two_ne_zero
  have hprod (b : Index) :
      DifferentiableAt ℝ (fun p => connection g p a j b * at4 (X p) b) q :=
    (hΓ a j b).mul (hX₁ b)
  unfold faceVectorDerivative
  rw [faceD4_add (differentiableAt_d4 (faceVectorComponent_contDiffAt hX a) j)
    (DifferentiableAt.fun_sum fun b _ => hprod b), d4_sum Finset.univ (fun b _ => hprod b)]
  congr 1
  exact Finset.sum_congr rfl fun b _ => d4_mul (hΓ a j b) (hX₁ b) i

private theorem faceVectorDerivative_differentiableAt {g : Metric4} {X : Four → Four} {q : Four}
    (hX : ContDiffAt ℝ 2 X q)
    (hΓ : ∀ a i j, DifferentiableAt ℝ (fun p => connection g p a i j) q)
    (i a : Index) : DifferentiableAt ℝ (faceVectorDerivative g X i a) q := by
  unfold faceVectorDerivative
  exact (differentiableAt_d4 (faceVectorComponent_contDiffAt hX a) i).add
    (DifferentiableAt.fun_sum fun b _ =>
      (hΓ a i b).mul ((faceVectorComponent_contDiffAt hX b).differentiableAt two_ne_zero))

/-- Alternating the two covariant derivatives produces the literal coordinate curvature
with its stated index order. -/
theorem faceVectorHessian_commutator {g : Metric4} {X : Four → Four} {q : Four}
    (hX : ContDiffAt ℝ 2 X q)
    (hΓ : ∀ a i j, DifferentiableAt ℝ (fun p => connection g p a i j) q)
    (ht : ∀ a i j, connection g q a i j = connection g q a j i)
    (i j a : Index) :
    faceVectorHessian g X i j a q - faceVectorHessian g X j i a q =
      ∑ b, riemann g q a b i j * at4 (X q) b := by
  simp only [faceVectorHessian, faceD4_vectorDerivative hX hΓ,
    faceD4_comm (faceVectorComponent_contDiffAt hX a) j i, ht _ j i,
    faceVectorDerivative, riemann, Fin.sum_univ_four]
  ring

/-- The trace of the commutator is the Ricci term in the Noether identity. -/
theorem faceVectorHessian_ricciTrace {g : Metric4} {X : Four → Four} {q : Four}
    (hX : ContDiffAt ℝ 2 X q)
    (hΓ : ∀ a i j, DifferentiableAt ℝ (fun p => connection g p a i j) q)
    (ht : ∀ a i j, connection g q a i j = connection g q a j i)
    (i : Index) :
    (∑ b, (faceVectorHessian g X b i b q - faceVectorHessian g X i b b q)) =
      ∑ k, ricci g q k i * at4 (X q) k := by
  simp only [faceVectorHessian_commutator hX hΓ ht, ricci, Matrix.of_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- Komar two-index density in the order appropriate to `∂_b Q^{ab}`. -/
def faceKomarDensity (c : Constants) (g : Metric4) (X : Four → Four)
    (a b : Index) (q : Four) : ℝ :=
  c.gamma⁻¹ * ∑ k, (densityInv g q b k * faceVectorDerivative g X k a q -
    densityInv g q a k * faceVectorDerivative g X k b q)

theorem faceKomarDensity_skew (c : Constants) (g : Metric4) (X : Four → Four)
    (a b : Index) (q : Four) : faceKomarDensity c g X b a q = -faceKomarDensity c g X a b q := by
  simp only [faceKomarDensity, Finset.sum_sub_distrib]
  ring

private theorem faceDensityInv_d4 {g : Metric4} {q : Four}
    (hg : DifferentiableAt ℝ g q) (hd : (g q).det < 0)
    (hs : ∀ᶠ p in 𝓝 q, (g p).IsSymm) (a i j : Index) :
    d4 (fun p => densityInv g p i j) a q =
      (∑ b, connection g q b a b) * densityInv g q i j -
        ∑ b, (connection g q i a b * densityInv g q b j +
          connection g q j a b * densityInv g q i b) := by
  change QG.Scalar.Geometry.Gauge.matrixD (densityInv g) a q i j = _
  rw [d4_densityInv hg hd (connection_local hs (isUnit_iff_ne_zero.mpr hd.ne)).1]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.transpose_apply, smul_eq_mul, densityInv, gamma_apply, Fin.sum_univ_four]
  ring

/-- The skew density's coordinate divergence equals the covariant divergence,
with a single density factor retained in every contraction. -/
theorem faceKomarDensity_divergence {c : Constants} {g : Metric4} {X : Four → Four}
    {q : Four} (hg : DifferentiableAt ℝ g q) (hd : (g q).det < 0)
    (hs : ∀ᶠ p in 𝓝 q, (g p).IsSymm) (hX : ContDiffAt ℝ 2 X q)
    (hΓ : ∀ a i j, DifferentiableAt ℝ (fun p => connection g p a i j) q)
    (a : Index) :
    (∑ b, d4 (faceKomarDensity c g X a b) b q) = c.gamma⁻¹ *
      ∑ b, ∑ k, (densityInv g q b k * faceVectorHessian g X b k a q -
        densityInv g q a k * faceVectorHessian g X b k b q) := by
  let V := faceVectorDerivative g X
  let W := densityInv g
  have hV (i a : Index) := faceVectorDerivative_differentiableAt hX hΓ i a
  have hW (i j : Index) := densityInv_entry_differentiableAt hg hd i j
  have hprod (i j k l : Index) : DifferentiableAt ℝ (fun q => W q i j * V k l q) q :=
    (hW i j).mul (hV k l)
  have hD (b : Index) : d4 (faceKomarDensity c g X a b) b q = c.gamma⁻¹ *
      ∑ k, ((d4 (fun p => W p b k) b q * V k a q + W q b k * d4 (V k a) b q) -
        (d4 (fun p => W p a k) b q * V k b q + W q a k * d4 (V k b) b q)) := by
    let F (k : Index) (p : Four) := W p b k * V k a p - W p a k * V k b p
    have hF (k : Index) : DifferentiableAt ℝ (F k) q :=
      (hprod b k k a).sub (hprod a k k b)
    change d4 (fun p => c.gamma⁻¹ * ∑ k, F k p) b q = _
    rw [faceD4_const_mul (DifferentiableAt.fun_sum fun k _ => hF k)]
    congr 1
    rw [d4_sum (f := F) Finset.univ (fun k _ => hF k)]
    exact Finset.sum_congr rfl fun k _ => by
      change d4 (fun p => W p b k * V k a p - W p a k * V k b p) b q = _
      rw [faceD4_sub (hprod b k k a) (hprod a k k b), d4_mul (hW b k) (hV k a),
        d4_mul (hW a k) (hV k b)]
  have ht (a i j : Index) : connection g q a i j = connection g q a j i :=
    (connection_local hs (isUnit_iff_ne_zero.mpr hd.ne)).2 i j a
  have hWs (i j : Index) : W q i j = W q j i := by
    simp only [W, densityInv, Matrix.smul_apply]
    rw [hs.self_of_nhds.inv.apply i j]
  simp only [hD, ← Finset.mul_sum, W, faceDensityInv_d4 hg hd hs, faceVectorHessian,
    Fin.sum_univ_four, ← show V = faceVectorDerivative g X from rfl,
    ← show W = densityInv g from rfl]
  simp only [ht _ 1 0, ht _ 2 0, ht _ 2 1, ht _ 3 0, ht _ 3 1, ht _ 3 2,
    hWs 1 0, hWs 2 0, hWs 2 1, hWs 3 0, hWs 3 1, hWs 3 2]
  ring

private theorem faceMetricCompatible {g : Metric4} {q : Four}
    (hs : ∀ᶠ p in 𝓝 q, (g p).IsSymm) (hd : (g q).det < 0) (k i j : Index) :
    d4 (fun p => g p i j) k q =
      ∑ b, (connection g q b k i * g q b j + g q i b * connection g q b k j) := by
  have h := congrArg (fun M : Tensor => M i j)
    ((connection_local hs (isUnit_iff_ne_zero.mpr hd.ne)).1 k)
  simpa only [matrixD_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    gamma_apply, Finset.sum_add_distrib] using h

private theorem faceMetricLie {g : Metric4} {X : Four → Four} {q : Four}
    (hs : ∀ᶠ p in 𝓝 q, (g p).IsSymm) (hd : (g q).det < 0) (i j : Index) :
    QG.ScalarModel.Null.lie g X q i j =
      ∑ k, (g q j k * faceVectorDerivative g X i k q +
        g q i k * faceVectorDerivative g X j k q) := by
  have ht (a k l : Index) : connection g q a k l = connection g q a l k :=
    (connection_local hs (isUnit_iff_ne_zero.mpr hd.ne)).2 k l a
  have hti (k l : Index) : connection g q l k i = connection g q l i k := ht l k i
  have htj (k l : Index) : connection g q l k j = connection g q l j k := ht l k j
  have hsj (k : Index) := hs.self_of_nhds.apply j k
  simp only [QG.ScalarModel.Null.lie, Matrix.of_apply, faceVectorDerivative, faceMetricCompatible hs hd,
    hti, htj, hsj, Fin.sum_univ_four]
  ring

private def faceCovTensorDerivative (g h : Metric4) (i j k : Index) (q : Four) : ℝ :=
  d4 (fun p => h p j k) i q -
    ∑ l, (connection g q l i j * h q l k + connection g q l i k * h q j l)

private theorem faceCovMetricLie {g : Metric4} {X : Four → Four} {q : Four}
    (hs : ∀ᶠ p in 𝓝 q, (g p).IsSymm) (hd : ∀ᶠ p in 𝓝 q, (g p).det < 0)
    (hg : ∀ a b, DifferentiableAt ℝ (fun p => g p a b) q)
    (hX : ContDiffAt ℝ 2 X q)
    (hΓ : ∀ a i j, DifferentiableAt ℝ (fun p => connection g p a i j) q)
    (i j k : Index) :
    faceCovTensorDerivative g (QG.ScalarModel.Null.lie g X) i j k q =
      ∑ b, (g q k b * faceVectorHessian g X i j b q +
        g q j b * faceVectorHessian g X i k b q) := by
  let V := faceVectorDerivative g X
  let L := QG.ScalarModel.Null.lie g X
  have he (j k : Index) : (fun p => L p j k) =ᶠ[𝓝 q]
      fun p => ∑ b, (g p k b * V j b p + g p j b * V k b p) := by
    filter_upwards [hs.eventually_nhds, hd] with p hp hp'
    exact faceMetricLie hp hp' j k
  have hv (i b : Index) := faceVectorDerivative_differentiableAt hX hΓ i b
  have hD : d4 (fun p => L p j k) i q =
      ∑ b, ((d4 (fun p => g p k b) i q * V j b q + g q k b * d4 (V j b) i q) +
        (d4 (fun p => g p j b) i q * V k b q + g q j b * d4 (V k b) i q)) := by
    let F (b : Index) (p : Four) := g p k b * V j b p + g p j b * V k b p
    have hF (b : Index) : DifferentiableAt ℝ (F b) q :=
      ((hg k b).mul (hv j b)).add ((hg j b).mul (hv k b))
    have h := congrArg (fun A : Four →L[ℝ] ℝ => A (unit4 i)) (he j k).fderiv_eq
    change d4 (fun p => L p j k) i q = d4 (fun p => ∑ b, F b p) i q at h
    rw [h, d4_sum Finset.univ (f := F) (fun b _ => hF b)]
    exact Finset.sum_congr rfl fun b _ => by
      change d4 (fun p => g p k b * V j b p + g p j b * V k b p) i q = _
      have h₁ : DifferentiableAt ℝ (fun p => g p k b * V j b p) q := (hg k b).mul (hv j b)
      have h₂ : DifferentiableAt ℝ (fun p => g p j b * V k b p) q := (hg j b).mul (hv k b)
      rw [faceD4_add h₁ h₂, d4_mul (hg k b) (hv j b), d4_mul (hg j b) (hv k b)]
  change d4 (fun p => L p j k) i q -
      (∑ l, (connection g q l i j * L q l k + connection g q l i k * L q j l)) = _
  simp only [hD, show ∀ j k, L q j k = ∑ b, (g q k b * V j b q + g q j b * V k b q)
    from fun j k => (he j k).eq_of_nhds, faceMetricCompatible hs hd.self_of_nhds,
    faceVectorHessian, ← show V = faceVectorDerivative g X from rfl, Fin.sum_univ_four]
  ring

private theorem faceConnectionNumerator {g : Metric4} {q : Four}
    (hs : ∀ᶠ p in 𝓝 q, (g p).IsSymm) (hd : (g q).det < 0) (b i j : Index) :
    connectionNumerator g q b i j = 2 * ∑ l, g q b l * connection g q l i j := by
  have ht (a k l : Index) : connection g q a k l = connection g q a l k :=
    (connection_local hs (isUnit_iff_ne_zero.mpr hd.ne)).2 k l a
  simp only [connectionNumerator, matrixD_apply, faceMetricCompatible hs hd,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [ht l j i, ht l i b, ht l j b, hs.self_of_nhds.apply j l, hs.self_of_nhds.apply i l]
  ring

private theorem faceCovConnectionNumerator {g h : Metric4} {q : Four}
    (ht : ∀ a i j, connection g q a i j = connection g q a j i)
    (hh : (h q).IsSymm) (b i j : Index) :
    connectionNumerator h q b i j =
      faceCovTensorDerivative g h i b j q + faceCovTensorDerivative g h j b i q -
        faceCovTensorDerivative g h b i j q + 2 * ∑ l, h q b l * connection g q l i j := by
  simp only [connectionNumerator, matrixD_apply, faceCovTensorDerivative, Fin.sum_univ_four,
    ht _ i b, ht _ j b, ht _ j i, hh.apply i, hh.apply j]
  ring

private theorem faceConnectionVariation_cov {g h : Metric4} {q : Four}
    (hs : ∀ᶠ p in 𝓝 q, (g p).IsSymm) (hd : (g q).det < 0)
    (hh : (h q).IsSymm) (a i j : Index) :
    connectionVariation g h q a i j =
      (∑ b, (g q)⁻¹ a b *
        (faceCovTensorDerivative g h i b j q + faceCovTensorDerivative g h j b i q -
          faceCovTensorDerivative g h b i j q)) / 2 := by
  have ht (a k l : Index) : connection g q a k l = connection g q a l k :=
    (connection_local hs (isUnit_iff_ne_zero.mpr hd.ne)).2 k l a
  have hInv := isUnit_iff_ne_zero.mpr hd.ne
  let Z (k : Index) := connection g q k i j
  have hCancel : raise (g q) (h q) *ᵥ (g q *ᵥ Z) = (g q)⁻¹ *ᵥ (h q *ᵥ Z) := by
    rw [Matrix.mulVec_mulVec, raise, Matrix.mul_assoc ((g q)⁻¹ * h q), Matrix.nonsing_inv_mul _ hInv, Matrix.mul_one]
    rw [Matrix.mulVec_mulVec]
  have hcancel := congrFun hCancel a
  simp only [Matrix.mulVec, dotProduct, Z] at hcancel
  simp only [connectionVariation, faceConnectionNumerator hs hd,
    faceCovConnectionNumerator ht hh, Matrix.neg_apply]
  let D (b : Index) := faceCovTensorDerivative g h i b j q + faceCovTensorDerivative g h j b i q -
    faceCovTensorDerivative g h b i j q
  have hterm (b : Index) :
      -(raise (g q) (h q) a b) * (2 * ∑ l, g q b l * connection g q l i j) +
        (g q)⁻¹ a b * (D b + 2 * ∑ l, h q b l * connection g q l i j) =
      -2 * (raise (g q) (h q) a b * ∑ l, g q b l * connection g q l i j) +
        2 * ((g q)⁻¹ a b * ∑ l, h q b l * connection g q l i j) + (g q)⁻¹ a b * D b := by ring
  change (∑ b, (-(raise (g q) (h q) a b) *
       (2 * ∑ l, g q b l * connection g q l i j) +
       (g q)⁻¹ a b * (D b + 2 * ∑ l, h q b l * connection g q l i j))) / 2 =
     (∑ b, (g q)⁻¹ a b * D b) / 2
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hcancel]
  ring


private theorem facePotential_cov {c : Constants} {g : Metric4} {φ : Function4}
    {u : Source} {q : Four} (hs : ∀ᶠ p in 𝓝 q, (g p).IsSymm)
    (hd : (g q).det < 0) (hh : (u.1 q).IsSymm)
    (hDs : ∀ i j k, faceCovTensorDerivative g u.1 i j k q =
      faceCovTensorDerivative g u.1 i k j q)
    (a : Index) :
    let B := (g q)⁻¹
    let D (i : Index) := Matrix.of (fun j k => faceCovTensorDerivative g u.1 i j k q)
    einsteinScalarBoundaryFlux c g φ u a q = massElement (g q) *
      (c.gamma⁻¹ * (∑ i, ((B * D i * B) a i - B a i * (B * D i).trace)) -
        u.2 q * ∑ j, B a j * d4 φ j q) := by
  dsimp only
  let B := (g q)⁻¹
  let D (i : Index) := Matrix.of (fun j k => faceCovTensorDerivative g u.1 i j k q)
  have hΓ (a i j : Index) : connectionVariation g u.1 q a i j =
      (∑ b, B a b * (D i b j + D j b i - D b i j)) / 2 :=
    faceConnectionVariation_cov hs hd hh a i j
  have hB : B.IsSymm := hs.self_of_nhds.inv
  have hD (i j k : Index) : D i j k = D i k j := hDs i j k
  have hFlux :
      (∑ i, ∑ j, B i j * connectionVariation g u.1 q a j i) -
      (∑ i, ∑ j, B i a * connectionVariation g u.1 q j j i) =
        ∑ i, ((B * D i * B) a i - B a i * (B * D i).trace) := by
    simp only [hΓ, Matrix.mul_apply, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four,
      hD _ 1 0, hD _ 2 0, hD _ 2 1, hD _ 3 0, hD _ 3 1, hD _ 3 2,
      hB.apply a, hB.apply 0 1, hB.apply 0 2, hB.apply 1 2,
      hB.apply 0 3, hB.apply 1 3, hB.apply 2 3]
    ring
  unfold einsteinScalarBoundaryFlux
  change massElement (g q) * (c.gamma⁻¹ * _ - u.2 q * _) = _
  rw [hFlux]

/-- The actual boundary flux of the metric and scalar Lie variations. Its nondivergence
terms are the Ricci contraction and the transported scalar. -/
theorem facePotential_lie_komar {c : Constants} {g : Metric4} {φ : Function4}
    {X : Four → Four} {q : Four}
    (hs : ∀ᶠ p in 𝓝 q, (g p).IsSymm) (hd : ∀ᶠ p in 𝓝 q, (g p).det < 0)
    (hg : ContDiffAt ℝ 1 g q) (hX : ContDiffAt ℝ 2 X q)
    (hΓ : ∀ a i j, DifferentiableAt ℝ (fun p => connection g p a i j) q)
    (a : Index) :
    einsteinScalarBoundaryFlux c g φ
        (QG.ScalarModel.Null.movePoints g φ (0, 0) X) a q =
      (∑ b, d4 (faceKomarDensity c g X a b) b q) +
      massElement (g q) * (2*c.gamma⁻¹ *
        (∑ k, (g q)⁻¹ a k * ∑ b, ricci g q b k * at4 (X q) b) -
        fderiv ℝ φ q (X q) * ∑ j, (g q)⁻¹ a j * d4 φ j q) := by
  let u : Source := (QG.ScalarModel.Null.lie g X, fun p => fderiv ℝ φ p (X p))
  have hu : QG.ScalarModel.Null.movePoints g φ (0, 0) X = u := by
    simp [QG.ScalarModel.Null.movePoints, u]
  rw [hu]
  let B := (g q)⁻¹
  let G := g q
  let H (i : Index) := Matrix.of (fun a j => faceVectorHessian g X i j a q)
  let D (i : Index) := Matrix.of (fun j k => faceCovTensorDerivative g u.1 i j k q)
  have hLie (i j : Index) := faceMetricLie (X := X) hs hd.self_of_nhds i j
  have huSym : (u.1 q).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    change QG.ScalarModel.Null.lie g X q j i = QG.ScalarModel.Null.lie g X q i j
    simp only [hLie, add_comm]
  have hCov (i j k : Index) := faceCovMetricLie hs hd
    (fun a b => ((contDiffAt_metric_iff.mp hg) a b).differentiableAt one_ne_zero) hX hΓ i j k
  have hDs (i j k : Index) : faceCovTensorDerivative g u.1 i j k q =
      faceCovTensorDerivative g u.1 i k j q := by
    change faceCovTensorDerivative g (QG.ScalarModel.Null.lie g X) i j k q =
      faceCovTensorDerivative g (QG.ScalarModel.Null.lie g X) i k j q
    simp only [hCov, add_comm]
  rw [facePotential_cov hs hd.self_of_nhds huSym hDs a]
  have hG : G.IsSymm := hs.self_of_nhds
  have hInv : IsUnit G.det := isUnit_iff_ne_zero.mpr hd.self_of_nhds.ne
  have hBG : B * G = 1 := Matrix.nonsing_inv_mul _ hInv
  have hGB : G * B = 1 := Matrix.mul_nonsing_inv _ hInv
  have hD (i : Index) : D i = (H i)ᵀ * G + G * H i := by
    ext j k
    change faceCovTensorDerivative g (QG.ScalarModel.Null.lie g X) i j k q = _
    rw [hCov]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, H, Matrix.of_apply,
      ← Finset.sum_add_distrib, G]
    exact Finset.sum_congr rfl fun l _ => by
      have hkl : g q l k = g q k l := hG.apply k l
      rw [hkl]
      ring
  have hRaised (i : Index) : B * D i * B = B * (H i)ᵀ + H i * B := by
    rw [hD, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc B ((H i)ᵀ * G) B,
      Matrix.mul_assoc (H i)ᵀ G B, hGB, Matrix.mul_one,
      ← Matrix.mul_assoc B G (H i), hBG, Matrix.one_mul]
  have hTr (i : Index) : (B * D i).trace = 2 * (H i).trace := by
    rw [hD, Matrix.mul_add, ← Matrix.mul_assoc B G (H i), hBG, Matrix.one_mul,
      Matrix.trace_add, Matrix.trace_mul_comm B ((H i)ᵀ * G),
      Matrix.mul_assoc (H i)ᵀ G B, hGB, Matrix.mul_one, Matrix.trace_transpose]
    ring
  change massElement (g q) * (c.gamma⁻¹ * (∑ i, ((B * D i * B) a i -
      B a i * (B * D i).trace)) - _) = _
  simp only [hRaised, hTr]
  rw [faceKomarDensity_divergence (hg.differentiableAt one_ne_zero) hd.self_of_nhds hs hX hΓ]
  have ht (a i j : Index) : connection g q a i j = connection g q a j i :=
    (connection_local hs hInv).2 i j a
  have hCurv (k : Index) := faceVectorHessian_ricciTrace hX hΓ ht k
  simp_rw [← hCurv]
  have hB : B.IsSymm := hG.inv
  simp only [H, Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.trace, Matrix.diag_apply, densityInv, Matrix.smul_apply, smul_eq_mul,
    ← show B = (g q)⁻¹ from rfl, u, Fin.sum_univ_four,
    hB.apply 0 1, hB.apply 0 2, hB.apply 1 2, hB.apply 0 3, hB.apply 1 3, hB.apply 2 3]
  ring

private def faceNoetherDefect (c : Constants) (g : Metric4) (φ : Function4)
    (X : Four → Four) (a : Index) (q : Four) : ℝ :=
  massElement (g q) * (2 * c.gamma⁻¹ *
    ∑ k, (g q)⁻¹ a k * ∑ b, ricciScalarDefect c.gamma g φ q b k * at4 (X q) b)

private theorem facePotential_lie_split {c : Constants} {g : Metric4} {φ : Function4}
    {X : Four → Four} {q : Four} (hs : ∀ᶠ p in 𝓝 q, (g p).IsSymm)
    (hd : ∀ᶠ p in 𝓝 q, (g p).det < 0) (hg : ContDiffAt ℝ 1 g q)
    (hX : ContDiffAt ℝ 2 X q)
    (hΓ : ∀ a i j, DifferentiableAt ℝ (fun p => connection g p a i j) q) (a : Index) :
    einsteinScalarBoundaryFlux c g φ (movePoints g φ (0, 0) X) a q =
      (∑ b, d4 (faceKomarDensity c g X a b) b q) + faceNoetherDefect c g φ X a q := by
  have hγ : c.gamma ≠ 0 := (show 0 < c.gamma from
    mul_pos (mul_pos (by norm_num : (0 : ℝ) < 16) Real.pi_pos) c.gravity).ne'
  have hφ : fderiv ℝ φ q (X q) = ∑ b, at4 (X q) b * d4 φ b q :=
    linear_expansion (fderiv ℝ φ q) (X q)
  rw [facePotential_lie_komar hs hd hg hX hΓ, hφ]
  simp only [faceNoetherDefect, ricciScalarDefect, Matrix.of_apply,
    Fin.sum_univ_four]
  field_simp
  ring

private theorem faceRicciDefect_zero {c : Constants} {g : Metric4} {φ : Function4}
    {q : Four} (hs : (g q).IsSymm) (hd : (g q).det < 0)
    (hsol : fieldEq c g φ q = 0) : ricciScalarDefect c.gamma g φ q = 0 := by
  have hRic := (ricci_eq_scalarDyad_of_fieldEq (isUnit_iff_ne_zero.mpr hd.ne) hs hsol).1
  ext b k
  simp only [ricciScalarDefect, Matrix.of_apply, Matrix.zero_apply, hRic,
    QG.Scalar.Geometry.ADM.scalarDyad, Matrix.smul_apply, smul_eq_mul, sub_self]

/-- The original Einstein–scalar boundary potential on a Lie direction is
exactly the coordinate divergence of the Komar density at a solution. -/
theorem facePotential_lie_komar_onShell {c : Constants} {g : Metric4} {φ : Function4}
    {X : Four → Four} {q : Four} (hs : ∀ᶠ p in 𝓝 q, (g p).IsSymm)
    (hd : ∀ᶠ p in 𝓝 q, (g p).det < 0) (hg : ContDiffAt ℝ 1 g q)
    (hX : ContDiffAt ℝ 2 X q)
    (hΓ : ∀ a i j, DifferentiableAt ℝ (fun p => connection g p a i j) q)
    (hsol : fieldEq c g φ q = 0) (a : Index) :
    einsteinScalarBoundaryFlux c g φ (movePoints g φ (0, 0) X) a q =
      ∑ b, d4 (faceKomarDensity c g X a b) b q := by
  rw [facePotential_lie_split hs hd hg hX hΓ]
  simp only [faceNoetherDefect, faceRicciDefect_zero hs.self_of_nhds hd.self_of_nhds hsol,
    Matrix.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, add_zero]

/-- Komar density varied along the actual covariant metric direction,
with the spacetime vector field held fixed. -/
def faceKomarVariation (c : Constants) (g m : Metric4) (X : Four → Four)
    (a b : Index) (q : Four) : ℝ :=
  deriv (fun t : ℝ => faceKomarDensity c (affineMetric g m t) X a b q) 0

private theorem faceKomarDensity_affine_smooth {c : Constants} {g m : Metric4}
    {X : Four → Four} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hm : ∀ i j, ContDiffOn ℝ ∞ (fun q => m q i j) S)
    (hX : ContDiffOn ℝ ∞ X S) {p : Four} (hp : p ∈ S) (hd : (g p).det < 0)
    (a b : Index) :
    ContDiffAt ℝ 2 (fun z : ℝ × Four => faceKomarDensity c
      (affineMetric g m z.1) X a b z.2) (0, p) := by
  let V : Set (ℝ × Four) := Prod.snd ⁻¹' S
  let G (z : ℝ × Four) := affineMetric g m z.1 z.2
  have hV : IsOpen V := hS.preimage continuous_snd
  have hmaps : MapsTo Prod.snd V S := fun _ hz => hz
  have hG (i j : Index) : ContDiffOn ℝ ∞ (fun z => G z i j) V := by
    change ContDiffOn ℝ ∞ (fun z : ℝ × Four => g z.2 i j + z.1 * m z.2 i j) V
    exact ((hg i j).comp contDiff_snd.contDiffOn hmaps).add
      (contDiff_fst.contDiffOn.mul ((hm i j).comp contDiff_snd.contDiffOn hmaps))
  let U := V ∩ (fun z => (G z).det) ⁻¹' Iio 0
  have hU : IsOpen U := (parameter_det_smooth hG).continuousOn.isOpen_inter_preimage hV isOpen_Iio
  have hpU : ((0 : ℝ), p) ∈ U := ⟨hp, by simpa only [G, mem_preimage, mem_Iio,
    affineMetric_zero] using hd⟩
  have hGU (i j : Index) := (hG i j).mono (inter_subset_left : U ⊆ V)
  have hdU (z : ℝ × Four) (hz : z ∈ U) : (G z).det < 0 := hz.2
  have hI (i j : Index) := parameter_inv_smooth hGU (fun z hz => (hdU z hz).ne) i j
  have hΓ (i j k : Index) := parameter_connection_smooth hU hGU (fun z hz => (hdU z hz).ne) i j k
  have hρ : ContDiffOn ℝ ∞ (fun z => massElement (G z)) U :=
    (parameter_det_smooth hGU).neg.sqrt fun z hz => neg_ne_zero.mpr (hdU z hz).ne
  have hXc (i : Index) : ContDiffOn ℝ ∞ (fun q => at4 (X q) i) S := by
    simpa only [Function.comp_def, coordinate_apply] using
      (coordinate i).contDiff.comp_contDiffOn hX
  have hproj : MapsTo Prod.snd U S := fun _ hz => hz.1
  have hD (i j : Index) : ContDiffOn ℝ ∞ (fun z : ℝ × Four =>
      faceVectorDerivative (affineMetric g m z.1) X i j z.2) U := by
    unfold faceVectorDerivative
    exact ((contDiffOn_d4_of_isOpen hS (hXc j) i).comp contDiff_snd.contDiffOn hproj).add
      (ContDiffOn.sum fun k _ => (hΓ j i k).mul ((hXc k).comp contDiff_snd.contDiffOn hproj))
  have hW (i j : Index) : ContDiffOn ℝ ∞ (fun z : ℝ × Four =>
      densityInv (affineMetric g m z.1) z.2 i j) U := by
    simpa only [densityInv, Matrix.smul_apply, smul_eq_mul, G] using hρ.mul (hI i j)
  have hQ : ContDiffOn ℝ ∞ (fun z : ℝ × Four =>
      faceKomarDensity c (affineMetric g m z.1) X a b z.2) U :=
    contDiffOn_const.mul (ContDiffOn.sum fun k _ =>
      ((hW b k).mul (hD k a)).sub ((hW a k).mul (hD k b)))
  exact (hQ.contDiffAt (hU.mem_nhds hpU)).of_le (by simp)

/-- The metric variation of the Komar density commutes with coordinate
divergence on the regular patch. -/
theorem hasDerivAt_faceKomarDensity_divergence {c : Constants} {g m : Metric4}
    {X : Four → Four} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hm : ∀ i j, ContDiffOn ℝ ∞ (fun q => m q i j) S)
    (hX : ContDiffOn ℝ ∞ X S) (hd : ∀ q ∈ S, (g q).det < 0)
    {p : Four} (hp : p ∈ S) (a : Index) :
    HasDerivAt (fun t : ℝ => ∑ b, d4 (faceKomarDensity c (affineMetric g m t) X a b) b p)
      (∑ b, d4 (faceKomarVariation c g m X a b) b p) 0 := by
  apply HasDerivAt.fun_sum
  intro b _
  apply hasDerivAt_d4_of_family (faceKomarDensity_affine_smooth hS hg hm hX hp (hd p hp) a b)
  filter_upwards [hS.mem_nhds hp] with q hq
  exact (((faceKomarDensity_affine_smooth hS hg hm hX hq (hd q hq) a b).comp 0
    ((contDiff_id.prodMk (contDiff_const (c := q))).contDiffAt)).differentiableAt
      two_ne_zero).hasDerivAt

private theorem hasDerivAt_faceNoetherDefect_zero {c : Constants} {g : Metric4}
    {φ : Function4} {u : Source} {X : Four → Four} {p : Four}
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun q => g q i j) p)
    (hm : ∀ i j, ContDiffAt ℝ 2 (fun q => u.1 q i j) p)
    (hs : (g p).IsSymm) (hu : (u.1 p).IsSymm) (hd : (g p).det < 0)
    (hφ : DifferentiableAt ℝ φ p) (hψ : DifferentiableAt ℝ u.2 p)
    (hsol : fieldEq c g φ p = 0)
    (hlin : ∀ i j, metricScalarRicciVariation c.gamma g u.1 φ u.2 p i j = 0)
    (a : Index) : HasDerivAt (fun t : ℝ => faceNoetherDefect c
      (affineMetric g u.1 t) (affineScalar φ u.2 t) X a p) 0 0 := by
  let G (t : ℝ) := affineMetric g u.1 t p
  let D (t : ℝ) := ricciScalarDefect c.gamma (affineMetric g u.1 t) (affineScalar φ u.2 t) p
  have hD₀ : D 0 = 0 := by
    simpa only [D, affineMetric_zero, affineScalar_zero] using faceRicciDefect_zero hs hd hsol
  have hunit := isUnit_iff_ne_zero.mpr hd.ne
  have hD (b k : Index) : HasDerivAt (fun t => D t b k) 0 0 := by
    simpa only [D, ricciScalarDefect, Matrix.of_apply, hlin] using
      hasDerivAt_metricScalarRicci_affine hg hm hunit hφ hψ c.gamma b k
  have hDX (k : Index) : HasDerivAt (fun t => ∑ b, D t b k * at4 (X p) b) 0 0 := by
    simpa only [zero_mul, Finset.sum_const_zero] using
      HasDerivAt.fun_sum fun b _ => (hD b k).mul_const (at4 (X p) b)
  have hB (k : Index) : DifferentiableAt ℝ (fun t => (G t)⁻¹ a k) 0 :=
    (hasDerivAt_inverseMetric_entry (g p) (u.1 p) hunit a k).differentiableAt
  have hC (k : Index) : HasDerivAt (fun t => (G t)⁻¹ a k *
      ∑ b, D t b k * at4 (X p) b) 0 0 := by
    simpa only [hD₀, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, mul_zero]
      using ((hB k).hasDerivAt.fun_mul (hDX k))
  have hSum : HasDerivAt (fun t => ∑ k, (G t)⁻¹ a k *
      ∑ b, D t b k * at4 (X p) b) 0 0 := by
    simpa only [Finset.sum_const_zero] using HasDerivAt.fun_sum fun k _ => hC k
  have hρ : DifferentiableAt ℝ (fun t => massElement (G t)) 0 :=
    (massElement_ray (g p) (u.1 p) hu hd).differentiableAt
  simpa only [faceNoetherDefect, G, D, mul_zero, zero_mul, hD₀, Matrix.zero_apply,
    Finset.sum_const_zero, add_zero] using
    hρ.hasDerivAt.fun_mul (hSum.const_mul (2 * c.gamma⁻¹))

/-- Vary the full potential evaluated on the Lie direction of the varying
fields. On the background and linearized equations its rate is the
coordinate divergence of the varied Komar density. -/
theorem hasDerivAt_facePotential_lie_komar {c : Constants} {g : Metric4}
    {φ : Function4} {u : Source} {X : Four → Four} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hm : ∀ i j, ContDiffOn ℝ ∞ (fun q => u.1 q i j) S)
    (hgs : ∀ q ∈ S, (g q).IsSymm) (hus : ∀ q ∈ S, (u.1 q).IsSymm)
    (hφ : ContDiffOn ℝ ∞ φ S) (hψ : ContDiffOn ℝ ∞ u.2 S)
    (hX : ContDiffOn ℝ ∞ X S) (hd : ∀ q ∈ S, (g q).det < 0) {p : Four} (hp : p ∈ S)
    (hsol : fieldEq c g φ p = 0)
    (hlin : ∀ i j, metricScalarRicciVariation c.gamma g u.1 φ u.2 p i j = 0)
    (a : Index) : HasDerivAt (fun t : ℝ =>
      let G := affineMetric g u.1 t
      let Φ := affineScalar φ u.2 t
      einsteinScalarBoundaryFlux c G Φ (movePoints G Φ (0, 0) X) a p)
      (∑ b, d4 (faceKomarVariation c g u.1 X a b) b p) 0 := by
  have hPS := hS.mem_nhds hp
  have hDiff₂ {f : Function4} (hf : ContDiffOn ℝ ∞ f S) : ContDiffAt ℝ 2 f p :=
    (hf.contDiffAt hPS).of_le (by simp)
  have hDef := hasDerivAt_faceNoetherDefect_zero (X := X)
    (fun i j => hDiff₂ (hg i j)) (fun i j => hDiff₂ (hm i j))
    (hgs p hp) (hus p hp) (hd p hp) ((hDiff₂ hφ).differentiableAt two_ne_zero)
    ((hDiff₂ hψ).differentiableAt two_ne_zero) hsol hlin a
  have hQ := hasDerivAt_faceKomarDensity_divergence (c := c) hS hg hm hX hd hp a
  have h := hQ.add hDef
  rw [add_zero] at h
  refine h.congr_of_eventuallyEq ?_
  have hdet : ContinuousAt (fun t : ℝ => (affineMetric g u.1 t p).det) 0 :=
    QG.Scalar.Geometry.ADM.det_differentiable.continuous.continuousAt.comp
      ((continuous_const.add (continuous_id.smul continuous_const)).continuousAt)
  have hneg : ∀ᶠ t in 𝓝 (0 : ℝ), (affineMetric g u.1 t p).det < 0 :=
    hdet.eventually_lt continuousAt_const (by simpa only [affineMetric_zero] using hd p hp)
  filter_upwards [hneg] with t ht
  let G := affineMetric g u.1 t
  let Φ := affineScalar φ u.2 t
  let U := S ∩ (fun q => (G q).det) ⁻¹' Iio 0
  have hG (i j : Index) : ContDiffOn ℝ ∞ (fun q => G q i j) S :=
    (hg i j).add (contDiffOn_const.mul (hm i j))
  have hdetS : ContinuousOn (fun q => (G q).det) S := by
    simp only [Matrix.det_apply']
    exact (ContDiffOn.sum fun σ _ =>
      contDiffOn_const.mul (contDiffOn_prod fun j _ => hG (σ j) j)).continuousOn
  have hU : IsOpen U := hdetS.isOpen_inter_preimage hS isOpen_Iio
  have hPU : U ∈ 𝓝 p := hU.mem_nhds ⟨hp, ht⟩
  have hΓ (i j k : Index) : DifferentiableAt ℝ (fun q => connection G q i j k) p :=
    ((contDiffOn_connection_entries hU (fun i j => (hG i j).mono inter_subset_left)
      (fun q hq => (show (G q).det < 0 from hq.2).ne) i j k).contDiffAt hPU).differentiableAt (by simp)
  have hG₁ : ContDiffAt ℝ 1 G p := contDiffAt_metric_iff.mpr fun i j =>
    ((hG i j).contDiffAt hPS).of_le (by simp)
  exact facePotential_lie_split (c := c) (φ := Φ)
    (by filter_upwards [hPS] with q hq using (hgs q hq).add ((hus q hq).smul t))
    (by filter_upwards [hPU] with q hq using hq.2) hG₁ ((hX.contDiffAt hPS).of_le (by simp)) hΓ a

/-- The raised homogeneous linearization has the same zero metric condition as the
trace-reversed Ricci variation used in the Komar identity. -/
theorem faceMetricScalarRicciVariation_zero {c : Constants} {g : Metric4}
    {φ : Function4} {u : Source} {p : Four}
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun q => g q i j) p)
    (hm : ∀ i j, ContDiffAt ℝ 2 (fun q => u.1 q i j) p)
    (hφ : ContDiffAt ℝ 2 φ p) (hψ : ContDiffAt ℝ 2 u.2 p)
    (hgs : (g p).IsSymm) (hd : (g p).det < 0) (hsol : fieldEq c g φ p = 0)
    (hlin : (covariantEulerVariation c g φ u).1 p = 0) (i j : Index) :
    metricScalarRicciVariation c.gamma g u.1 φ u.2 p i j = 0 := by
  let G := g p
  let T : Tensor := Matrix.of (metricScalarRicciVariation c.gamma g u.1 φ u.2 p)
  let D := QG.Scalar.Geometry.ADM.traceAdjust G T
  have hG : IsUnit G.det := isUnit_iff_ne_zero.mpr hd.ne
  have hγ : c.gamma ≠ 0 := (show 0 < c.gamma from
    mul_pos (mul_pos (by norm_num : (0 : ℝ) < 16) Real.pi_pos) c.gravity).ne'
  have hRate := hasDerivAt_fieldEq_at_solution hg hm hφ hψ hG hgs hsol
  dsimp only at hRate
  have hR : G⁻¹ * ((-c.gamma⁻¹) • D) * G⁻¹ = 0 := by
    change (deriv (fun s : ℝ => fieldEq c (g + s • u.1) (φ + s • u.2) p) 0).1 = 0 at hlin
    exact (congrArg Prod.fst hRate.deriv).symm.trans hlin
  have hD : (-c.gamma⁻¹) • D = 0 := calc
    _ = (G * G⁻¹) * ((-c.gamma⁻¹) • D) * (G⁻¹ * G) := by
      rw [Matrix.mul_nonsing_inv _ hG, Matrix.nonsing_inv_mul _ hG, Matrix.one_mul, Matrix.mul_one]
    _ = G * (G⁻¹ * ((-c.gamma⁻¹) • D) * G⁻¹) * G := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hR, Matrix.mul_zero, Matrix.zero_mul]
  have hD₀ : D = 0 := (smul_eq_zero.mp hD).resolve_left (neg_ne_zero.mpr (inv_ne_zero hγ))
  have hT : T = 0 := by
    have h := congrArg (QG.Scalar.Geometry.ADM.traceAdjust G) hD₀
    change QG.Scalar.Geometry.ADM.traceAdjust G (QG.Scalar.Geometry.ADM.traceAdjust G T) =
      QG.Scalar.Geometry.ADM.traceAdjust G 0 at h
    rw [traceAdjust_traceAdjust G T hG hgs] at h
    simpa only [QG.Scalar.Geometry.ADM.traceAdjust, contract, Matrix.zero_apply, mul_zero,
      Finset.sum_const_zero, zero_div, zero_smul, sub_zero] using h
  exact congrArg (fun M : Tensor => M i j) hT

/-- The affine metric variation preserves the skew symmetry of the Komar density. -/
theorem faceKomarVariation_skew (c : Constants) (g m : Metric4) (X : Four → Four)
    (a b : Index) (p : Four) :
    faceKomarVariation c g m X b a p = -faceKomarVariation c g m X a b p := by
  unfold faceKomarVariation
  have h : (fun t : ℝ => faceKomarDensity c (affineMetric g m t) X b a p) =
      -(fun t : ℝ => faceKomarDensity c (affineMetric g m t) X a b p) :=
    funext fun t => faceKomarDensity_skew c (affineMetric g m t) X a b p
  rw [h, deriv.neg]

private theorem faceBoundaryFlux_direction_affine {c : Constants} {g : Metric4}
    {φ : Function4} {u v : Source} {p : Four}
    (hu : ∀ i j, DifferentiableAt ℝ (fun q => u.1 q i j) p)
    (hv : ∀ i j, DifferentiableAt ℝ (fun q => v.1 q i j) p)
    (t : ℝ) (a : Index) :
    einsteinScalarBoundaryFlux c g φ (affineMetric u.1 v.1 t, affineScalar u.2 v.2 t) a p =
    einsteinScalarBoundaryFlux c g φ u a p + t * einsteinScalarBoundaryFlux c g φ v a p := by
  have hD (i j k : Index) :
      d4 (fun q => affineMetric u.1 v.1 t q j k) i p =
        d4 (fun q => u.1 q j k) i p + t * d4 (fun q => v.1 q j k) i p :=
    d4_affine (hu j k) (hv j k) t i
  have hN (b i j : Index) : connectionNumerator (affineMetric u.1 v.1 t) p b i j =
      connectionNumerator u.1 p b i j + t * connectionNumerator v.1 p b i j := by
    simp only [connectionNumerator, matrixD_apply]
    rw [hD i b j, hD j b i, hD b i j]
    ring
  have hRaise : raise (g p) (affineMetric u.1 v.1 t p) =
      raise (g p) (u.1 p) + t • raise (g p) (v.1 p) := by
    change (g p)⁻¹ * (u.1 p + t • v.1 p) * (g p)⁻¹ = _
    simp only [raise, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hΓ (b i j : Index) : connectionVariation g (affineMetric u.1 v.1 t) p b i j =
      connectionVariation g u.1 p b i j + t * connectionVariation g v.1 p b i j := by
    simp only [connectionVariation, hN, hRaise, Matrix.neg_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four]
    ring
  simp only [einsteinScalarBoundaryFlux, hΓ, affineScalar, Fin.sum_univ_four]
  ring

private theorem faceMovePoints_affine {g : Metric4} {φ : Function4} {u : Source}
    {X : Four → Four} {p : Four} (hg : ∀ᶠ q in 𝓝 p,
      ∀ i j, DifferentiableAt ℝ (fun x => g x i j) q)
    (hm : ∀ᶠ q in 𝓝 p, ∀ i j, DifferentiableAt ℝ (fun x => u.1 x i j) q)
    (hφ : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ φ q)
    (hψ : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ u.2 q) (t : ℝ) :
    let V := movePoints g φ (0, 0) X
    let W := movePoints u.1 u.2 (0, 0) X
    let B := movePoints (affineMetric g u.1 t) (affineScalar φ u.2 t) (0, 0) X
    (B.1 =ᶠ[𝓝 p] affineMetric V.1 W.1 t) ∧ (B.2 =ᶠ[𝓝 p] affineScalar V.2 W.2 t) := by
  dsimp only
  constructor
  · filter_upwards [hg, hm] with q hq hmq
    ext i j
    have hD (k : Index) : d4 (fun r => g r i j + t * u.1 r i j) k q =
        d4 (fun r => g r i j) k q + t * d4 (fun r => u.1 r i j) k q :=
      d4_affine (hq i j) (hmq i j) t k
    simp only [affineMetric, movePoints, zero_add, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [QG.ScalarModel.Null.lie, Matrix.of_apply]
    simp only [affineMetric, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hD, Fin.sum_univ_four]
    ring
  · filter_upwards [hφ, hψ] with q hq hmq
    simp only [movePoints, Pi.zero_apply, zero_add]
    change fderiv ℝ (fun r => φ r + t * u.2 r) q (X q) =
      fderiv ℝ φ q (X q) + t * fderiv ℝ u.2 q (X q)
    rw [fderiv_fun_add hq (hmq.const_mul t), fderiv_const_mul hmq]
    rfl

/-- Coordinate Lie derivative of a vector density of weight one. -/
def faceVectorDensityLie (X : Four → Four) (T : Index → Function4)
    (a : Index) (p : Four) : ℝ :=
  ∑ b, (at4 (X p) b * d4 (T a) b p + d4 (fun q => at4 (X q) b) b p * T a p -
    d4 (fun q => at4 (X q) a) b p * T b p)

/-- Coordinate form of the contraction term in the cut charge. -/
def faceKomarCutDensity (c : Constants) (g : Metric4) (φ : Function4) (u : Source)
    (X : Four → Four) (a b : Index) (p : Four) : ℝ :=
  faceKomarVariation c g u.1 X a b p +
    (at4 (X p) a * einsteinScalarBoundaryFlux c g φ u b p -
      at4 (X p) b * einsteinScalarBoundaryFlux c g φ u a p)

theorem faceKomarCutDensity_skew (c : Constants) (g : Metric4) (φ : Function4)
    (u : Source) (X : Four → Four) (a b : Index) (p : Four) :
    faceKomarCutDensity c g φ u X b a p = -faceKomarCutDensity c g φ u X a b p := by
  simp only [faceKomarCutDensity, faceKomarVariation_skew c g u.1 X a b p]
  ring

private theorem faceCutDensity_divergence {c : Constants} {g : Metric4} {φ : Function4}
    {u : Source} {X : Four → Four} {p : Four} (hX : ContDiffAt ℝ 1 X p)
    (hΘ : ∀ a, DifferentiableAt ℝ (einsteinScalarBoundaryFlux c g φ u a) p)
    (hQ : ∀ a b, DifferentiableAt ℝ (faceKomarVariation c g u.1 X a b) p) (a : Index) :
    (∑ b, d4 (faceKomarCutDensity c g φ u X a b) b p) =
      (∑ b, d4 (faceKomarVariation c g u.1 X a b) b p) +
      at4 (X p) a * (∑ b, d4 (einsteinScalarBoundaryFlux c g φ u b) b p) -
      faceVectorDensityLie X (einsteinScalarBoundaryFlux c g φ u) a p := by
  have hXc (b : Index) := (faceVectorComponent_contDiffAt hX b).differentiableAt one_ne_zero
  let Θ := einsteinScalarBoundaryFlux c g φ u
  let Q := faceKomarVariation c g u.1 X
  let C (b : Index) (q : Four) := at4 (X q) a * Θ b q - at4 (X q) b * Θ a q
  have hTerm (b : Index) : d4 (faceKomarCutDensity c g φ u X a b) b p =
      d4 (Q a b) b p +
        ((d4 (fun q => at4 (X q) a) b p * Θ b p + at4 (X p) a * d4 (Θ b) b p) -
          (d4 (fun q => at4 (X q) b) b p * Θ a p + at4 (X p) b * d4 (Θ a) b p)) := by
    change d4 (fun q => Q a b q + C b q) b p = _
    have hC : DifferentiableAt ℝ (C b) p := ((hXc a).mul (hΘ b)).sub ((hXc b).mul (hΘ a))
    rw [faceD4_add (hQ a b) hC]
    unfold C
    have hA : DifferentiableAt ℝ (fun q => at4 (X q) a * Θ b q) p := (hXc a).mul (hΘ b)
    have hB : DifferentiableAt ℝ (fun q => at4 (X q) b * Θ a q) p := (hXc b).mul (hΘ a)
    rw [faceD4_sub hA hB b]
    have hΘ' (i : Index) : DifferentiableAt ℝ (Θ i) p := hΘ i
    rw [d4_mul (hXc a) (hΘ' b) b, d4_mul (hXc b) (hΘ' a) b]
  simp only [hTerm, faceVectorDensityLie, Θ, Q, Fin.sum_univ_four]
  ring

private theorem faceBoundaryFlux_family_split {c : Constants} {g : Metric4}
    {φ : Function4} {u v w : Source} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hφ : ContDiffOn ℝ ∞ φ S) (hd : ∀ q ∈ S, (g q).det < 0)
    (hu : ∀ i j, ContDiffOn ℝ ∞ (fun q => u.1 q i j) S) (huφ : ContDiffOn ℝ ∞ u.2 S)
    (hv : ∀ i j, ContDiffOn ℝ ∞ (fun q => v.1 q i j) S) (hvφ : ContDiffOn ℝ ∞ v.2 S)
    (hw : ∀ i j, ContDiffOn ℝ ∞ (fun q => w.1 q i j) S) (hwφ : ContDiffOn ℝ ∞ w.2 S)
    {p : Four} (hp : p ∈ S) (a : Index) :
    deriv (fun t : ℝ => einsteinScalarBoundaryFlux c (affineMetric g u.1 t)
      (affineScalar φ u.2 t) (affineMetric v.1 w.1 t, affineScalar v.2 w.2 t) a p) 0 =
      deriv (fun t : ℝ => einsteinScalarBoundaryFlux c (affineMetric g u.1 t)
        (affineScalar φ u.2 t) v a p) 0 + einsteinScalarBoundaryFlux c g φ w a p := by
  have hDiff (r : Source) (hr : ∀ i j, ContDiffOn ℝ ∞ (fun q => r.1 q i j) S)
      (hrφ : ContDiffOn ℝ ∞ r.2 S) : DifferentiableAt ℝ
        (fun t : ℝ => einsteinScalarBoundaryFlux c (affineMetric g u.1 t)
          (affineScalar φ u.2 t) r a p) 0 := by
    obtain ⟨O, hO, hbase, hFlux⟩ := einsteinScalarBoundaryFlux_parameter_smooth (c := c)
      hS hg hd hφ hu huφ hr hrφ a
    exact ((hFlux.contDiffAt (hO.mem_nhds (hbase p hp))).comp 0
      ((contDiff_id.prodMk (contDiff_const (c := p))).contDiffAt)).differentiableAt (by simp)
  have hProd := (hasDerivAt_id' (0 : ℝ)).fun_mul (hDiff w hw hwφ).hasDerivAt
  have h := (hDiff v hv hvφ).hasDerivAt.fun_add hProd
  simp only [affineMetric_zero, affineScalar_zero, one_mul, zero_mul, add_zero] at h
  exact (h.congr_of_eventuallyEq (Eventually.of_forall fun t =>
    faceBoundaryFlux_direction_affine
      (fun i j => ((hv i j).contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp))
      (fun i j => ((hw i j).contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)) t a)).deriv

/-- The antisymmetrized Lagrange current is the divergence of the written cut density once
its affine potential has the vector-density transport rate. The transport premise concerns
the simultaneous motion of both potential slots. -/
theorem faceLagrangeCurrent_lie_of_transport {c : Constants} {g : Metric4}
    {φ : Function4} {u : Source} {X : Four → Four} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hm : ∀ i j, ContDiffOn ℝ ∞ (fun q => u.1 q i j) S)
    (hgs : ∀ q ∈ S, (g q).IsSymm) (hus : ∀ q ∈ S, (u.1 q).IsSymm)
    (hφ : ContDiffOn ℝ ∞ φ S) (hψ : ContDiffOn ℝ ∞ u.2 S)
    (hX : ContDiffOn ℝ ∞ X S) (hd : ∀ q ∈ S, (g q).det < 0) {p : Four} (hp : p ∈ S)
    (hsol : fieldEq c g φ p = 0)
    (hlin : ∀ i j, metricScalarRicciVariation c.gamma g u.1 φ u.2 p i j = 0)
    (hclosed : ∑ b, d4 (einsteinScalarBoundaryFlux c g φ u b) b p = 0) (a : Index)
    (htransport : let V := movePoints g φ (0, 0) X
      let W := movePoints u.1 u.2 (0, 0) X
      HasDerivAt (fun t : ℝ => einsteinScalarBoundaryFlux c (affineMetric g V.1 t)
        (affineScalar φ V.2 t) (affineMetric u.1 W.1 t, affineScalar u.2 W.2 t) a p)
        (faceVectorDensityLie X (einsteinScalarBoundaryFlux c g φ u) a p) 0) :
    einsteinScalarLagrangeCurrent c g φ u (movePoints g φ (0, 0) X) a p =
      ∑ b, d4 (faceKomarCutDensity c g φ u X a b) b p := by
  let V := movePoints g φ (0, 0) X
  let W := movePoints u.1 u.2 (0, 0) X
  have hV (i j : Index) : ContDiffOn ℝ ∞ (fun q => V.1 q i j) S := by
    simpa only [V, movePoints, zero_add] using lie_entry_smooth hS hg hX i j
  have hW (i j : Index) : ContDiffOn ℝ ∞ (fun q => W.1 q i j) S := by
    simpa only [W, movePoints, zero_add] using lie_entry_smooth hS hm hX i j
  have hVφ : ContDiffOn ℝ ∞ V.2 S := by
    simpa only [V, movePoints, Pi.zero_apply, zero_add] using
      (hφ.fderiv_of_isOpen hS (by simp)).clm_apply hX
  have hWφ : ContDiffOn ℝ ∞ W.2 S := by
    simpa only [W, movePoints, Pi.zero_apply, zero_add] using
      (hψ.fderiv_of_isOpen hS (by simp)).clm_apply hX
  have hSP : ∀ᶠ q in 𝓝 p, q ∈ S := hS.mem_nhds hp
  have hAff (t : ℝ) := faceMovePoints_affine (u := u) (X := X)
    (hSP.mono fun q hq i j => ((hg i j).contDiffAt (hS.mem_nhds hq)).differentiableAt (by simp))
    (hSP.mono fun q hq i j => ((hm i j).contDiffAt (hS.mem_nhds hq)).differentiableAt (by simp))
    (hSP.mono fun q hq => (hφ.contDiffAt (hS.mem_nhds hq)).differentiableAt (by simp))
    (hSP.mono fun q hq => (hψ.contDiffAt (hS.mem_nhds hq)).differentiableAt (by simp)) t
  have hLie := hasDerivAt_facePotential_lie_komar (X := X) hS hg hm hgs hus hφ hψ hX hd hp hsol hlin a
  have hEq (t : ℝ) : einsteinScalarBoundaryFlux c (affineMetric g u.1 t)
      (affineScalar φ u.2 t) (affineMetric V.1 W.1 t, affineScalar V.2 W.2 t) a p =
      einsteinScalarBoundaryFlux c (affineMetric g u.1 t) (affineScalar φ u.2 t)
        (movePoints (affineMetric g u.1 t) (affineScalar φ u.2 t) (0, 0) X) a p := by
    symm
    exact boundaryFlux_direction_germ (V := (affineMetric V.1 W.1 t, affineScalar V.2 W.2 t))
      (hAff t).1 (hAff t).2 a
  have hRate := (hLie.congr_of_eventuallyEq (Eventually.of_forall hEq)).deriv
  rw [faceBoundaryFlux_family_split hS hg hφ hd hm hψ hV hVφ hW hWφ hp a] at hRate
  have hTransport := htransport.deriv
  change deriv (fun t : ℝ => einsteinScalarBoundaryFlux c (affineMetric g V.1 t)
    (affineScalar φ V.2 t) (affineMetric u.1 W.1 t, affineScalar u.2 W.2 t) a p) 0 = _ at hTransport
  rw [faceBoundaryFlux_family_split hS hg hφ hd hV hVφ hm hψ hW hWφ hp a] at hTransport
  have hΘ (b : Index) : DifferentiableAt ℝ (einsteinScalarBoundaryFlux c g φ u b) p := by
    obtain ⟨O, hO, hbase, hFlux⟩ := einsteinScalarBoundaryFlux_parameter_smooth (c := c)
      hS hg hd hφ hm hψ hm hψ b
    have h := (hFlux.contDiffAt (hO.mem_nhds (hbase p hp))).comp p
      ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id).contDiffAt
    simpa only [Function.comp_def, affineMetric_zero, affineScalar_zero] using h.differentiableAt (by simp)
  have hQ (i j : Index) : DifferentiableAt ℝ (faceKomarVariation c g u.1 X i j) p := by
    let F (z : ℝ × Four) := faceKomarDensity c (affineMetric g u.1 z.1) X i j z.2
    have hF := faceKomarDensity_affine_smooth (c := c) hS hg hm hX hp (hd p hp) i j
    let R (q : Four) := fderiv ℝ F (0,q) (1,0)
    have hR : DifferentiableAt ℝ R p := by
      unfold R
      exact ((((hF.fderiv_right (m := 1) (by norm_num)).comp p
        ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id).contDiffAt).clm_apply
          contDiffAt_const).differentiableAt one_ne_zero)
    refine hR.congr_of_eventuallyEq ?_
    filter_upwards [hSP] with q hq
    exact ((faceKomarDensity_affine_smooth (c := c) hS hg hm hX hq (hd q hq) i j).differentiableAt
      two_ne_zero).hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_id' (0 : ℝ)).prodMk
        (hasDerivAt_const 0 q)) |>.deriv
  rw [faceCutDensity_divergence ((hX.contDiffAt hSP).of_le (by simp)) hΘ hQ,
    hclosed, mul_zero, add_zero]
  unfold einsteinScalarLagrangeCurrent
  change deriv (fun t : ℝ => einsteinScalarBoundaryFlux c (affineMetric g u.1 t)
      (affineScalar φ u.2 t) V a p) 0 - deriv (fun t : ℝ => einsteinScalarBoundaryFlux c
        (affineMetric g V.1 t) (affineScalar φ V.2 t) u a p) 0 = _
  linarith only [hRate, hTransport]

private theorem hasDerivAt_faceAction_zero {c : Constants} {g : Metric4} {φ : Function4}
    {u : Source} {p : Four}
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun q => g q i j) p)
    (hm : ∀ i j, ContDiffAt ℝ 2 (fun q => u.1 q i j) p)
    (hs : (g p).IsSymm) (hu : (u.1 p).IsSymm) (hd : (g p).det < 0)
    (hφ : DifferentiableAt ℝ φ p) (hψ : DifferentiableAt ℝ u.2 p)
    (hsol : fieldEq c g φ p = 0)
    (hlin : ∀ i j, metricScalarRicciVariation c.gamma g u.1 φ u.2 p i j = 0) :
    HasDerivAt (fun t : ℝ => einsteinScalarActionDensity c
      (affineMetric g u.1 t) (affineScalar φ u.2 t) p) 0 0 := by
  let G (t : ℝ) := affineMetric g u.1 t p
  let D (t : ℝ) := ricciScalarDefect c.gamma (affineMetric g u.1 t) (affineScalar φ u.2 t) p
  have hD₀ : D 0 = 0 := by
    simpa only [D, affineMetric_zero, affineScalar_zero] using faceRicciDefect_zero hs hd hsol
  have hunit := isUnit_iff_ne_zero.mpr hd.ne
  have hD (i j : Index) : HasDerivAt (fun t => D t i j) 0 0 := by
    simpa only [D, ricciScalarDefect, Matrix.of_apply, hlin] using
      hasDerivAt_metricScalarRicci_affine hg hm hunit hφ hψ c.gamma i j
  have hContract : HasDerivAt (fun t : ℝ => contract (G t)⁻¹ (D t)) 0 0 := by
    unfold contract
    have h (i j : Index) : HasDerivAt (fun t => (G t)⁻¹ i j * D t i j) 0 0 := by
      have hI : DifferentiableAt ℝ (fun t => (G t)⁻¹ i j) 0 :=
        (hasDerivAt_inverseMetric_entry (g p) (u.1 p) hunit i j).differentiableAt
      simpa only [hD₀, Matrix.zero_apply, zero_mul, mul_zero, add_zero] using
        hI.hasDerivAt.fun_mul (hD i j)
    simpa only [Finset.sum_const_zero] using HasDerivAt.fun_sum fun i _ =>
      HasDerivAt.fun_sum fun j _ => h i j
  simp_rw [einsteinScalarActionDensity_eq]
  change HasDerivAt (fun t : ℝ => c.gamma⁻¹ * contract (G t)⁻¹ (D t) * massElement (G t)) 0 0
  have hρ : DifferentiableAt ℝ (fun t => massElement (G t)) 0 :=
    (massElement_ray (g p) (u.1 p) hu hd).differentiableAt
  simpa only [hD₀, contract, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_mul, add_zero]
    using (hContract.const_mul c.gamma⁻¹).fun_mul hρ.hasDerivAt

/-- The boundary potential of a homogeneous variation is divergence-free at an
Einstein–scalar solution, using the first variation of the action. -/
theorem faceBoundaryFlux_divergence_zero {c : Constants} {g : Metric4} {φ : Function4}
    {u : Source} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hm : ∀ i j, ContDiffOn ℝ ∞ (fun q => u.1 q i j) S)
    (hgs : ∀ q ∈ S, (g q).IsSymm) {p : Four} (hus : (u.1 p).IsSymm)
    (hφ : ContDiffOn ℝ ∞ φ S) (hψ : ContDiffOn ℝ ∞ u.2 S)
    (hd : ∀ q ∈ S, (g q).det < 0) (hp : p ∈ S) (hsol : fieldEq c g φ p = 0)
    (hlin : ∀ i j, metricScalarRicciVariation c.gamma g u.1 φ u.2 p i j = 0) :
    ∑ b, d4 (einsteinScalarBoundaryFlux c g φ u b) b p = 0 := by
  have hpS := hS.mem_nhds hp
  have h₂ {f : Function4} (hf : ContDiffOn ℝ ∞ f S) : ContDiffAt ℝ 2 f p :=
    (hf.contDiffAt hpS).of_le (by simp)
  have h := (hasDerivAt_einsteinScalarActionDensity_firstVariation hS hg hgs hd hφ hm hψ hp hus).unique
    (hasDerivAt_faceAction_zero (fun i j => h₂ (hg i j)) (fun i j => h₂ (hm i j))
      (hgs p hp) hus (hd p hp) ((h₂ hφ).differentiableAt two_ne_zero)
      ((h₂ hψ).differentiableAt two_ne_zero) hsol hlin)
  simpa only [reciprocityPairDensity, einsteinScalarEulerSource, hsol, Prod.fst_zero, Prod.snd_zero,
    contract, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add] using h

end QG.Scalar.Laboratory
