import QG.Scalar.Integration.Charts.ProperGaugeMetricMomentum
import QG.Scalar.Fields.Slices.WaitSourceReciprocity
import QG.Scalar.Fields.Peierls.WaitEulerParameterJets

/-! Tensor transformation of the variation of the spacetime connection. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Integration

open ScalarModel QG.Scalar.Geometry.Gauge QG.Scalar.Fields
open QG.Canonical.ProperChange (RegularOn)
open private admBump_exists admBump_smul from QG.Scalar.Integration.Charts.ProperGaugeMetricMomentum
open private reciprocity_matrixD_germ einsteinScalarBoundaryFlux_background_germ
  from QG.Scalar.Fields.Slices.WaitSourceReciprocity

set_option maxHeartbeats 800000

/-- Connection variation with the first covariant argument fixed. -/
def connectionRate (g m : Metric4) (i : Index) (q : Four) : Tensor :=
  Matrix.of fun a j => connectionVariation g m q a i j

private theorem affineMetric_pullMetric (f : Four → Four) (g m : Metric4) (t : ℝ) :
    pullMetric f (affineMetric g m t) = affineMetric (pullMetric f g) (pullMetric f m) t := by
  funext q
  simp only [pullMetric, affineMetric, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul]

private theorem diffAt_of_smoothMatrix {g : Metric4} (h : SmoothMatrix 1 g)
    (a b : Index) (q : Four) : DifferentiableAt ℝ (fun x => g x a b) q := by
  have hs : ContDiff ℝ (1 : ℕ∞) (fun x => g x a b) := h a b
  exact hs.differentiable (by decide) q

/-- The chart's inhomogeneous connection term drops out under affine
metric variation. Only the three tensorial Jacobian actions remain. -/
theorem connectionRate_pullMetric {f : Four → Four} {g m : Metric4} {q : Four}
    (hf : ContDiff ℝ 2 f) (hg : SmoothMatrix 1 g) (hm : SmoothMatrix 1 m)
    (hgs : ∀ y, (g y)ᵀ = g y) (hms : ∀ y, (m y)ᵀ = m y)
    (hJ : IsUnit (jacobian f q).det) (hG : IsUnit (g (f q)).det) (i : Index) :
    jacobian f q * connectionRate (pullMetric f g) (pullMetric f m) i q =
      (∑ j, jacobian f q j i • connectionRate g m j (f q)) * jacobian f q := by
  let J := jacobian f q
  let x := f q
  have hFA (t : ℝ) : SmoothMatrix 1 (affineMetric g m t) :=
    fun a b => (hg a b).add (contDiff_const.mul (hm a b))
  have hSA (t : ℝ) (y : Four) : (affineMetric g m t y)ᵀ = affineMetric g m t y := by
    simp only [affineMetric, Matrix.transpose_add, Matrix.transpose_smul, hgs, hms]
  have hCont : ContinuousAt (fun t : ℝ => (affineMetric g m t x).det) 0 := by
    apply (QG.Scalar.Geometry.ADM.det_differentiable (g x)).continuousAt.comp_of_eq
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    simp
  have hNA : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (affineMetric g m t x).det := by
    have hz : (affineMetric g m 0 x).det ≠ 0 := by
      simpa only [affineMetric_zero, x] using (isUnit_iff_ne_zero.mp hG)
    exact (hCont.eventually (isOpen_ne.mem_nhds hz)).mono fun t ht => isUnit_iff_ne_zero.mpr ht
  have hLeft : HasDerivAt (fun t : ℝ => J * gamma (pullMetric f (affineMetric g m t)) i q)
      (J * connectionRate (pullMetric f g) (pullMetric f m) i q) 0 := by
    have hd (a b : Index) := hasDerivAt_connection_affine
      (fun a b => diffAt_of_smoothMatrix (pullMetric_smooth (n := 1) hf hg) a b q)
      (fun a b => diffAt_of_smoothMatrix (pullMetric_smooth (n := 1) hf hm) a b q)
      (pullMetric_isUnit hJ hG) a i b
    apply tensor_hasDerivAt_of_entries
    intro a b
    simp only [Matrix.mul_apply, gamma_apply, affineMetric_pullMetric, connectionRate, Matrix.of_apply]
    exact HasDerivAt.fun_sum fun j _ => (hd j b).const_mul (J a j)
  have hRight : HasDerivAt (fun t : ℝ => matrixD (jacobian f) i q +
      pullGamma f (affineMetric g m t) i q * J)
      ((∑ j, J j i • connectionRate g m j x) * J) 0 := by
    apply tensor_hasDerivAt_of_entries
    intro a b
    simp only [Matrix.add_apply, Matrix.mul_apply, pullGamma, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, gamma_apply, connectionRate, Matrix.of_apply]
    have hΓ (j k : Index) := hasDerivAt_connection_affine
      (fun a b => diffAt_of_smoothMatrix hg a b x) (fun a b => diffAt_of_smoothMatrix hm a b x)
      hG a j k
    exact (HasDerivAt.fun_sum fun k _ => (HasDerivAt.fun_sum fun j _ =>
      (hΓ j k).const_mul (J j i)).mul_const (J k b)).const_add _
  have hGerm : (fun t : ℝ => matrixD (jacobian f) i q + pullGamma f (affineMetric g m t) i q * J)
      =ᶠ[𝓝 0] fun t => J * gamma (pullMetric f (affineMetric g m t)) i q :=
    hNA.mono fun t ht => (pullMetric_connection hf (hFA t) (hSA t) i q hJ ht).symm
  exact hLeft.unique (hRight.congr_of_eventuallyEq hGerm.symm)

private theorem contractionFirst_transform {J H K : Tensor} {D E : Index → Tensor}
    (hH : J * K * Jᵀ = H) (hD : ∀ i, J * E i = (∑ j, J j i • D j) * J) :
    J *ᵥ (fun a => ∑ i, (E i * K) a i) = fun a => ∑ i, (D i * H) a i := by
  ext a
  calc
    _ = ∑ i, (J * (E i * K)) a i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ j, J j i * (D j * (J * K)) a i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Matrix.mul_assoc, hD, Matrix.mul_assoc, Matrix.sum_mul]
      simp only [Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    _ = ∑ j, (D j * H) a j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      calc
        _ = (D j * (J * K) * Jᵀ) a j := by simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
        _ = _ := by rw [Matrix.mul_assoc, hH]

private theorem contractionTrace_transform {J : Tensor} {D E : Index → Tensor}
    (hJ : IsUnit J.det) (hD : ∀ i, J * E i = (∑ j, J j i • D j) * J) :
    (fun i => (E i).trace) = Jᵀ *ᵥ (fun i => (D i).trace) := by
  ext i
  calc
    (E i).trace = ((J * E i) * J⁻¹).trace := by
      rw [Matrix.trace_mul_comm (J * E i), Matrix.nonsing_inv_mul_cancel_left _ _ hJ]
    _ = _ := by
      rw [hD, Matrix.mul_nonsing_inv_cancel_right _ _ hJ, Matrix.trace_sum]
      simp only [Matrix.trace_smul, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply]

private theorem inverseMetric_transport {J G : Tensor} (hJ : IsUnit J.det) (hG : IsUnit G.det) :
    J * (Jᵀ * G * J)⁻¹ * Jᵀ = G⁻¹ := by
  have hJT : IsUnit Jᵀ.det := by rwa [Matrix.det_transpose]
  have hK : IsUnit (Jᵀ * G * J).det := by
    simp only [Matrix.det_mul]
    exact (hJT.mul hG).mul hJ
  have hp : (Jᵀ * G * J) * (J⁻¹ * G⁻¹) = Jᵀ := by
    rw [Matrix.mul_assoc (Jᵀ * G), Matrix.mul_nonsing_inv_cancel_left _ _ hJ,
      Matrix.mul_nonsing_inv_cancel_right _ _ hG]
  have hv : (Jᵀ * G * J)⁻¹ * Jᵀ = J⁻¹ * G⁻¹ := by
    exact (congrArg (fun A : Tensor => (Jᵀ * G * J)⁻¹ * A) hp.symm).trans
      (Matrix.nonsing_inv_mul_cancel_left _ _ hK)
  rw [Matrix.mul_assoc, hv, Matrix.mul_nonsing_inv_cancel_left _ _ hJ]

private theorem connectionRate_torsion {g m : Metric4}
    (hg : ∀ x, (g x)ᵀ = g x) (hm : ∀ x, (m x)ᵀ = m x) (a i j : Index) (x : Four) :
    connectionVariation g m x a i j = connectionVariation g m x a j i := by
  have hD {k : Metric4} (hs : ∀ x, (k x)ᵀ = k x) (b : Index) :
      connectionNumerator k x b i j = connectionNumerator k x b j i := by
    have he : (fun q => k q i j) = fun q => k q j i := by
      funext q
      exact (congrArg (fun M : Tensor => M j i) (hs q))
    simp only [connectionNumerator, matrixD_apply, he]
    ring
  simp only [connectionVariation, hD hg, hD hm]

private theorem boundaryFlux_vector (c : Constants) (g : Metric4) (φ : Function4)
    (u : Source) (x : Four) (hg : ∀ y, (g y)ᵀ = g y) (hu : ∀ y, (u.1 y)ᵀ = u.1 y) :
    (fun a => einsteinScalarBoundaryFlux c g φ u a x) = massElement (g x) •
      (c.gamma⁻¹ • ((fun a => ∑ i, (connectionRate g u.1 i x * (g x)⁻¹) a i) -
          (g x)⁻¹ᵀ *ᵥ (fun i => (connectionRate g u.1 i x).trace)) -
        u.2 x • ((g x)⁻¹ *ᵥ (fun j => d4 φ j x))) := by
  ext a
  have hFirst : (∑ i, ∑ j, (g x)⁻¹ i j * connectionVariation g u.1 x a j i) =
      ∑ i, ∑ j, connectionVariation g u.1 x a i j * (g x)⁻¹ j i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      mul_comm ((g x)⁻¹ j i) (connectionVariation g u.1 x a i j)
  have hTrace : (∑ i, ∑ j, (g x)⁻¹ i a * connectionVariation g u.1 x j j i) =
      ∑ i, ∑ j, (g x)⁻¹ i a * connectionVariation g u.1 x j i j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [connectionRate_torsion hg hu j j i x]
  simp only [einsteinScalarBoundaryFlux, Pi.smul_apply, Pi.sub_apply, Matrix.mul_apply,
    connectionRate, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.trace, Matrix.diag_apply, smul_eq_mul, Finset.mul_sum, hFirst, hTrace]

/-- The first-variation Lagrangian flux is an oriented vector density
under the fixed chart. The metric perturbation uses the same chart. -/
theorem einsteinScalarBoundaryFlux_pullMetric (c : Constants) {f : Four → Four}
    {g : Metric4} {φ : Function4} {u : Source} {q : Four}
    (hf : ContDiff ℝ 2 f) (hg : SmoothMatrix 1 g) (hu : SmoothMatrix 1 u.1)
    (hφ : ContDiff ℝ 1 φ) (hgs : ∀ y, (g y)ᵀ = g y) (hus : ∀ y, (u.1 y)ᵀ = u.1 y)
    (hJ : 0 < (jacobian f q).det) (hG : (g (f q)).det ≠ 0) :
    (fun a => einsteinScalarBoundaryFlux c (pullMetric f g) (φ ∘ f)
      (pullMetric f u.1, u.2 ∘ f) a q) =
      (jacobian f q).det • ((jacobian f q)⁻¹ *ᵥ
        (fun a => einsteinScalarBoundaryFlux c g φ u a (f q))) := by
  let J := jacobian f q
  let x := f q
  let G := g x
  let K := pullMetric f g q
  let D (i : Index) := connectionRate g u.1 i x
  let E (i : Index) := connectionRate (pullMetric f g) (pullMetric f u.1) i q
  have hJu : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ.ne'
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.mpr hG
  have hK : K = Jᵀ * G * J := rfl
  have hInv : J * K⁻¹ * Jᵀ = G⁻¹ := hK ▸ inverseMetric_transport hJu hGu
  have hInvT : J * K⁻¹ᵀ * Jᵀ = G⁻¹ᵀ := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using
      congrArg Matrix.transpose hInv
  have hE (i : Index) : J * E i = (∑ j, J j i • D j) * J :=
    connectionRate_pullMetric hf hg hu hgs hus hJu hGu i
  have hGrad : (fun i => d4 (φ ∘ f) i q) = Jᵀ *ᵥ (fun i => d4 φ i x) := by
    ext i
    have hf₁ : ContDiff ℝ 1 f := hf.of_le (by norm_num)
    rw [d4_chain (hφ.differentiable (by decide) x) (hf₁.differentiable (by decide) q)]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, J, x]
  have hMass : massElement K = J.det * massElement G := by
    have hDet : -K.det = J.det ^ 2 * (-G.det) := by
      rw [hK, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      ring
    unfold massElement
    rw [hDet, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_pos hJ]
  have hCancelled (b : Index → ℝ) : J⁻¹ *ᵥ (J *ᵥ b) = b := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hJu, Matrix.one_mulVec]
  rw [boundaryFlux_vector c _ _ _ _ (pullMetric_symm hgs) (pullMetric_symm hus),
    boundaryFlux_vector c g φ u x hgs hus]
  let L : Index → ℝ := c.gamma⁻¹ • ((fun a => ∑ i, (E i * K⁻¹) a i) -
       K⁻¹ᵀ *ᵥ (fun i => (E i).trace)) - u.2 x • (K⁻¹ *ᵥ (fun i => d4 (φ ∘ f) i q))
  let R : Index → ℝ := c.gamma⁻¹ • ((fun a => ∑ i, (D i * G⁻¹) a i) -
       G⁻¹ᵀ *ᵥ (fun i => (D i).trace)) - u.2 x • (G⁻¹ *ᵥ (fun i => d4 φ i x))
  change massElement K • L = J.det • (J⁻¹ *ᵥ (massElement G • R))
  have hTr : J *ᵥ (K⁻¹ᵀ *ᵥ (fun i => (E i).trace)) = G⁻¹ᵀ *ᵥ (fun i => (D i).trace) := by
    rw [contractionTrace_transform hJu hE, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      hInvT]
  have hGr : J *ᵥ (K⁻¹ *ᵥ (fun i => d4 (φ ∘ f) i q)) = G⁻¹ *ᵥ (fun i => d4 φ i x) := by
    rw [hGrad, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hInv]
  have hLR : J *ᵥ L = R := by
    simp only [L, R, Matrix.mulVec_sub, Matrix.mulVec_smul, contractionFirst_transform hInv hE, hTr, hGr]
  have hSub := congrArg (fun b : Index → ℝ => J⁻¹ *ᵥ b) hLR
  change J⁻¹ *ᵥ (J *ᵥ L) = J⁻¹ *ᵥ R at hSub
  rw [hCancelled] at hSub
  rw [hMass, mul_smul, hSub, Matrix.mulVec_smul]

private theorem affineScalar_comp (φ ψ : Function4) (f : Four → Four) (t : ℝ) :
    affineScalar φ ψ t ∘ f = affineScalar (φ ∘ f) (ψ ∘ f) t := rfl

/-- The covariant current of two affine directions transforms as an
oriented density. Holding the chart fixed commutes with their variation. -/
theorem einsteinScalarLagrangeCurrent_pullMetric (c : Constants) {f : Four → Four}
    {g : Metric4} {φ : Function4} {u v : Source} {q : Four}
    (hf : ContDiff ℝ 2 f) (hg : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j))
    (hu : ∀ i j, ContDiff ℝ ∞ (fun x => u.1 x i j))
    (hv : ∀ i j, ContDiff ℝ ∞ (fun x => v.1 x i j))
    (hφ : ContDiff ℝ ∞ φ) (huφ : ContDiff ℝ ∞ u.2)
    (hvφ : ContDiff ℝ ∞ v.2) (hgs : ∀ y, (g y)ᵀ = g y)
    (hus : ∀ y, (u.1 y)ᵀ = u.1 y) (hvs : ∀ y, (v.1 y)ᵀ = v.1 y)
    (hJ : 0 < (jacobian f q).det) (hG : (g (f q)).det < 0) :
    (fun a => einsteinScalarLagrangeCurrent c (pullMetric f g) (φ ∘ f)
      (pullMetric f u.1, u.2 ∘ f) (pullMetric f v.1, v.2 ∘ f) a q) =
      (jacobian f q).det • ((jacobian f q)⁻¹ *ᵥ
        (fun a => einsteinScalarLagrangeCurrent c g φ u v a (f q))) := by
  let J := jacobian f q
  let x := f q
  have hOne : (1 : ℕ∞) ≤ ∞ := by simp
  have hg₁ : SmoothMatrix 1 g := fun i j => (hg i j).of_le hOne
  have hu₁ : SmoothMatrix 1 u.1 := fun i j => (hu i j).of_le hOne
  have hv₁ : SmoothMatrix 1 v.1 := fun i j => (hv i j).of_le hOne
  have hDet : Continuous (fun y => (g y).det) := by
    simp only [Matrix.det_apply']
    exact continuous_finsetSum _ fun σ _ => continuous_const.mul
      (continuous_finsetProd _ fun i _ => (hg (σ i) i).continuous)
  have hPull (U V : Source) (hU : SmoothMatrix 1 U.1) (hV : SmoothMatrix 1 V.1)
      (hUφ : ContDiff ℝ 1 U.2) (hUs : ∀ y, (U.1 y)ᵀ = U.1 y)
      (hVs : ∀ y, (V.1 y)ᵀ = V.1 y) (a : Index) :
      (fun t : ℝ => einsteinScalarBoundaryFlux c
        (affineMetric (pullMetric f g) (pullMetric f U.1) t)
        (affineScalar (φ ∘ f) (U.2 ∘ f) t) (pullMetric f V.1, V.2 ∘ f) a q)
      =ᶠ[𝓝 0] fun t => J.det * ∑ j, J⁻¹ a j *
        einsteinScalarBoundaryFlux c (affineMetric g U.1 t) (affineScalar φ U.2 t) V j x := by
    have hCont : Continuous (fun t : ℝ => (affineMetric g U.1 t x).det) := by
      exact (continuous_iff_continuousAt.mpr fun _ =>
        (QG.Scalar.Geometry.ADM.det_differentiable _).continuousAt).comp
          (continuous_const.add (continuous_id.smul continuous_const))
    have hNonzero : ∀ᶠ t in 𝓝 (0 : ℝ), (affineMetric g U.1 t x).det ≠ 0 := by
      apply hCont.continuousAt.eventually (isOpen_ne.mem_nhds ?_)
      simpa only [mem_ofPred_eq, affineMetric_zero, x] using hG.ne
    filter_upwards [hNonzero] with t ht
    have hM : SmoothMatrix 1 (affineMetric g U.1 t) :=
      fun i j => (hg₁ i j).add (contDiff_const.mul (hU i j))
    have hScalar : ContDiff ℝ 1 (affineScalar φ U.2 t) := (hφ.of_le hOne).add (contDiff_const.mul hUφ)
    have hSym (y : Four) : (affineMetric g U.1 t y)ᵀ = affineMetric g U.1 t y := by
      simp only [affineMetric, Matrix.transpose_add, Matrix.transpose_smul, hgs, hUs]
    have h := congrFun (einsteinScalarBoundaryFlux_pullMetric c hf hM hV hScalar hSym hVs hJ ht) a
    simpa only [affineMetric_pullMetric, affineScalar_comp, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, J, x] using h
  ext a
  dsimp only [einsteinScalarLagrangeCurrent]
  rw [(hPull u v hu₁ hv₁ (huφ.of_le hOne) hus hvs a).deriv_eq,
    (hPull v u hv₁ hu₁ (hvφ.of_le hOne) hvs hus a).deriv_eq]
  let BU (t : ℝ) (j : Index) := einsteinScalarBoundaryFlux c (affineMetric g u.1 t)
    (affineScalar φ u.2 t) v j x
  let BV (t : ℝ) (j : Index) := einsteinScalarBoundaryFlux c (affineMetric g v.1 t)
    (affineScalar φ v.2 t) u j x
  change deriv (fun t => J.det * ∑ j, J⁻¹ a j * BU t j) 0 -
    deriv (fun t => J.det * ∑ j, J⁻¹ a j * BV t j) 0 =
      J.det * ∑ j, J⁻¹ a j * (deriv (fun t => BU t j) 0 - deriv (fun t => BV t j) 0)
  have hDiff (U V : Source) (hU : ∀ i j, ContDiff ℝ ∞ (fun x => U.1 x i j))
      (hV : ∀ i j, ContDiff ℝ ∞ (fun x => V.1 x i j))
      (hUφ : ContDiff ℝ ∞ U.2) (hVφ : ContDiff ℝ ∞ V.2) (j : Index) :
      DifferentiableAt ℝ (fun t => einsteinScalarBoundaryFlux c (affineMetric g U.1 t)
        (affineScalar φ U.2 t) V j x) 0 := by
    let S := (fun y => (g y).det) ⁻¹' Iio 0
    obtain ⟨O, hO, hBase, hB⟩ := einsteinScalarBoundaryFlux_parameter_smooth
      (c := c) (S := S) (isOpen_Iio.preimage hDet)
      (fun i j => (hg i j).contDiffOn) (fun _ h => h) hφ.contDiffOn
      (fun i j => (hU i j).contDiffOn) hUφ.contDiffOn
      (fun i j => (hV i j).contDiffOn) hVφ.contDiffOn j
    have hc := (hB.contDiffAt (hO.mem_nhds (hBase x hG))).comp 0
      ((contDiff_id.prodMk (contDiff_const (c := x))).contDiffAt)
    exact hc.differentiableAt (by simp)
  have hDer (B : ℝ → Index → ℝ) (hB : ∀ j, DifferentiableAt ℝ (fun t => B t j) 0) :
      deriv (fun t => J.det * ∑ j, J⁻¹ a j * B t j) 0 =
        J.det * ∑ j, J⁻¹ a j * deriv (fun t => B t j) 0 :=
    ((HasDerivAt.fun_sum fun j _ => (hB j).hasDerivAt.const_mul (J⁻¹ a j)).const_mul J.det).deriv
  rw [hDer BU (hDiff u v hu hv huφ hvφ), hDer BV (hDiff v u hv hu hvφ huφ)]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  simp only [mul_sub, BU, BV]

private theorem boundaryFlux_direction_germ {c : Constants} {g : Metric4} {φ : Function4}
    {U V : Source} {q : Four} (hM : U.1 =ᶠ[𝓝 q] V.1) (hS : U.2 =ᶠ[𝓝 q] V.2) (a : Index) :
    einsteinScalarBoundaryFlux c g φ U a q = einsteinScalarBoundaryFlux c g φ V a q := by
  simp only [einsteinScalarBoundaryFlux, connectionVariation, connectionNumerator,
    reciprocity_matrixD_germ hM, hM.eq_of_nhds, hS.eq_of_nhds]

private theorem current_germ {c : Constants} {g k : Metric4} {φ ψ : Function4}
    {U U' V V' : Source} {q : Four} (hg : g =ᶠ[𝓝 q] k) (hφ : φ =ᶠ[𝓝 q] ψ)
    (hU : U.1 =ᶠ[𝓝 q] U'.1 ∧ U.2 =ᶠ[𝓝 q] U'.2)
    (hV : V.1 =ᶠ[𝓝 q] V'.1 ∧ V.2 =ᶠ[𝓝 q] V'.2) :
    (fun a => einsteinScalarLagrangeCurrent c g φ U V a q) =
      fun a => einsteinScalarLagrangeCurrent c k ψ U' V' a q := by
  ext a
  have he (X X' Y Y' : Source)
      (hX : X.1 =ᶠ[𝓝 q] X'.1 ∧ X.2 =ᶠ[𝓝 q] X'.2)
      (hY : Y.1 =ᶠ[𝓝 q] Y'.1 ∧ Y.2 =ᶠ[𝓝 q] Y'.2) :
      (fun t => einsteinScalarBoundaryFlux c (affineMetric g X.1 t) (affineScalar φ X.2 t) Y a q) =
        fun t => einsteinScalarBoundaryFlux c (affineMetric k X'.1 t) (affineScalar ψ X'.2 t) Y' a q := by
    funext t
    have hM : affineMetric g X.1 t =ᶠ[𝓝 q] affineMetric k X'.1 t := by
      filter_upwards [hg, hX.1] with x hx hx'
      simp only [affineMetric, hx, hx']
    have hS : affineScalar φ X.2 t =ᶠ[𝓝 q] affineScalar ψ X'.2 t := by
      filter_upwards [hφ, hX.2] with x hx hx'
      simp only [affineScalar, hx, hx']
    rw [einsteinScalarBoundaryFlux_background_germ hM hS a,
      boundaryFlux_direction_germ hY.1 hY.2 a]
  unfold einsteinScalarLagrangeCurrent
  rw [he U U' V V' hU hV, he V V' U U' hV hU]

private theorem symmetric_bumpExtension {S : Set Four} {x : Four} (b : ContDiffBump x)
    (hb : tsupport b ⊆ S) {g : Metric4} (hg : ∀ y ∈ S, (g y)ᵀ = g y) :
    ∀ y, (b y • g y)ᵀ = b y • g y := by
  intro y
  by_cases hy : y ∈ S
  · simp only [Matrix.transpose_smul, hg y hy]
  · have hz : b y = 0 := Function.notMem_support.mp (fun h => hy (hb (subset_closure h)))
    simp [hz]

/-- The Lagrange density transformation only needs the original regular
open patch, the fixed chart germ, and two smooth symmetric directions. -/
theorem einsteinScalarLagrangeCurrent_pullMetric_on (c : Constants) {f : Four → Four}
    {Z : Development} {U V : Source} {O S : Set Four} {q : Four}
    (hO : IsOpen O) (hS : IsOpen S) (hq : q ∈ O) (hx : f q ∈ S)
    (hf : ContDiffOn ℝ 2 f O) (hZ : RegularOn Z S)
    (hU : ∀ i j, ContDiffOn ℝ ∞ (fun x => U.1 x i j) S)
    (hV : ∀ i j, ContDiffOn ℝ ∞ (fun x => V.1 x i j) S)
    (hUφ : ContDiffOn ℝ ∞ U.2 S) (hVφ : ContDiffOn ℝ ∞ V.2 S)
    (hUs : ∀ x ∈ S, (U.1 x).IsSymm) (hVs : ∀ x ∈ S, (V.1 x).IsSymm)
    (hJ : 0 < (jacobian f q).det) :
    (fun a => einsteinScalarLagrangeCurrent c (pullMetric f Z.1) (Z.2 ∘ f)
      (pullMetric f U.1, U.2 ∘ f) (pullMetric f V.1, V.2 ∘ f) a q) =
      (jacobian f q).det • ((jacobian f q)⁻¹ *ᵥ
        (fun a => einsteinScalarLagrangeCurrent c Z.1 Z.2 U V a (f q))) := by
  obtain ⟨b, hb⟩ := admBump_exists hO hq
  obtain ⟨d, hd⟩ := admBump_exists hS hx
  let F : Four → Four := fun y => b y • f y
  let g : Metric4 := fun y => d y • Z.1 y
  let φ : Function4 := fun y => d y • Z.2 y
  let U' : Source := (fun y => d y • U.1 y, fun y => d y • U.2 y)
  let V' : Source := (fun y => d y • V.1 y, fun y => d y • V.2 y)
  have hFC : ContDiff ℝ 2 F := admBump_smul hO hf b hb
  have hgc (i j : Index) : ContDiff ℝ ∞ (fun y => g y i j) :=
    admBump_smul hS (contDiffOn_infty.mpr fun n => hZ.metric i j n) d hd
  have hφc : ContDiff ℝ ∞ φ := admBump_smul hS (contDiffOn_infty.mpr hZ.scalar) d hd
  have hUc (i j : Index) : ContDiff ℝ ∞ (fun y => U'.1 y i j) := admBump_smul hS (hU i j) d hd
  have hVc (i j : Index) : ContDiff ℝ ∞ (fun y => V'.1 y i j) := admBump_smul hS (hV i j) d hd
  have hUφc : ContDiff ℝ ∞ U'.2 := admBump_smul hS hUφ d hd
  have hVφc : ContDiff ℝ ∞ V'.2 := admBump_smul hS hVφ d hd
  have hgs : ∀ y, (g y)ᵀ = g y := symmetric_bumpExtension d hd fun y hy => (hZ.signature y hy).1.eq
  have hU's : ∀ y, (U'.1 y)ᵀ = U'.1 y := symmetric_bumpExtension d hd fun y hy => (hUs y hy).eq
  have hV's : ∀ y, (V'.1 y)ᵀ = V'.1 y := symmetric_bumpExtension d hd fun y hy => (hVs y hy).eq
  have hFe : F =ᶠ[𝓝 q] f := b.eventuallyEq_one.mono fun y hy => by simp [F, hy]
  have hJg : jacobian F =ᶠ[𝓝 q] jacobian f := hFe.fderiv.fun_comp matrixOf
  have hF₀ : F q = f q := hFe.eq_of_nhds
  have hFx : Tendsto F (𝓝 q) (𝓝 (f q)) := hF₀ ▸ hFC.continuous.continuousAt
  have he {E : Type} [MulAction ℝ E] (G : Four → E) :
      (fun y => d y • G y) =ᶠ[𝓝 (f q)] G := d.eventuallyEq_one.mono fun y hy => by
        change (d y : ℝ) = 1 at hy
        simp only [hy, one_smul]
  have hComp {E : Type} {A B : Four → E} (he : A =ᶠ[𝓝 (f q)] B) : A ∘ F =ᶠ[𝓝 q] B ∘ f :=
    (he.comp_tendsto hFx).trans (hFe.fun_comp B)
  have hPull {A B : Metric4} (he : A =ᶠ[𝓝 (f q)] B) : pullMetric F A =ᶠ[𝓝 q] pullMetric f B := by
    filter_upwards [hJg, hComp he] with y hD hA
    change A (F y) = B (f y) at hA
    simp only [pullMetric, hD, hA]
  have hGe : g =ᶠ[𝓝 (f q)] Z.1 := he Z.1
  have hDet : (g (F q)).det < 0 := by rw [hF₀, hGe.eq_of_nhds]; exact (hZ.signature _ hx).2.2
  have h := einsteinScalarLagrangeCurrent_pullMetric c hFC hgc hUc hVc hφc hUφc hVφc
    hgs hU's hV's (hJg.eq_of_nhds ▸ hJ) hDet
  rw [hJg.eq_of_nhds, hF₀, current_germ (he Z.1) (he Z.2) ⟨he U.1, he U.2⟩ ⟨he V.1, he V.2⟩] at h
  exact (current_germ (hPull (he Z.1)) (hComp (he Z.2))
    ⟨hPull (he U.1), hComp (he U.2)⟩ ⟨hPull (he V.1), hComp (he V.2)⟩).symm.trans h

end QG.Scalar.Integration
