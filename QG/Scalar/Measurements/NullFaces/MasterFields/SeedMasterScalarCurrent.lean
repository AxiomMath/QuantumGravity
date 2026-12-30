import QG.Scalar.Geometry.Spacetime.ScalarDivergence
import QG.Scalar.Fields.Peierls.WaitParameterDerivative
import QG.Scalar.Integration.Charts.CanonicalLagrangeCornerGaugeJets

/-! Linearization of the divergence form of the scalar wave equation. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.Scalar.Fields
open QG.Scalar.Geometry.ADM (scalarCurrent scalarCurrent_divergence contDiffAt_metric_iff)
open scoped ContDiff Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private entry from QG.Scalar.Geometry.Spacetime.MetricDifferential
open private scalarCurrent_eq from QG.Scalar.Geometry.Spacetime.ScalarDivergence
open private parameter_slice_derivative from QG.Scalar.Fields.Peierls.WaitParameterDerivative
open private massElement_affine_hasDerivAt from QG.Scalar.Integration.Charts.CanonicalLagrangeCornerGaugeJets

set_option autoImplicit false
set_option maxHeartbeats 1300000

def seedMasterScalarCurrent (g m : Metric4) (φ ψ : Function4) (i : Index) (p : Four) : ℝ :=
  massElement (g p) * ∑ j, ((g p)⁻¹ i j * d4 ψ j p +
    (((g p)⁻¹ * m p).trace / 2 * (g p)⁻¹ i j - raise (g p) (m p) i j) * d4 φ j p)

private theorem seedMasterScalarCurrent_rate {g m : Metric4} {φ ψ : Function4} {p : Four}
    (hdet : (g p).det < 0) (hφ : DifferentiableAt ℝ φ p) (hψ : DifferentiableAt ℝ ψ p) (i : Index) :
    HasDerivAt (fun t => scalarCurrent (affineMetric g m t) (affineScalar φ ψ t) i p)
      (seedMasterScalarCurrent g m φ ψ i p) 0 := by
  have hJ (j : Index) : HasDerivAt
      (fun t => (affineMetric g m t p)⁻¹ i j * d4 (affineScalar φ ψ t) j p)
      ((-(raise (g p) (m p)) i j) * d4 φ j p + (g p)⁻¹ i j * d4 ψ j p) 0 := by
    simp only [d4_affine hφ hψ]
    simpa only [affineMetric, zero_smul, zero_mul, add_zero, Matrix.neg_apply] using
      (hasDerivAt_inverseMetric_entry (g p) (m p) (isUnit_iff_ne_zero.mpr hdet.ne) i j).fun_mul
        (hasDerivAt_affine_value (d4 φ j p) (d4 ψ j p))
  have h := (massElement_affine_hasDerivAt (g p) (m p) hdet).mul
    (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => hJ j)
  unfold scalarCurrent Matrix.mulVec dotProduct
  apply h.congr_deriv
  simp only [affineMetric_zero, affineScalar_zero, seedMasterScalarCurrent, zero_smul, add_zero,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem seedMasterScalarCurrent_smooth {g m : Metric4} {φ ψ : Function4} {p : Four}
    (hg : ContDiffAt ℝ 2 g p) (hm : ContDiffAt ℝ 2 m p)
    (hφ : ContDiffAt ℝ 3 φ p) (hψ : ContDiffAt ℝ 3 ψ p)
    (hdet : (g p).det < 0) (i : Index) :
    ContDiffAt ℝ 2
      (fun z : ℝ × Four => scalarCurrent (affineMetric g m z.1) (affineScalar φ ψ z.1) i z.2)
      (0,p) := by
  let G (z : ℝ × Four) := affineMetric g m z.1 z.2
  let Φ (z : ℝ × Four) := affineScalar φ ψ z.1 z.2
  have hG : ContDiffAt ℝ 2 G (0,p) :=
    (hg.comp (0,p) contDiffAt_snd).add (contDiffAt_fst.smul (hm.comp (0,p) contDiffAt_snd))
  have hΦ : ContDiffAt ℝ 3 Φ (0,p) :=
    (hφ.comp (0,p) contDiffAt_snd).add (contDiffAt_fst.mul (hψ.comp (0,p) contDiffAt_snd))
  have hEntry (i j : Index) : ContDiffAt ℝ 2 (fun z => G z i j) (0,p) :=
    (entry i j).contDiff.contDiffAt.comp (0,p) hG
  have hDet {A : ℝ × Four → Tensor}
      (hA : ∀ a b, ContDiffAt ℝ 2 (fun z => A z a b) (0,p)) :
      ContDiffAt ℝ 2 (fun z => (A z).det) (0,p) := by
    simp only [Matrix.det_apply']
    exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun j _ => hA (σ j) j)
  have hGdet : (G (0,p)).det < 0 := by simpa only [G, affineMetric_zero] using hdet
  have hInv (j : Index) : ContDiffAt ℝ 2 (fun z => (G z)⁻¹ i j) (0,p) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
    refine ((hDet hEntry).inv hGdet.ne).mul (hDet ?_)
    intro a b
    by_cases h : a = j
    · subst a
      simpa only [Matrix.updateRow_self] using
        (contDiffAt_const (c := (Pi.single i (1 : ℝ) : Index → ℝ) b))
    · simpa only [Matrix.updateRow_ne h] using hEntry a b
  have hMass : ContDiffAt ℝ 2 (fun z => massElement (G z)) (0,p) :=
    (hDet hEntry).neg.sqrt (neg_ne_zero.mpr hGdet.ne)
  have hGrad (j : Index) :
      ContDiffAt ℝ 2 (fun z : ℝ × Four => d4 (affineScalar φ ψ z.1) j z.2) (0,p) := by
    apply ((hΦ.fderiv_right (m := 2) (by norm_num)).clm_apply
      (contDiffAt_const (c := ((0,unit4 j) : ℝ × Four)))).congr_of_eventuallyEq
    filter_upwards [hΦ.eventually (by simp)] with z hz
    exact coordinate_slice_derivative (hz.differentiableAt (by norm_num)) j
  simp only [scalarCurrent, Matrix.mulVec, dotProduct]
  exact hMass.mul (ContDiffAt.sum fun j _ => (hInv j).mul (hGrad j))

private theorem seedMasterScalarCurrent_differentiableAt {g m : Metric4} {φ ψ : Function4} {p : Four}
    (hg : ContDiffAt ℝ 2 g p) (hm : ContDiffAt ℝ 2 m p)
    (hφ : ContDiffAt ℝ 3 φ p) (hψ : ContDiffAt ℝ 3 ψ p) (hdet : (g p).det < 0)
    (i : Index) : DifferentiableAt ℝ (seedMasterScalarCurrent g m φ ψ i) p := by
  let F (z : ℝ × Four) :=
    scalarCurrent (affineMetric g m z.1) (affineScalar φ ψ z.1) i z.2
  have hF : ContDiffAt ℝ 2 F (0,p) := seedMasterScalarCurrent_smooth hg hm hφ hψ hdet i
  have hD : ContDiffAt ℝ 1 (fderiv ℝ F) (0,p) := hF.fderiv_right (by norm_num)
  have hLine : ContDiffAt ℝ 1 (fun q : Four => ((0 : ℝ),q)) p :=
    contDiffAt_const.prodMk contDiffAt_id
  have hdetNear : ∀ᶠ q in 𝓝 p, (g q).det < 0 :=
    ((QG.Scalar.Geometry.ADM.det_differentiable _).continuousAt.comp hg.continuousAt).eventually_lt
      continuousAt_const hdet
  apply ((hD.comp p hLine).clm_apply
    (contDiffAt_const (c := ((1,0) : ℝ × Four)))).differentiableAt_one.congr_of_eventuallyEq
  have hFnear := hLine.continuousAt.eventually (hF.eventually (by simp))
  filter_upwards [hFnear, hdetNear, hφ.eventually (by simp), hψ.eventually (by simp)]
    with q hq hqd hqφ hqψ
  exact (seedMasterScalarCurrent_rate hqd (hqφ.differentiableAt (by norm_num))
    (hqψ.differentiableAt (by norm_num)) i).unique
      (parameter_slice_derivative (hq.differentiableAt (by norm_num)))

theorem seedMasterScalarCurrent_divergence {g m : Metric4} {φ ψ : Function4} {p : Four}
    (hg : ContDiffAt ℝ 2 g p) (hm : ContDiffAt ℝ 2 m p)
    (hφ : ContDiffAt ℝ 3 φ p) (hψ : ContDiffAt ℝ 3 ψ p) (hdet : (g p).det < 0)
    (hgs : ∀ᶠ q in 𝓝 p, (g q).IsSymm) (hms : ∀ᶠ q in 𝓝 p, (m q).IsSymm)
    (hBox : box g φ p = 0) (hWave : scalarWaveVariation g m φ ψ p = 0) :
    ∑ i, d4 (seedMasterScalarCurrent g m φ ψ i) i p = 0 := by
  have hdetNear : ∀ᶠ q in 𝓝 p, (g q).det < 0 :=
    ((QG.Scalar.Geometry.ADM.det_differentiable _).continuousAt.comp hg.continuousAt).eventually_lt
      continuousAt_const hdet
  have hRate (i : Index) := hasDerivAt_d4_of_family
    (seedMasterScalarCurrent_smooth hg hm hφ hψ hdet i) (V := seedMasterScalarCurrent g m φ ψ i)
    (by
      filter_upwards [hdetNear, hφ.eventually (by simp), hψ.eventually (by simp)] with q hq hφq hψq
      exact seedMasterScalarCurrent_rate hq (hφq.differentiableAt (by norm_num))
        (hψq.differentiableAt (by norm_num)) i) i
  have hCurrent := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hRate i
  have hφ₂ := hφ.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)
  have hψ₂ := hψ.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)
  have hBoxRate := hasDerivAt_box_affine
    (fun i j => (contDiffAt_metric_iff.mp hg i j).differentiableAt two_ne_zero)
    (fun i j => (contDiffAt_metric_iff.mp hm i j).differentiableAt two_ne_zero)
    (isUnit_iff_ne_zero.mpr hdet.ne) hφ₂ hψ₂
  have hMassRate := massElement_affine_hasDerivAt (g p) (m p) hdet
  have hProduct : HasDerivAt (fun t =>
      massElement (affineMetric g m t p) * box (affineMetric g m t) (affineScalar φ ψ t) p) 0 0 := by
    have hMassRate' : HasDerivAt (fun t => massElement (affineMetric g m t p)) _ 0 := hMassRate
    simpa only [affineMetric_zero, affineScalar_zero, hBox, hWave, mul_zero, add_zero] using
      hMassRate'.fun_mul hBoxRate
  have hdetParameter : ∀ᶠ t : ℝ in 𝓝 0, (affineMetric g m t p).det < 0 := by
    have hC : ContinuousAt (fun t : ℝ => (affineMetric g m t p).det) 0 :=
      (QG.Scalar.Geometry.ADM.det_differentiable _).continuousAt.comp
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    exact hC.eventually_lt continuousAt_const (by simpa only [affineMetric_zero] using hdet)
  have hEq : (fun t => ∑ i, d4 (scalarCurrent (affineMetric g m t) (affineScalar φ ψ t) i) i p)
      =ᶠ[𝓝 0] fun t =>
        massElement (affineMetric g m t p) * box (affineMetric g m t) (affineScalar φ ψ t) p := by
    filter_upwards [hdetParameter] with t ht
    have hs : ∀ᶠ q in 𝓝 p, (affineMetric g m t q).IsSymm := by
      filter_upwards [hgs,hms] with q hq hq'
      show (g q + t • m q)ᵀ = g q + t • m q
      rw [Matrix.transpose_add, Matrix.transpose_smul, hq.eq, hq'.eq]
    exact scalarCurrent_divergence
      ((hg.differentiableAt two_ne_zero).add ((hm.differentiableAt two_ne_zero).const_smul t))
      ht hs (hφ₂.add (contDiffAt_const.mul hψ₂))
  exact hCurrent.unique (hProduct.congr_of_eventuallyEq hEq)

end QG.Scalar.Laboratory
