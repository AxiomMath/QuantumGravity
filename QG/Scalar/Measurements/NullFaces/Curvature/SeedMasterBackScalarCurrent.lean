import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScalarCurrent

/-! Recovering the scalar-wave variation from the current divergence. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.Scalar.Fields
open QG.Scalar.Geometry.ADM (scalarCurrent scalarCurrent_divergence contDiffAt_metric_iff)
open scoped ContDiff Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private massElement_affine_hasDerivAt from QG.Scalar.Integration.Charts.CanonicalLagrangeCornerGaugeJets

open private seedMasterScalarCurrent_smooth seedMasterScalarCurrent_rate
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScalarCurrent

set_option autoImplicit false
set_option maxHeartbeats 1300000

/-- Vanishing of the first variation of the densitized current divergence
implies the linearized scalar equation on a background solution. -/
theorem seedMaster_backScalar_of_current {g m : Metric4} {φ ψ : Function4} {p : Four}
    (hg : ContDiffAt ℝ 2 g p) (hm : ContDiffAt ℝ 2 m p)
    (hφ : ContDiffAt ℝ 3 φ p) (hψ : ContDiffAt ℝ 3 ψ p) (hdet : (g p).det < 0)
    (hgs : ∀ᶠ q in 𝓝 p, (g q).IsSymm) (hms : ∀ᶠ q in 𝓝 p, (m q).IsSymm)
    (hBox : box g φ p = 0)
    (hDiv : ∑ i, d4 (seedMasterScalarCurrent g m φ ψ i) i p = 0) :
    scalarWaveVariation g m φ ψ p = 0 := by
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
      massElement (affineMetric g m t p) * box (affineMetric g m t) (affineScalar φ ψ t) p)
      (massElement (g p) * scalarWaveVariation g m φ ψ p) 0 := by
    have hMassRate' : HasDerivAt (fun t => massElement (affineMetric g m t p)) _ 0 := hMassRate
    simpa only [affineMetric_zero, affineScalar_zero, hBox, mul_zero, zero_add] using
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
  have hMass : massElement (g p) ≠ 0 :=
    (Real.sqrt_pos.2 (neg_pos.mpr hdet)).ne'
  exact (mul_eq_zero.mp ((hCurrent.unique (hProduct.congr_of_eventuallyEq hEq)).symm.trans
    hDiv)).resolve_left hMass

end QG.Scalar.Laboratory
