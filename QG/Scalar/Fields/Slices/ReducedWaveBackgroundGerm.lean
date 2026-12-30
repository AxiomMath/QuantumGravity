import QG.Scalar.Fields.Peierls.MetricWaveVariation

/-! Reduced residuals depend on the background metric and scalar germs. -/

noncomputable section

open Filter Matrix
open scoped ContDiff Topology Matrix

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry.Gauge (matrixD matrixD_apply)

private theorem reducedGerm_d4 {f f' : Function4} {p : Four} (h : f =ᶠ[𝓝 p] f') (k : Index) :
    d4 f k p = d4 f' k p := by
  unfold d4
  rw [h.fderiv_eq]

private theorem reducedGerm_d4_near {f f' : Function4} {p : Four} (h : f =ᶠ[𝓝 p] f') (k : Index) :
    d4 f k =ᶠ[𝓝 p] d4 f' k := h.eventually_nhds.mono fun _ hq => reducedGerm_d4 hq k

private theorem reducedGerm_matrixD {g g' : Metric4} {p : Four} (h : g =ᶠ[𝓝 p] g') (k : Index) :
    matrixD g k p = matrixD g' k p := by
  ext a b
  simp only [matrixD_apply]
  exact reducedGerm_d4 (h.fun_comp fun M => M a b) k

private theorem reducedGerm_connection {g g' : Metric4} {p : Four} (h : g =ᶠ[𝓝 p] g') (a i j : Index) :
    connection g p a i j = connection g' p a i j := by
  simp only [connection_eq_sum, connectionNumerator, reducedGerm_matrixD h, h.self_of_nhds]

private theorem reducedGerm_ricci {g g' : Metric4} {p : Four} (h : g =ᶠ[𝓝 p] g') (i j : Index) :
    ricci g p i j = ricci g' p i j := by
  have hd (k a i j : Index) : d4 (fun q => connection g q a i j) k p =
      d4 (fun q => connection g' q a i j) k p :=
    reducedGerm_d4 (h.eventually_nhds.mono fun _ hq => reducedGerm_connection hq a i j) k
  simp only [ricci, Matrix.of_apply, riemann, hd, reducedGerm_connection h]

/-- The covariant wave operator is unchanged when the metric and scalar are replaced by equal germs. -/
theorem reducedGerm_box {g g' : Metric4} {f f' : Function4} {p : Four}
    (hg : g =ᶠ[𝓝 p] g') (hf : f =ᶠ[𝓝 p] f') : box g f p = box g' f' p := by
  simp only [box, hg.self_of_nhds, reducedGerm_d4 (reducedGerm_d4_near hf _),
    reducedGerm_d4 hf, reducedGerm_connection hg]

/-- The gauge vector from the two variations is unchanged by background germ equality. -/
theorem reducedGerm_scalarWaveGauge {γ : ℝ} {g g' m : Metric4} {φ φ' ψ : Function4} {p : Four}
    (hg : g =ᶠ[𝓝 p] g') (hφ : φ =ᶠ[𝓝 p] φ') :
    scalarWaveGauge γ g m φ ψ p = scalarWaveGauge γ g' m φ' ψ p := by
  funext a
  simp only [scalarWaveGauge, contractedConnectionVariation, connectionVariation, connectionNumerator,
    reducedGerm_matrixD hg, hg.self_of_nhds, mulVec, dotProduct, reducedGerm_d4 hφ]

theorem reducedGerm_waveGaugeCovariantDerivative {γ : ℝ} {g g' m : Metric4}
    {φ φ' ψ : Function4} {p : Four} (hg : g =ᶠ[𝓝 p] g') (hφ : φ =ᶠ[𝓝 p] φ') (k i : Index) :
    waveGaugeCovariantDerivative γ g m φ ψ p k i = waveGaugeCovariantDerivative γ g' m φ' ψ p k i := by
  have hnear : loweredWaveGauge γ g m φ ψ =ᶠ[𝓝 p] loweredWaveGauge γ g' m φ' ψ := by
    filter_upwards [hg.eventually_nhds,hφ.eventually_nhds] with q hq hr
    change g =ᶠ[𝓝 q] g' at hq
    change φ =ᶠ[𝓝 q] φ' at hr
    simp only [loweredWaveGauge, hq.self_of_nhds, reducedGerm_scalarWaveGauge hq hr]
  have hd : (fun q => loweredWaveGauge γ g m φ ψ q i) =ᶠ[𝓝 p]
      (fun q => loweredWaveGauge γ g' m φ' ψ q i) := hnear.fun_comp fun u => u i
  simp only [waveGaugeCovariantDerivative, reducedGerm_d4 hd,
    hnear.self_of_nhds, reducedGerm_connection hg]

theorem reducedGerm_metricScalarRicciVariation {γ : ℝ} {g g' m : Metric4}
    {φ φ' ψ : Function4} {p : Four} (hg : g =ᶠ[𝓝 p] g') (hφ : φ =ᶠ[𝓝 p] φ')
    (hg₂ : ∀ a b, ContDiffAt ℝ 2 (fun q => g q a b) p)
    (hm₂ : ∀ a b, ContDiffAt ℝ 2 (fun q => m q a b) p) (hdet : IsUnit (g p).det)
    (hφ₁ : DifferentiableAt ℝ φ p) (hψ₁ : DifferentiableAt ℝ ψ p) (i j : Index) :
    metricScalarRicciVariation γ g m φ ψ p i j = metricScalarRicciVariation γ g' m φ' ψ p i j := by
  have hg'₂ (a b : Index) : ContDiffAt ℝ 2 (fun q => g' q a b) p :=
    (hg₂ a b).congr_of_eventuallyEq ((hg.fun_comp fun M => M a b).symm)
  have hdet' : IsUnit (g' p).det := hg.self_of_nhds ▸ hdet
  have hφ'₁ : DifferentiableAt ℝ φ' p := hφ₁.congr_of_eventuallyEq hφ.symm
  have hG (t : ℝ) : affineMetric g m t =ᶠ[𝓝 p] affineMetric g' m t := hg.mono fun q hq => by
    simp only [affineMetric, hq]
  have hΦ (t : ℝ) : affineScalar φ ψ t =ᶠ[𝓝 p] affineScalar φ' ψ t := hφ.mono fun q hq => by
    simp only [affineScalar, hq]
  have he : (fun t => ricci (affineMetric g m t) p i j -
      γ / 2 * (d4 (affineScalar φ ψ t) i p * d4 (affineScalar φ ψ t) j p)) =
    fun t => ricci (affineMetric g' m t) p i j -
      γ / 2 * (d4 (affineScalar φ' ψ t) i p * d4 (affineScalar φ' ψ t) j p) := by
    funext t
    rw [reducedGerm_ricci (hG t), reducedGerm_d4 (hΦ t), reducedGerm_d4 (hΦ t)]
  have h := hasDerivAt_metricScalarRicci_affine hg₂ hm₂ hdet hφ₁ hψ₁ γ i j
  rw [he] at h
  exact h.unique (hasDerivAt_metricScalarRicci_affine hg'₂ hm₂ hdet' hφ'₁ hψ₁ γ i j)

theorem reducedGerm_scalarWaveVariation {g g' m : Metric4} {φ φ' ψ : Function4} {p : Four}
    (hg : g =ᶠ[𝓝 p] g') (hφ : φ =ᶠ[𝓝 p] φ') :
    scalarWaveVariation g m φ ψ p = scalarWaveVariation g' m φ' ψ p := by
  have hΓ (a i j : Index) : connection g p a i j = connection g' p a i j :=
    reducedGerm_connection hg a i j
  simp only [scalarWaveVariation, reducedGerm_box hg (EventuallyEq.refl _ _),
    QG.Scalar.Geometry.Gauge.scalarHessian, QG.Scalar.Geometry.Gauge.gamma_apply,
    contractedConnectionVariation, connectionVariation, connectionNumerator, hg.self_of_nhds,
    reducedGerm_matrixD hg, reducedGerm_d4 hφ, reducedGerm_d4 (reducedGerm_d4_near hφ _), hΓ]

/-- The reduced metric residual transfers from an extension agreeing locally with
the original background. No symmetry or field equation for the background is needed here. -/
theorem reducedMetricResidual_congr_background {γ : ℝ} {g g' m : Metric4}
    {φ φ' ψ : Function4} {p : Four} (hg : g =ᶠ[𝓝 p] g') (hφ : φ =ᶠ[𝓝 p] φ')
    (hg₂ : ∀ a b, ContDiffAt ℝ 2 (fun q => g q a b) p)
    (hm₂ : ∀ a b, ContDiffAt ℝ 2 (fun q => m q a b) p) (hdet : IsUnit (g p).det)
    (hφ₁ : DifferentiableAt ℝ φ p) (hψ₁ : DifferentiableAt ℝ ψ p) (i j : Index) :
    metricScalarRicciVariation γ g m φ ψ p i j -
      (waveGaugeCovariantDerivative γ g m φ ψ p i j + waveGaugeCovariantDerivative γ g m φ ψ p j i) / 2 =
    metricScalarRicciVariation γ g' m φ' ψ p i j -
      (waveGaugeCovariantDerivative γ g' m φ' ψ p i j + waveGaugeCovariantDerivative γ g' m φ' ψ p j i) / 2 := by
  simp only [reducedGerm_metricScalarRicciVariation hg hφ hg₂ hm₂ hdet hφ₁ hψ₁,
    reducedGerm_waveGaugeCovariantDerivative hg hφ]

theorem reducedScalarResidual_congr_background {γ : ℝ} {g g' m : Metric4}
    {φ φ' ψ : Function4} {p : Four} (hg : g =ᶠ[𝓝 p] g') (hφ : φ =ᶠ[𝓝 p] φ') :
    scalarWaveVariation g m φ ψ p + (∑ a, scalarWaveGauge γ g m φ ψ p a * d4 φ a p) =
    scalarWaveVariation g' m φ' ψ p + (∑ a, scalarWaveGauge γ g' m φ' ψ p a * d4 φ' a p) := by
  simp only [reducedGerm_scalarWaveVariation hg hφ, reducedGerm_scalarWaveGauge hg hφ, reducedGerm_d4 hφ]

end QG.Scalar.Fields
