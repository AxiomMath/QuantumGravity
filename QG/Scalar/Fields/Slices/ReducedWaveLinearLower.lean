import QG.Scalar.Fields.Peierls.MetricWaveVariation
import QG.Scalar.Fields.Slices.ADMScalarWave

/-! Exact first-jet coupling for the reduced Einstein–scalar equations. -/

noncomputable section

open Filter Matrix
open scoped Matrix Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry.Gauge

open private inverseDerivative inverseDerivativeVariation connectionNumeratorSecond
  gaugeConnectionCorrection gaugeSummand gaugeConnectionCorrectionDerivative metricSecond
  from QG.Scalar.Fields.Peierls.MetricWaveVariation

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private def lowerRaise (G : Tensor) (m : Index → Index → E →ₗ[ℝ] ℝ) (a b : Index) : E →ₗ[ℝ] ℝ :=
  ∑ k, G k b • (∑ j, G a j • m j k)

private theorem lowerRaise_apply (G : Tensor) (m : Index → Index → E →ₗ[ℝ] ℝ)
    (Y : E) (a b : Index) :
    lowerRaise G m a b Y = (G * (Matrix.of fun i j => m i j Y) * G) a b := by
  simp only [lowerRaise, Matrix.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Matrix.of_apply, mul_comm]

private theorem lowerRaise_metric {g m : Metric4} {p : Four} {Y : E}
    {lm : Index → Index → E →ₗ[ℝ] ℝ} (hm : ∀ a b, lm a b Y = m p a b) (a b : Index) :
    lowerRaise (g p)⁻¹ lm a b Y = raise (g p) (m p) a b := by
  rw [lowerRaise_apply, show (Matrix.of fun u v => lm u v Y) = m p from Matrix.ext hm]
  rfl

private def lowerConnectionNumerator (dm : Index → Index → Index → E →ₗ[ℝ] ℝ)
    (b i j : Index) : E →ₗ[ℝ] ℝ :=
  dm i b j + dm j b i - dm b i j

private def lowerConnectionVariation (g : Metric4) (p : Four)
    (m : Index → Index → E →ₗ[ℝ] ℝ) (dm : Index → Index → Index → E →ₗ[ℝ] ℝ)
    (a i j : Index) : E →ₗ[ℝ] ℝ :=
  (1 / 2 : ℝ) • ∑ b, (-(connectionNumerator g p b i j) • lowerRaise (g p)⁻¹ m a b +
    (g p)⁻¹ a b • lowerConnectionNumerator dm b i j)

private def lowerInvDerivativeVariation (g : Metric4) (p : Four)
    (m : Index → Index → E →ₗ[ℝ] ℝ) (dm : Index → Index → Index → E →ₗ[ℝ] ℝ)
    (k a b : Index) : E →ₗ[ℝ] ℝ :=
  let G := (g p)⁻¹
  let V := fun i j => -lowerRaise G m i j
  Neg.neg ((∑ j, G j b • ((∑ i, matrixD g k p i j • V a i) + ∑ i, G a i • dm k i j)) +
    ∑ j, (G * matrixD g k p) a j • V j b)

private def lowerConnectionDerivativeVariation (g : Metric4) (p : Four)
    (m : Index → Index → E →ₗ[ℝ] ℝ) (dm : Index → Index → Index → E →ₗ[ℝ] ℝ)
    (k a i j : Index) : E →ₗ[ℝ] ℝ :=
  (1 / 2 : ℝ) • ∑ b, (connectionNumerator g p b i j • lowerInvDerivativeVariation g p m dm k a b +
    inverseDerivative g p k a b • lowerConnectionNumerator dm b i j -
    connectionNumeratorSecond g p k b i j • lowerRaise (g p)⁻¹ m a b)

private def lowerRicciVariation (g : Metric4) (p : Four)
    (m : Index → Index → E →ₗ[ℝ] ℝ) (dm : Index → Index → Index → E →ₗ[ℝ] ℝ)
    (i j : Index) : E →ₗ[ℝ] ℝ :=
  let Γ := lowerConnectionVariation g p m dm
  ∑ a, (lowerConnectionDerivativeVariation g p m dm a a j i -
    lowerConnectionDerivativeVariation g p m dm j a a i +
      ∑ k, ((connection g p k j i • Γ a a k + connection g p a a k • Γ k j i) -
        (connection g p k a i • Γ a j k + connection g p a j k • Γ k a i)))

private def lowerGaugeCorrection (g : Metric4) (p : Four)
    (m : Index → Index → E →ₗ[ℝ] ℝ) (i a b : Index) : E →ₗ[ℝ] ℝ :=
  -∑ c, (connection g p c i a • m c b + connection g p c i b • m a c)

private def lowerGaugeCorrectionDerivative (g : Metric4) (p : Four)
    (m : Index → Index → E →ₗ[ℝ] ℝ) (dm : Index → Index → Index → E →ₗ[ℝ] ℝ)
    (k i a b : Index) : E →ₗ[ℝ] ℝ :=
  -∑ c, ((d4 (fun q => connection g q c i a) k p • m c b + connection g p c i a • dm k c b) +
    (connection g p c i b • dm k a c + d4 (fun q => connection g q c i b) k p • m a c))

private def lowerGaugeValue (γ : ℝ) (g : Metric4) (φ : Function4) (p : Four)
    (m : Index → Index → E →ₗ[ℝ] ℝ) (dm : Index → Index → Index → E →ₗ[ℝ] ℝ)
    (ψ : E →ₗ[ℝ] ℝ) (i : Index) : E →ₗ[ℝ] ℝ :=
  let G := (g p)⁻¹
  ∑ a, g p i a • ((∑ b, ∑ j, G b j • lowerConnectionVariation g p m dm a b j) -
    (γ * (G *ᵥ fun b => d4 φ b p) a) • ψ)

private def lowerGaugeDerivative (γ : ℝ) (g : Metric4) (φ : Function4) (p : Four)
    (m : Index → Index → E →ₗ[ℝ] ℝ) (dm : Index → Index → Index → E →ₗ[ℝ] ℝ)
    (ψ : E →ₗ[ℝ] ℝ) (k i : Index) : E →ₗ[ℝ] ℝ :=
  let C := lowerGaugeCorrection g p m
  let DC := lowerGaugeCorrectionDerivative g p m dm k
  (∑ a, ∑ b, (inverseDerivative g p k a b •
    (dm a b i + C a b i - (1 / 2 : ℝ) • (dm i a b + C i a b)) +
    (g p)⁻¹ a b • (DC a b i - (1 / 2 : ℝ) • DC i a b))) -
    (γ * d4 (d4 φ i) k p) • ψ -
    ∑ a, connection g p a k i • lowerGaugeValue γ g φ p m dm ψ a

/-- Correction to the covariant scalar wave operator on each metric component of
the reduced equation. `m` and `dm` read the metric value and coordinate first
derivatives from a common state, and `ψ` reads the scalar value. -/
def reducedMetricBoxLower (γ : ℝ) (g : Metric4) (φ : Function4) (p : Four)
    (m : Index → Index → E →ₗ[ℝ] ℝ) (dm : Index → Index → Index → E →ₗ[ℝ] ℝ)
    (ψ : E →ₗ[ℝ] ℝ) (i j : Index) : E →ₗ[ℝ] ℝ :=
  (2 : ℝ) • lowerRicciVariation g p m dm i j -
    (lowerGaugeDerivative γ g φ p m dm ψ i j + lowerGaugeDerivative γ g φ p m dm ψ j i) -
    ∑ a, ∑ b, (g p)⁻¹ a b • (∑ k, connection g p k a b • dm k i j)

/-- Correction to the covariant wave operator on the scalar component. -/
def reducedScalarBoxLower (γ : ℝ) (g : Metric4) (φ : Function4) (p : Four)
    (m : Index → Index → E →ₗ[ℝ] ℝ) (ψ : E →ₗ[ℝ] ℝ) : E →ₗ[ℝ] ℝ :=
  (∑ a, ∑ b, scalarHessian g φ p a b • lowerRaise (g p)⁻¹ m a b) +
    (γ * contract (g p)⁻¹ (scalarGradientSquare φ p)) • ψ

private theorem lowerConnectionNumerator_apply {m : Metric4} {p : Four} {Y : E}
    {dm : Index → Index → Index → E →ₗ[ℝ] ℝ}
    (hdm : ∀ k a b, dm k a b Y = matrixD m k p a b) (b i j : Index) :
    lowerConnectionNumerator dm b i j Y = connectionNumerator m p b i j := by
  simp only [lowerConnectionNumerator, LinearMap.sub_apply, LinearMap.add_apply, hdm, connectionNumerator]

private theorem lowerConnectionVariation_apply {g m : Metric4} {p : Four} {Y : E}
    {lm : Index → Index → E →ₗ[ℝ] ℝ} {dm : Index → Index → Index → E →ₗ[ℝ] ℝ}
    (hm : ∀ a b, lm a b Y = m p a b) (hdm : ∀ k a b, dm k a b Y = matrixD m k p a b)
    (a i j : Index) : lowerConnectionVariation g p lm dm a i j Y = connectionVariation g m p a i j := by
  simp only [lowerConnectionVariation, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply,
    smul_eq_mul, lowerRaise_metric hm, lowerConnectionNumerator_apply hdm,
    connectionVariation, Matrix.neg_apply, div_eq_inv_mul, mul_one]
  congr 1
  exact Finset.sum_congr rfl fun b _ => by ring

private theorem lowerInvDerivativeVariation_apply {g m : Metric4} {p : Four} {Y : E}
    {lm : Index → Index → E →ₗ[ℝ] ℝ} {dm : Index → Index → Index → E →ₗ[ℝ] ℝ}
    (hm : ∀ a b, lm a b Y = m p a b) (hdm : ∀ k a b, dm k a b Y = matrixD m k p a b)
    (k a b : Index) :
    lowerInvDerivativeVariation g p lm dm k a b Y = inverseDerivativeVariation g m p k a b := by
  simp only [lowerInvDerivativeVariation, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, hdm, lowerRaise_metric hm,
    inverseDerivativeVariation, Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  have h : ∑ i, matrixD g k p i j * -(raise (g p) (m p) a i) =
      ∑ i, -(raise (g p) (m p) a i) * matrixD g k p i j :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h, mul_comm]

private theorem lowerConnectionDerivativeVariation_apply {g m : Metric4} {p : Four} {Y : E}
    {lm : Index → Index → E →ₗ[ℝ] ℝ} {dm : Index → Index → Index → E →ₗ[ℝ] ℝ}
    (hm : ∀ a b, lm a b Y = m p a b) (hdm : ∀ k a b, dm k a b Y = matrixD m k p a b)
    (k a i j : Index) :
    lowerConnectionDerivativeVariation g p lm dm k a i j Y =
      connectionDerivativeVariationLower g m p k a i j := by
  simp only [lowerConnectionDerivativeVariation, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.sub_apply, smul_eq_mul, lowerInvDerivativeVariation_apply hm hdm,
    lowerConnectionNumerator_apply hdm, lowerRaise_metric hm,
    connectionDerivativeVariationLower, Matrix.neg_apply, div_eq_inv_mul, mul_one]
  congr 1
  exact Finset.sum_congr rfl fun b _ => by ring

private theorem lowerRicciVariation_apply {g m : Metric4} {p : Four} {Y : E}
    {lm : Index → Index → E →ₗ[ℝ] ℝ} {dm : Index → Index → Index → E →ₗ[ℝ] ℝ}
    (hm : ∀ a b, lm a b Y = m p a b) (hdm : ∀ k a b, dm k a b Y = matrixD m k p a b)
    (i j : Index) : lowerRicciVariation g p lm dm i j Y = ricciVariationLower g m p i j := by
  simp only [lowerRicciVariation, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, smul_eq_mul, lowerConnectionDerivativeVariation_apply hm hdm,
    lowerConnectionVariation_apply hm hdm, ricciVariationLower, ricciVariationQuadratic]
  exact Finset.sum_congr rfl fun a _ => congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => by ring)

private theorem lowerGaugeValue_apply {γ : ℝ} {g m : Metric4} {φ ψ : Function4} {p : Four} {Y : E}
    {lm : Index → Index → E →ₗ[ℝ] ℝ} {dm : Index → Index → Index → E →ₗ[ℝ] ℝ} {lψ : E →ₗ[ℝ] ℝ}
    (hm : ∀ a b, lm a b Y = m p a b) (hdm : ∀ k a b, dm k a b Y = matrixD m k p a b)
    (hψ : lψ Y = ψ p) (i : Index) :
    lowerGaugeValue γ g φ p lm dm lψ i Y = loweredWaveGauge γ g m φ ψ p i := by
  simp only [lowerGaugeValue, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    smul_eq_mul, lowerConnectionVariation_apply hm hdm, hψ, loweredWaveGauge, mulVec, dotProduct,
    scalarWaveGauge, contractedConnectionVariation]
  exact Finset.sum_congr rfl fun a _ => by ring

private theorem lowerGaugeDerivative_apply {γ : ℝ} {g m : Metric4} {φ ψ : Function4} {p : Four} {Y : E}
    {lm : Index → Index → E →ₗ[ℝ] ℝ} {dm : Index → Index → Index → E →ₗ[ℝ] ℝ} {lψ : E →ₗ[ℝ] ℝ}
    (hm : ∀ a b, lm a b Y = m p a b) (hdm : ∀ k a b, dm k a b Y = matrixD m k p a b)
    (hψ : lψ Y = ψ p) (k i : Index) :
    lowerGaugeDerivative γ g φ p lm dm lψ k i Y = waveGaugeDerivativeLower γ g m φ ψ p k i := by
  have hC (j a b : Index) : lowerGaugeCorrection g p lm j a b Y = gaugeConnectionCorrection g m p j a b := by
    simp only [lowerGaugeCorrection, gaugeConnectionCorrection, LinearMap.neg_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, hm]
    congr 1
    exact Finset.sum_congr rfl fun c _ => by ring
  have hDC (j a b : Index) : lowerGaugeCorrectionDerivative g p lm dm k j a b Y =
      gaugeConnectionCorrectionDerivative g m p k j a b := by
    simp only [lowerGaugeCorrectionDerivative, gaugeConnectionCorrectionDerivative, LinearMap.neg_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, hm, hdm]
    congr 1
    exact Finset.sum_congr rfl fun c _ => by ring
  simp only [lowerGaugeDerivative, waveGaugeDerivativeLower, gaugeSummand, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply, smul_eq_mul, hC, hDC, hdm,
    lowerGaugeValue_apply hm hdm hψ, hψ]
  congr 1
  have hsum : (∑ a, ∑ b, (inverseDerivative g p k a b *
      (matrixD m a p b i + gaugeConnectionCorrection g m p a b i -
        1 / 2 * (matrixD m i p a b + gaugeConnectionCorrection g m p i a b)) +
      (g p)⁻¹ a b * (gaugeConnectionCorrectionDerivative g m p k a b i -
        1 / 2 * gaugeConnectionCorrectionDerivative g m p k i a b))) =
      (∑ a, ∑ b, (inverseDerivative g p k a b *
        (matrixD m a p b i + gaugeConnectionCorrection g m p a b i -
          (matrixD m i p a b + gaugeConnectionCorrection g m p i a b) / 2) +
        (g p)⁻¹ a b * (gaugeConnectionCorrectionDerivative g m p k a b i -
          gaugeConnectionCorrectionDerivative g m p k i a b / 2))) := by
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hsum]
  ring

theorem reducedMetricBoxLower_apply {γ : ℝ} {g m : Metric4} {φ ψ : Function4} {p : Four} {Y : E}
    {lm : Index → Index → E →ₗ[ℝ] ℝ} {dm : Index → Index → Index → E →ₗ[ℝ] ℝ} {lψ : E →ₗ[ℝ] ℝ}
    (hm : ∀ a b, lm a b Y = m p a b) (hdm : ∀ k a b, dm k a b Y = matrixD m k p a b)
    (hψ : lψ Y = ψ p) (i j : Index) :
    reducedMetricBoxLower γ g φ p lm dm lψ i j Y = 2 * ricciVariationLower g m p i j -
      (waveGaugeDerivativeLower γ g m φ ψ p i j + waveGaugeDerivativeLower γ g m φ ψ p j i) -
      waveConnectionTerm g (fun q => m q i j) p := by
  simp only [reducedMetricBoxLower, waveConnectionTerm, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    lowerRicciVariation_apply hm hdm, lowerGaugeDerivative_apply hm hdm hψ, hdm, matrixD_apply]

theorem reducedScalarBoxLower_apply {γ : ℝ} {g m : Metric4} {φ ψ : Function4} {p : Four} {Y : E}
    {lm : Index → Index → E →ₗ[ℝ] ℝ} {lψ : E →ₗ[ℝ] ℝ}
    (hm : ∀ a b, lm a b Y = m p a b) (hψ : lψ Y = ψ p) :
    reducedScalarBoxLower γ g φ p lm lψ Y = contract (raise (g p) (m p)) (scalarHessian g φ p) +
      γ * ψ p * contract (g p)⁻¹ (scalarGradientSquare φ p) := by
  simp only [reducedScalarBoxLower, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, lowerRaise_metric hm, hψ, contract]
  rw [mul_right_comm γ]
  congr 1
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _

/-- The exact metric reduced equation with a general source, rewritten as a
covariant scalar wave for each metric component and a first-jet coupling. -/
theorem reducedMetricBox_iff {γ : ℝ} {g m : Metric4} {φ ψ : Function4} {p : Four} {Y : E}
    {lm : Index → Index → E →ₗ[ℝ] ℝ} {dm : Index → Index → Index → E →ₗ[ℝ] ℝ} {lψ : E →ₗ[ℝ] ℝ}
    (hg : ∀ a b, ContDiffAt ℝ 2 (fun q => g q a b) p)
    (hm : ∀ a b, ContDiffAt ℝ 2 (fun q => m q a b) p) (hdet : IsUnit (g p).det)
    (hgs : ∀ᶠ q in 𝓝 p, (g q).IsSymm) (hms : ∀ᶠ q in 𝓝 p, (m q).IsSymm)
    (hφ : ContDiffAt ℝ 2 φ p) (hψ : DifferentiableAt ℝ ψ p)
    (hlm : ∀ a b, lm a b Y = m p a b) (hdm : ∀ k a b, dm k a b Y = matrixD m k p a b)
    (hlψ : lψ Y = ψ p) (i j : Index) (J : ℝ) :
    (metricScalarRicciVariation γ g m φ ψ p i j -
      (waveGaugeCovariantDerivative γ g m φ ψ p i j + waveGaugeCovariantDerivative γ g m φ ψ p j i) / 2 = J) ↔
    box g (fun q => m q i j) p = -2 * J + reducedMetricBoxLower γ g φ p lm dm lψ i j Y := by
  have hbox : box g (fun q => m q i j) p = metricWavePrincipal g m p i j -
      waveConnectionTerm g (fun q => m q i j) p := by
    simp only [box, metricWavePrincipal, metricSecond, waveConnectionTerm, mul_sub, Finset.sum_sub_distrib]
  rw [metricScalarRicciVariation_sub_gauge hg hm hdet hgs hms hφ hψ,
    hbox, reducedMetricBoxLower_apply hlm hdm hlψ]
  constructor <;> intro h <;> linarith only [h]

/-- The extra term in the scalar reduced equation uses only field values. -/
theorem reducedScalarBox_iff {γ : ℝ} {g m : Metric4} {φ ψ : Function4} {p : Four} {Y : E}
    {lm : Index → Index → E →ₗ[ℝ] ℝ} {lψ : E →ₗ[ℝ] ℝ}
    (hm : ∀ a b, lm a b Y = m p a b) (hψ : lψ Y = ψ p) (J : ℝ) :
    (scalarWaveVariation g m φ ψ p + ∑ a, scalarWaveGauge γ g m φ ψ p a * d4 φ a p = J) ↔
    box g ψ p = J + reducedScalarBoxLower γ g φ p lm lψ Y := by
  rw [scalarWaveVariation_add_gauge, reducedScalarBoxLower_apply hm hψ]
  constructor <;> intro h <;> linarith only [h]

private theorem reduced_d4_smooth {f : Function4} (hf : ContDiff ℝ ∞ f) (k : Index) :
    ContDiff ℝ ∞ (d4 f k) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

set_option maxHeartbeats 1500000 in
theorem reducedMetricBoxLower_smooth {γ : ℝ} {g : Metric4} {φ : Function4}
    {m : Four → Index → Index → E →ₗ[ℝ] ℝ} {dm : Four → Index → Index → Index → E →ₗ[ℝ] ℝ}
    {ψ : Four → E →ₗ[ℝ] ℝ} {Y : Four → E}
    (hg : ∀ a b, ContDiff ℝ ∞ (fun p => g p a b))
    (hG : ∀ a b, ContDiff ℝ ∞ (fun p => (g p)⁻¹ a b)) (hφ : ContDiff ℝ ∞ (fun p => φ p))
    (hm : ∀ a b, ContDiff ℝ ∞ (fun p => m p a b (Y p)))
    (hdm : ∀ k a b, ContDiff ℝ ∞ (fun p => dm p k a b (Y p)))
    (hψ : ContDiff ℝ ∞ (fun p => ψ p (Y p))) (i j : Index) :
    ContDiff ℝ ∞ (fun p => reducedMetricBoxLower γ g φ p (m p) (dm p) (ψ p) i j (Y p)) := by
  have hg₁ (k a b : Index) : ContDiff ℝ ∞ (fun p => d4 (fun q => g q a b) k p) := reduced_d4_smooth (hg a b) k
  have hg₂ (k l a b : Index) : ContDiff ℝ ∞ (fun p => d4 (d4 (fun q => g q a b) l) k p) :=
    reduced_d4_smooth (hg₁ l a b) k
  have hφ₁ (k : Index) : ContDiff ℝ ∞ (fun p => d4 φ k p) := reduced_d4_smooth hφ k
  have hφ₂ (k l : Index) : ContDiff ℝ ∞ (fun p => d4 (d4 φ l) k p) := reduced_d4_smooth (hφ₁ l) k
  have hΓ (a b c : Index) : ContDiff ℝ ∞ (fun p => connection g p a b c) := by
    simp only [connection_eq_sum, connectionNumerator, matrixD_apply]
    apply ContDiff.div_const
    exact ContDiff.sum fun k _ => (hG a k).mul (((hg₁ b k c).add (hg₁ c k b)).sub (hg₁ k b c))
  have hΓ₁ (k a b c : Index) : ContDiff ℝ ∞ (fun p => d4 (fun q => connection g q a b c) k p) :=
    reduced_d4_smooth (hΓ a b c) k
  simp only [reducedMetricBoxLower, lowerRicciVariation, lowerConnectionDerivativeVariation,
    lowerInvDerivativeVariation, lowerConnectionVariation, lowerConnectionNumerator, lowerRaise,
    lowerGaugeDerivative, lowerGaugeCorrection, lowerGaugeCorrectionDerivative, lowerGaugeValue,
    LinearMap.smul_apply, smul_eq_mul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply,
    LinearMap.neg_apply, inverseDerivative, connectionNumeratorSecond, connectionNumerator, metricSecond,
    raise, matrixD_apply, Matrix.neg_apply, Matrix.mul_apply, mulVec, dotProduct]
  repeat' first
    | exact contDiff_const
    | exact hg _ _
    | exact hG _ _
    | exact hg₁ _ _ _
    | exact hg₂ _ _ _ _
    | exact hφ₁ _
    | exact hφ₂ _ _
    | exact hΓ _ _ _
    | exact hΓ₁ _ _ _ _
    | exact hm _ _
    | exact hdm _ _ _
    | exact hψ
    | apply ContDiff.sum; intro _ _
    | apply ContDiff.add
    | apply ContDiff.sub
    | apply ContDiff.mul
    | apply ContDiff.neg

theorem reducedScalarBoxLower_smooth {γ : ℝ} {g : Metric4} {φ : Function4}
    {m : Four → Index → Index → E →ₗ[ℝ] ℝ} {ψ : Four → E →ₗ[ℝ] ℝ} {Y : Four → E}
    (hg : ∀ a b, ContDiff ℝ ∞ (fun p => g p a b))
    (hG : ∀ a b, ContDiff ℝ ∞ (fun p => (g p)⁻¹ a b)) (hφ : ContDiff ℝ ∞ (fun p => φ p))
    (hm : ∀ a b, ContDiff ℝ ∞ (fun p => m p a b (Y p)))
    (hψ : ContDiff ℝ ∞ (fun p => ψ p (Y p))) :
    ContDiff ℝ ∞ (fun p => reducedScalarBoxLower γ g φ p (m p) (ψ p) (Y p)) := by
  have hg₁ (k a b : Index) : ContDiff ℝ ∞ (fun p => d4 (fun q => g q a b) k p) := reduced_d4_smooth (hg a b) k
  have hφ₁ (k : Index) : ContDiff ℝ ∞ (fun p => d4 φ k p) := reduced_d4_smooth hφ k
  have hφ₂ (k l : Index) : ContDiff ℝ ∞ (fun p => d4 (d4 φ l) k p) := reduced_d4_smooth (hφ₁ l) k
  simp only [reducedScalarBoxLower, lowerRaise, scalarHessian, gamma_apply, scalarGradientSquare,
    Matrix.of_apply, contract, connection_eq_sum, connectionNumerator, matrixD_apply,
    LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  repeat' first
    | exact contDiff_const
    | exact hG _ _
    | exact hg₁ _ _ _
    | exact hφ₁ _
    | exact hφ₂ _ _
    | exact hm _ _
    | exact hψ
    | apply ContDiff.sum; intro _ _
    | apply ContDiff.add
    | apply ContDiff.sub
    | apply ContDiff.mul
    | apply ContDiff.div_const
    | apply ContDiff.neg

private theorem reduced_d4_zero {f : Function4} {p : Four} {v : ℝ}
    (h : f =ᶠ[𝓝 p] fun _ => v) (k : Index) : d4 f k p = 0 := by
  rw [d4, h.fderiv_eq, fderiv_const_apply, _root_.zero_apply]

private theorem reduced_d4_eventually_zero {f : Function4} {p : Four} {v : ℝ}
    (h : f =ᶠ[𝓝 p] fun _ => v) (k : Index) : d4 f k =ᶠ[𝓝 p] fun _ => 0 :=
  h.eventually_nhds.mono fun _ hq => reduced_d4_zero hq k

theorem reducedMetricBoxLower_eq_zero {γ : ℝ} {g : Metric4} {φ : Function4} {p : Four}
    {g₀ : Tensor} {φ₀ : ℝ} (hg : g =ᶠ[𝓝 p] fun _ => g₀) (hφ : φ =ᶠ[𝓝 p] fun _ => φ₀)
    (m : Index → Index → E →ₗ[ℝ] ℝ) (dm : Index → Index → Index → E →ₗ[ℝ] ℝ)
    (ψ : E →ₗ[ℝ] ℝ) (i j : Index) : reducedMetricBoxLower γ g φ p m dm ψ i j = 0 := by
  have hg₁ (k a b : Index) : d4 (fun q => g q a b) k =ᶠ[𝓝 p] fun _ => 0 :=
    reduced_d4_eventually_zero (hg.fun_comp fun M => M a b) k
  have hg₂ (k l a b : Index) : d4 (d4 (fun q => g q a b) l) k p = 0 := reduced_d4_zero (hg₁ l a b) k
  have hφ₁ (k : Index) : d4 φ k =ᶠ[𝓝 p] fun _ => 0 := reduced_d4_eventually_zero hφ k
  have hφ₂ (k l : Index) : d4 (d4 φ l) k p = 0 := reduced_d4_zero (hφ₁ l) k
  have hΓ (a b c : Index) : (fun q => connection g q a b c) =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [hg.eventually_nhds] with q hq
    change g =ᶠ[𝓝 q] (fun _ => g₀) at hq
    have hd (k i j : Index) : d4 (fun r => g r i j) k q = 0 := reduced_d4_zero (hq.fun_comp fun M => M i j) k
    simp [connection_eq_sum, connectionNumerator, matrixD_apply, hd]
  have hΓ₁ (k a b c : Index) : d4 (fun q => connection g q a b c) k p = 0 := reduced_d4_zero (hΓ a b c) k
  have hΓ₀ (a b c : Index) : connection g p a b c = 0 := (hΓ a b c).self_of_nhds
  have hg₀ (k a b : Index) : d4 (fun q => g q a b) k p = 0 := (hg₁ k a b).self_of_nhds
  have hnum (k b i j : Index) : connectionNumeratorSecond g p k b i j = 0 := by
    simp [connectionNumeratorSecond, metricSecond, hg₂]
  have hinv (k a b : Index) : inverseDerivative g p k a b = 0 := by
    have hd : matrixD g k p = 0 := Matrix.ext fun a b => hg₀ k a b
    simp [inverseDerivative, raise, hd]
  simp [reducedMetricBoxLower, lowerRicciVariation, lowerConnectionDerivativeVariation,
    lowerGaugeDerivative, lowerGaugeCorrectionDerivative, connectionNumerator, hg₀, hinv, hnum,
    hΓ₀, hΓ₁, hφ₂]

theorem reducedScalarBoxLower_eq_zero {γ : ℝ} {g : Metric4} {φ : Function4} {p : Four}
    {φ₀ : ℝ} (hφ : φ =ᶠ[𝓝 p] fun _ => φ₀)
    (m : Index → Index → E →ₗ[ℝ] ℝ) (ψ : E →ₗ[ℝ] ℝ) : reducedScalarBoxLower γ g φ p m ψ = 0 := by
  have hφ₁ (k : Index) : d4 φ k =ᶠ[𝓝 p] fun _ => 0 := reduced_d4_eventually_zero hφ k
  have hφ₂ (k l : Index) : d4 (d4 φ l) k p = 0 := reduced_d4_zero (hφ₁ l) k
  have hφ₀ (k : Index) : d4 φ k p = 0 := (hφ₁ k).self_of_nhds
  simp [reducedScalarBoxLower, scalarHessian, scalarGradientSquare, contract, hφ₂, hφ₀]

end QG.Scalar.Fields
