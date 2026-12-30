import QG.Scalar.Geometry.Spacetime.HarmonicEinstein

/-! The difference equation for two harmonic Einstein–scalar solutions
with the principal operator frozen at the first metric. -/

noncomputable section
open QG.ScalarModel Matrix
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.Gauge

def secondDerivative (u : Function4) (p : Four) : Tensor :=
  Matrix.of fun i j => d4 (d4 u j) i p

def wavePrincipalPart (B : Tensor) (u : Function4) (p : Four) : ℝ :=
  contract B (secondDerivative u p)

private theorem d4_sub {u v : Function4} {p : Four}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) (i : Index) :
    d4 (u - v) i p = d4 u i p - d4 v i p := by
  simp only [d4, fderiv_sub hu hv, _root_.sub_apply]

private theorem d4_smoothAt {u : Function4} {p : Four} (hu : ContDiffAt ℝ 2 u p)
    (i : Index) : DifferentiableAt ℝ (d4 u i) p :=
  ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero

theorem secondDerivative_sub {u v : Function4} {p : Four}
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    secondDerivative (u - v) p = secondDerivative u p - secondDerivative v p := by
  have he (j : Index) : d4 (u - v) j =ᶠ[nhds p] d4 u j - d4 v j := by
    filter_upwards [hu.eventually (by norm_num : (2 : WithTop ℕ∞) ≠ ∞),
      hv.eventually (by norm_num : (2 : WithTop ℕ∞) ≠ ∞)] with z hz hz'
    exact d4_sub (hz.differentiableAt (by norm_num)) (hz'.differentiableAt (by norm_num)) j
  ext i j
  change d4 (d4 (u - v) j) i p = d4 (d4 u j) i p - d4 (d4 v j) i p
  have h := congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 i)) (he j).fderiv_eq
  exact h.trans (d4_sub (d4_smoothAt hu j) (d4_smoothAt hv j) i)

theorem wavePrincipalPart_sub {u v : Function4} {p : Four} (B D : Tensor)
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    wavePrincipalPart B (u - v) p = wavePrincipalPart B u p - wavePrincipalPart D v p +
      contract (D - B) (secondDerivative v p) := by
  rw [wavePrincipalPart, secondDerivative_sub hu hv]
  simp only [wavePrincipalPart, contract, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
  ring

def harmonicMetricSource (c : Constants) (g : Metric4) (φ : Function4)
    (i j : Index) (p : Four) : ℝ :=
  2 * harmonicRicciRemainder (g p)⁻¹ (fun k => matrixD g k p) i j -
    c.gamma * (d4 φ i p * d4 φ j p)

/-- The difference of the two genuine equations has the first metric's
principal part. All second derivatives on the right belong to the
second solution and are multiplied by the inverse-metric difference. -/
theorem harmonicEinstein_difference {c : Constants} {g k : Metric4} {φ ψ : Function4}
    {p : Four} (hg : ContDiffAt ℝ 2 g p) (hk : ContDiffAt ℝ 2 k p)
    (hφ : ContDiffAt ℝ 2 φ p) (hψ : ContDiffAt ℝ 2 ψ p)
    (hgEq : ∀ i j, metricWaveTerm g i j p = harmonicMetricSource c g φ i j p)
    (hkEq : ∀ i j, metricWaveTerm k i j p = harmonicMetricSource c k ψ i j p)
    (hφEq : wavePrincipalPart (g p)⁻¹ φ p = 0)
    (hψEq : wavePrincipalPart (k p)⁻¹ ψ p = 0) :
    (∀ i j, wavePrincipalPart (g p)⁻¹ ((fun z => g z i j) - (fun z => k z i j)) p =
      harmonicMetricSource c g φ i j p - harmonicMetricSource c k ψ i j p +
        contract ((k p)⁻¹ - (g p)⁻¹) (secondDerivative (fun z => k z i j) p)) ∧
    wavePrincipalPart (g p)⁻¹ (φ - ψ) p =
      contract ((k p)⁻¹ - (g p)⁻¹) (secondDerivative ψ p) := by
  constructor
  · intro i j
    rw [wavePrincipalPart_sub (g p)⁻¹ (k p)⁻¹ ((ADM.contDiffAt_metric_iff.mp hg) i j)
      ((ADM.contDiffAt_metric_iff.mp hk) i j)]
    change metricWaveTerm g i j p - metricWaveTerm k i j p + _ = _
    rw [hgEq, hkEq]
  · rw [wavePrincipalPart_sub (g p)⁻¹ (k p)⁻¹ hφ hψ, hφEq, hψEq, sub_zero, zero_add]

end QG.Scalar.Geometry.Gauge
