import QG.Scalar.Fields.Peierls.WaitGaugePropagation

/-! The homogeneous gauge wave for the actual Einstein–scalar wait. -/

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff traceAdjust)
open QG.Scalar.Geometry.Gauge (gamma gamma_apply matrixD_apply)

def waveGaugeColumns (γ : ℝ) (g m : Metric4) (φ ψ : Function4) (p : Four) : Tensor :=
  Matrix.of fun a _ => loweredWaveGauge γ g m φ ψ p a

theorem waveGaugeColumns_derivative (γ : ℝ) (g m : Metric4) (φ ψ : Function4)
    (p : Four) (i j l : Index) :
    covectorMatrixDerivative (gamma g) (waveGaugeColumns γ g m φ ψ) i p j l =
      waveGaugeCovariantDerivative γ g m φ ψ p i j := by
  simp only [covectorMatrixDerivative, waveGaugeColumns, waveGaugeCovariantDerivative,
    Matrix.sub_apply, matrixD_apply, Matrix.transpose_apply, Matrix.mul_apply, Matrix.of_apply,
    gamma_apply]

theorem waveGaugeColumns_contraction (γ : ℝ) {g : Metric4} (m : Metric4) (φ ψ : Function4)
    {p : Four} (hu : IsUnit (g p).det) (l : Index) :
    (∑ a, ∑ b, (g p)⁻¹ a b * waveGaugeColumns γ g m φ ψ p b l * d4 φ a p) =
      ∑ a, scalarWaveGauge γ g m φ ψ p a * d4 φ a p := by
  have h := Matrix.mulVec_mulVec (scalarWaveGauge γ g m φ ψ p) (g p)⁻¹ (g p)
  rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] at h
  exact Finset.sum_congr rfl fun a _ => by
    rw [← Finset.sum_mul]
    exact congrArg (fun Q : Form4 => Q a * d4 φ a p) h

theorem waveGaugeColumns_smooth {g m : Metric4} {φ ψ : Function4} {S : Set Four}
    (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hm : ∀ i j, ContDiffOn ℝ ∞ (fun q => m q i j) S)
    (hs : ∀ q ∈ S, (g q).IsSymm) (hms : ∀ q ∈ S, (m q).IsSymm)
    (hu : ∀ q ∈ S, IsUnit (g q).det)
    (hφ : ContDiffOn ℝ ∞ φ S) (hψ : ContDiffOn ℝ ∞ ψ S)
    {p : Four} (hp : p ∈ S) (γ : ℝ) :
    ContDiffAt ℝ 2 (waveGaugeColumns γ g m φ ψ) p := by
  have hd (q : Four) (hq : q ∈ S) := (hu q hq).ne_zero
  have hInv := inv_contDiffOn_entries hg hd
  have hΓ := contDiffOn_connection_entries hS hg hd
  have hD (k a b : Index) : ContDiffOn ℝ ∞ (fun q => covariantMetricVariation g m q k a b) S := by
    simp only [covariantMetricVariation, Matrix.sub_apply, matrixD_apply,
      Matrix.mul_apply, Matrix.transpose_apply, gamma_apply]
    exact ((contDiffOn_d4_of_isOpen hS (hm a b) k).sub
      (ContDiffOn.sum fun j _ => (hΓ j k a).mul (hm j b))).sub
        (ContDiffOn.sum fun j _ => (hm a j).mul (hΓ j k b))
  refine contDiffAt_metric_iff.mpr fun b l => ?_
  have hx := ((ContDiffOn.sum fun i (_ : i ∈ Finset.univ) =>
    ContDiffOn.sum fun j (_ : j ∈ Finset.univ) => (hInv i j).mul (hD i j b)).sub
      ((ContDiffOn.sum fun i (_ : i ∈ Finset.univ) =>
        ContDiffOn.sum fun j (_ : j ∈ Finset.univ) => (hInv i j).mul (hD b i j)).div_const 2)).sub
          (((contDiffOn_const (c := γ)).mul hψ).mul (contDiffOn_d4_of_isOpen hS hφ b))
  have hcol : ContDiffOn ℝ ∞ (fun q => waveGaugeColumns γ g m φ ψ q b l) S := hx.congr fun q hq =>
    lowered_scalarWaveGauge γ φ ψ
      (Filter.mem_of_superset (hS.mem_nhds hq) (fun r hr => hs r hr))
      (Filter.mem_of_superset (hS.mem_nhds hq) (fun r hr => hms r hr)) (hu q hq) b
  exact (hcol.contDiffAt (hS.mem_nhds hp)).of_le (by simp)

theorem wait_gaugeWave_of_reduced_germ {c : Constants} {x : Realized c} (e : Canonical.Background x)
    {d : History} {i : ℕ} (hd : Canonical.Regular e d) (hi : i < d.length)
    {m : Metric4} {ψ : Function4} {J : Source}
    (hm : ∀ a b, ContDiffOn ℝ ∞ (fun q => m q a b) (interior d i ×ˢ univ))
    (hms : ∀ q ∈ interior d i ×ˢ (univ : Set Space3), (m q).IsSymm)
    (hψ : ContDiffOn ℝ ∞ ψ (interior d i ×ˢ univ))
    (hJ : CompleteSource (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J)
    {p : Four} (hMetric : ∀ᶠ q in 𝓝 p,
      let g := Canonical.waitMetric e d i
      let φ := Canonical.waitScalar e d i
      ∀ a b, metricScalarRicciVariation c.gamma g m φ ψ q a b -
        (waveGaugeCovariantDerivative c.gamma g m φ ψ q a b +
          waveGaugeCovariantDerivative c.gamma g m φ ψ q b a) / 2 =
        -c.gamma * traceAdjust (g q) (loweredSourceTensor g J.1 q) a b)
    (hp : p.1 ∈ interior d i)
    (hScalar : let g := Canonical.waitMetric e d i
      let φ := Canonical.waitScalar e d i
      scalarWaveVariation g m φ ψ p + (∑ a, scalarWaveGauge c.gamma g m φ ψ p a * d4 φ a p) = J.2 p)
    (k l : Index) :
    let g := Canonical.waitMetric e d i
    let φ := Canonical.waitScalar e d i
    let U := waveGaugeColumns c.gamma g m φ ψ
    (∑ b, ∑ j, (g p)⁻¹ b j * covectorMatrixHessian (gamma g) U j b p k l) +
      (∑ a, (∑ b, (g p)⁻¹ a b * ricci g p b k) * U p a l) -
        c.gamma * (∑ a, scalarWaveGauge c.gamma g m φ ψ p a * d4 φ a p) * d4 φ k p = 0 := by
  intro g φ U
  let S := interior d i ×ˢ (univ : Set Space3)
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  have hpS : p ∈ S := ⟨hp, mem_univ _⟩
  obtain ⟨_, _, hreg⟩ := actualWait_metric_regularity (e := e) hd hi
  have hs (q : Four) (hq : q ∈ S) : (g q).IsSymm := (hreg q hq.1).1
  have hu (q : Four) (hq : q ∈ S) : IsUnit (g q).det :=
    isUnit_iff_ne_zero.mpr (hreg q hq.1).2.ne
  have hg (a b : Index) : ContDiffOn ℝ ∞ (fun q => g q a b) S :=
    waitWaveCoefficient_smooth e hd hi (.metric a b)
  have hφ : ContDiffOn ℝ ∞ φ S := waitWaveCoefficient_smooth e hd hi .scalar
  have hU : ContDiffAt ℝ 2 U p := waveGaugeColumns_smooth hS hg hm hs hms hu hφ hψ hpS c.gamma
  let T : Metric4 := fun q => Matrix.of (metricScalarRicciVariation c.gamma g m φ ψ q)
  have hW : tensorTraceDivergence g T p k =
      -c.gamma / 2 * scalarWaveVariation g m φ ψ p * d4 φ k p :=
    wait_linearized_bianchi e hd hi hm hms hψ hp k
  have hred : T =ᶠ[𝓝 p] fun q => symCovectorDerivative g U l q -
      c.gamma • traceAdjust (g q) (loweredSourceTensor g J.1 q) := by
    filter_upwards [hMetric] with q hq
    ext a b
    have h := hq a b
    change metricScalarRicciVariation c.gamma g m φ ψ q a b -
      (waveGaugeCovariantDerivative c.gamma g m φ ψ q a b +
        waveGaugeCovariantDerivative c.gamma g m φ ψ q b a) / 2 = _ at h
    simp only [T, symCovectorDerivative, U, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, waveGaugeColumns_derivative]
    linarith
  have hC : (∑ a, ∑ b, (g p)⁻¹ a b * U p b l * d4 φ a p) =
      ∑ a, scalarWaveGauge c.gamma g m φ ψ p a * d4 φ a p :=
    waveGaugeColumns_contraction c.gamma m φ ψ (hu p hpS) l
  have hScalar' : scalarWaveVariation g m φ ψ p +
      (∑ a, ∑ b, (g p)⁻¹ a b * U p b l * d4 φ a p) = J.2 p := by
    rw [hC]
    exact hScalar
  have hR := covectorGaugeWave_of_reduced hS hg hs hu hJ hpS hp hU c.gamma
    (scalarWaveVariation g m φ ψ p) k l hW hred hScalar'
  rwa [hC] at hR

theorem wait_gaugeWave_of_reduced {c : Constants} {x : Realized c} (e : Canonical.Background x)
    {d : History} {i : ℕ} (hd : Canonical.Regular e d) (hi : i < d.length)
    {m : Metric4} {ψ : Function4} {J : Source}
    (hm : ∀ a b, ContDiffOn ℝ ∞ (fun q => m q a b) (interior d i ×ˢ univ))
    (hms : ∀ q ∈ interior d i ×ˢ (univ : Set Space3), (m q).IsSymm)
    (hψ : ContDiffOn ℝ ∞ ψ (interior d i ×ˢ univ))
    (hJ : CompleteSource (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J)
    (hMetric : ∀ q ∈ interior d i ×ˢ (univ : Set Space3),
      let g := Canonical.waitMetric e d i
      let φ := Canonical.waitScalar e d i
      ∀ a b, metricScalarRicciVariation c.gamma g m φ ψ q a b -
        (waveGaugeCovariantDerivative c.gamma g m φ ψ q a b +
          waveGaugeCovariantDerivative c.gamma g m φ ψ q b a) / 2 =
        -c.gamma * traceAdjust (g q) (loweredSourceTensor g J.1 q) a b)
    {p : Four} (hp : p.1 ∈ interior d i)
    (hScalar : let g := Canonical.waitMetric e d i
      let φ := Canonical.waitScalar e d i
      scalarWaveVariation g m φ ψ p + (∑ a, scalarWaveGauge c.gamma g m φ ψ p a * d4 φ a p) = J.2 p)
    (k l : Index) :
    let g := Canonical.waitMetric e d i
    let φ := Canonical.waitScalar e d i
    let U := waveGaugeColumns c.gamma g m φ ψ
    (∑ b, ∑ j, (g p)⁻¹ b j * covectorMatrixHessian (gamma g) U j b p k l) +
      (∑ a, (∑ b, (g p)⁻¹ a b * ricci g p b k) * U p a l) -
        c.gamma * (∑ a, scalarWaveGauge c.gamma g m φ ψ p a * d4 φ a p) * d4 φ k p = 0 := by
  have hnear : ∀ᶠ q : Four in 𝓝 p, q ∈ interior d i ×ˢ (univ : Set Space3) :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩
  exact wait_gaugeWave_of_reduced_germ e hd hi hm hms hψ hJ
    (hnear.mono fun q hq => hMetric q hq) hp hScalar k l

end QG.Scalar.Fields
