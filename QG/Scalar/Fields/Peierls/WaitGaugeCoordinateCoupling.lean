import QG.Scalar.Fields.Peierls.WaitGaugeWavePrincipal

/-! Finite first-order coupling in the coordinate gauge wave equation. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry.Gauge (gamma gamma_apply matrixD matrixD_apply)
open QG.Scalar.Geometry.ADM (traceAdjust)

/-- The gauge covector and its four first coordinate derivatives. -/
abbrev GaugeCoordinateJet := (Index × Option Index) → ℝ

/-- The first coordinate jet of a covector on the wait. -/
def gaugeCoordinateJet (u : Index → Function4) (p : Four) : GaugeCoordinateJet
  | (a, none) => u a p
  | (a, some i) => d4 (u a) i p

private def coordinateHessianLowerLinear (C : Index → Metric4) (i j : Index) (p : Four)
    (k : Index) : GaugeCoordinateJet →ₗ[ℝ] ℝ :=
  let u (a : Index) : GaugeCoordinateJet →ₗ[ℝ] ℝ := LinearMap.proj (a, none)
  let du (d a : Index) : GaugeCoordinateJet →ₗ[ℝ] ℝ := LinearMap.proj (a, some d)
  Neg.neg (∑ a, matrixD (C j) i p a k • u a) -
    (∑ a, C j p a k • du i a) -
    (∑ a, C i p a k • (du j a - (∑ b, C j p b a • u b))) +
    (∑ a, C i p a j • (∑ b, C a p b k • u b))

/-- The linear lower-order force after moving all connection, curvature and
matter terms to the right of the scalar wave operator. -/
def gaugeCoordinateForce (γ : ℝ) (g : Metric4) (φ : Function4) (p : Four) (k : Index) :
    GaugeCoordinateJet →ₗ[ℝ] ℝ :=
  let u (a : Index) : GaugeCoordinateJet →ₗ[ℝ] ℝ := LinearMap.proj (a, none)
  Neg.neg (∑ b, ∑ j, (g p)⁻¹ b j • coordinateHessianLowerLinear (gamma g) j b p k) -
    (∑ a, (∑ b, (g p)⁻¹ a b * ricci g p b k) • u a) +
    γ • ((d4 φ k p) • (∑ a, ∑ b, ((g p)⁻¹ a b * d4 φ a p) • u b))

private theorem hessianLowerLinear_eq (C : Index → Metric4) (u : Index → Function4)
    (i j : Index) (p : Four) (k l : Index) :
    coordinateHessianLowerLinear C i j p k (gaugeCoordinateJet u p) =
      covectorHessianLower C (fun q => Matrix.of fun a _ => u a q) i j p k l := by
  simp only [coordinateHessianLowerLinear, covectorHessianLower, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, gaugeCoordinateJet, smul_eq_mul, Matrix.neg_apply, Matrix.sub_apply,
    Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    matrixD_apply, Matrix.sum_apply, Matrix.smul_apply]

private theorem gaugeForce_eval (γ : ℝ) {g : Metric4} (m : Metric4) (φ ψ : Function4)
    {p : Four} (hu : IsUnit (g p).det) (k l : Index) :
    let u (a : Index) (q : Four) := loweredWaveGauge γ g m φ ψ q a
    let U := waveGaugeColumns γ g m φ ψ
    gaugeCoordinateForce γ g φ p k (gaugeCoordinateJet u p) =
      -(∑ b, ∑ j, (g p)⁻¹ b j * covectorHessianLower (gamma g) U j b p k l) -
      (∑ a, (∑ b, (g p)⁻¹ a b * ricci g p b k) * U p a l) +
        γ * (∑ a, scalarWaveGauge γ g m φ ψ p a * d4 φ a p) * d4 φ k p := by
  intro u U
  have hφ := waveGaugeColumns_contraction γ m φ ψ hu l
  have hφ' : (∑ a, ∑ b, (g p)⁻¹ a b * d4 φ a p * u b p) =
      ∑ a, scalarWaveGauge γ g m φ ψ p a * d4 φ a p := by
    rw [← hφ]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      change (g p)⁻¹ a b * d4 φ a p * u b p = (g p)⁻¹ a b * u b p * d4 φ a p
      ring
  have hlow (i j : Index) := hessianLowerLinear_eq (gamma g) u i j p k l
  have hU : (fun q => Matrix.of fun a (_ : Index) => u a q) = U := rfl
  have hEntry (a : Index) : U p a l = u a p := rfl
  simp only [gaugeCoordinateForce, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul, hlow, hφ', gaugeCoordinateJet, hU, hEntry]
  ring

/-- Smoothness of each lowered gauge component in the actual spacetime coordinates. -/
theorem loweredWaveGauge_smooth_on {g m : Metric4} {φ ψ : Function4} {S : Set Four}
    (hS : IsOpen S) (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hm : ∀ i j, ContDiffOn ℝ ∞ (fun q => m q i j) S)
    (hs : ∀ q ∈ S, (g q).IsSymm) (hms : ∀ q ∈ S, (m q).IsSymm)
    (hu : ∀ q ∈ S, IsUnit (g q).det) (hφ : ContDiffOn ℝ ∞ φ S)
    (hψ : ContDiffOn ℝ ∞ ψ S) (γ : ℝ) (b : Index) :
    ContDiffOn ℝ ∞ (fun q => loweredWaveGauge γ g m φ ψ q b) S := by
  have hd (q : Four) (hq : q ∈ S) := (hu q hq).ne_zero
  have hInv := inv_contDiffOn_entries hg hd
  have hΓ := contDiffOn_connection_entries hS hg hd
  have hD (k a b : Index) : ContDiffOn ℝ ∞ (fun q => covariantMetricVariation g m q k a b) S := by
    simp only [covariantMetricVariation, Matrix.sub_apply, matrixD_apply,
      Matrix.mul_apply, Matrix.transpose_apply, gamma_apply]
    exact ((contDiffOn_d4_of_isOpen hS (hm a b) k).sub
      (ContDiffOn.sum fun j _ => (hΓ j k a).mul (hm j b))).sub
        (ContDiffOn.sum fun j _ => (hm a j).mul (hΓ j k b))
  have hx := ((ContDiffOn.sum fun i (_ : i ∈ Finset.univ) =>
    ContDiffOn.sum fun j (_ : j ∈ Finset.univ) => (hInv i j).mul (hD i j b)).sub
      ((ContDiffOn.sum fun i (_ : i ∈ Finset.univ) =>
        ContDiffOn.sum fun j (_ : j ∈ Finset.univ) => (hInv i j).mul (hD b i j)).div_const 2)).sub
          (((contDiffOn_const (c := γ)).mul hψ).mul (contDiffOn_d4_of_isOpen hS hφ b))
  exact hx.congr fun q hq => lowered_scalarWaveGauge γ φ ψ
    (Filter.mem_of_superset (hS.mem_nhds hq) (fun r hr => hs r hr))
    (Filter.mem_of_superset (hS.mem_nhds hq) (fun r hr => hms r hr)) (hu q hq) b

/-- The gauge covector equation has precisely the indicated homogeneous
linear first-order forcing, on either orientation of the actual wait. -/
theorem wait_gaugeWave_firstJet_of_reduced_germ {c : Constants} {x : Realized c} (e : Canonical.Background x)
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
    (k : Index) :
    let g := Canonical.waitMetric e d i
    let φ := Canonical.waitScalar e d i
    let u (a : Index) (q : Four) := loweredWaveGauge c.gamma g m φ ψ q a
    box g (u k) p = gaugeCoordinateForce c.gamma g φ p k (gaugeCoordinateJet u p) := by
  intro g φ u
  obtain ⟨_,_,hreg⟩ := actualWait_metric_regularity (e := e) hd hi
  have hu := isUnit_iff_ne_zero.mpr (hreg p hp).2.ne
  have hEq := wait_gaugeWave_coordinate_of_reduced_germ e hd hi hm hms hψ hJ hMetric hp hScalar k 0
  rw [gaugeForce_eval c.gamma m φ ψ hu k 0]
  linarith

theorem wait_gaugeWave_firstJet_of_reduced {c : Constants} {x : Realized c} (e : Canonical.Background x)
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
    (k : Index) :
    let g := Canonical.waitMetric e d i
    let φ := Canonical.waitScalar e d i
    let u (a : Index) (q : Four) := loweredWaveGauge c.gamma g m φ ψ q a
    box g (u k) p = gaugeCoordinateForce c.gamma g φ p k (gaugeCoordinateJet u p) := by
  have hnear : ∀ᶠ q : Four in 𝓝 p, q ∈ interior d i ×ˢ (univ : Set Space3) :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩
  exact wait_gaugeWave_firstJet_of_reduced_germ e hd hi hm hms hψ hJ
    (hnear.mono fun q hq => hMetric q hq) hp hScalar k

/-- Smooth gauge coefficients act smoothly on a smooth coordinate-jet family. -/
theorem gaugeCoordinateForce_smooth {g : Metric4} {φ : Function4} {S : Set Four}
    (hS : IsOpen S) (hg : ∀ i j, ContDiffOn ℝ ∞ (fun p => g p i j) S)
    (hφ : ContDiffOn ℝ ∞ φ S) (hdet : ∀ p ∈ S, (g p).det ≠ 0)
    (γ : ℝ) {z : Four → GaugeCoordinateJet}
    (hz : ∀ a, ContDiffOn ℝ ∞ (fun p => z p a) S) (k : Index) :
    ContDiffOn ℝ ∞ (fun p => gaugeCoordinateForce γ g φ p k (z p)) S := by
  have hInv := inv_contDiffOn_entries hg hdet
  have hΓ := contDiffOn_connection_entries hS hg hdet
  have hRic := contDiffOn_ricci_entries hS hg hdet
  have hD (i j a b : Index) : ContDiffOn ℝ ∞ (fun p => matrixD (gamma g j) i p a b) S := by
    simp only [matrixD_apply, gamma_apply]
    exact contDiffOn_d4_of_isOpen hS (hΓ a j b) i
  have hP (a : Index) : ContDiffOn ℝ ∞ (d4 φ a) S := contDiffOn_d4_of_isOpen hS hφ a
  have hLower (i j : Index) :
      ContDiffOn ℝ ∞ (fun p => coordinateHessianLowerLinear (gamma g) i j p k (z p)) S := by
    simp only [coordinateHessianLowerLinear, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul, gamma_apply]
    exact (((ContDiffOn.sum fun a _ => (hD i j a k).mul (hz (a,none))).neg.sub
      (ContDiffOn.sum fun a _ => (hΓ a j k).mul (hz (a,some i)))).sub
      (ContDiffOn.sum fun a _ => (hΓ a i k).mul ((hz (a,some j)).sub
        (ContDiffOn.sum fun b _ => (hΓ b j a).mul (hz (b,none)))))).add
      (ContDiffOn.sum fun a _ => (hΓ a i j).mul
        (ContDiffOn.sum fun b _ => (hΓ b a k).mul (hz (b,none))))
  simp only [gaugeCoordinateForce, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  exact ((ContDiffOn.sum fun b _ => ContDiffOn.sum fun j _ => (hInv b j).mul (hLower j b)).neg.sub
    (ContDiffOn.sum fun a _ => (ContDiffOn.sum fun b _ => (hInv a b).mul (hRic b k)).mul (hz (a,none)))).add
    (contDiffOn_const.mul ((hP k).mul (ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
      ((hInv a b).mul (hP a)).mul (hz (b,none)))))

end QG.Scalar.Fields
