import QG.Scalar.Fields.Peierls.WaitActualGaugeWave

/-! Scalar principal parts of the covector gauge equation. -/

noncomputable section

open Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff traceAdjust)
open QG.Scalar.Geometry.Gauge (gamma gamma_apply matrixD matrixD_apply matrixD_transpose)

/-- Terms with at most one coordinate derivative of the covector columns. -/
def covectorHessianLower (C : Index → Metric4) (U : Metric4) (i j : Index) (p : Four) : Tensor :=
  -((matrixD (C j) i p)ᵀ * U p) - (C j p)ᵀ * matrixD U i p -
    (C i p)ᵀ * (matrixD U j p - (C j p)ᵀ * U p) +
    ∑ a, C i p a j • ((C a p)ᵀ * U p)

theorem covectorMatrixHessian_split {C : Index → Metric4} {U : Metric4} {p : Four}
    (hC : ∀ i, ContDiffAt ℝ 1 (C i) p) (hU : ContDiffAt ℝ 2 U p) (i j : Index) :
    covectorMatrixHessian C U i j p =
      matrixD (matrixD U j) i p - (∑ a, C i p a j • matrixD U a p) +
        covectorHessianLower C U i j p := by
  have ht : ContDiffAt ℝ 1 (fun q => (C j q)ᵀ) p :=
    contDiffAt_metric_iff.mpr fun a b => contDiffAt_metric_iff.mp (hC j) b a
  have hU₁ : ContDiffAt ℝ 1 U p := hU.of_le (by norm_num)
  have hd : matrixD (covectorMatrixDerivative C U j) i p =
      matrixD (matrixD U j) i p -
        ((matrixD (C j) i p)ᵀ * U p + (C j p)ᵀ * matrixD U i p) := by
    unfold covectorMatrixDerivative
    rw [matrixD_sub_at (matrixD_smooth_at hU j) (ht.mul hU₁),
      matrixD_mul_at ht hU₁, matrixD_transpose]
  unfold covectorMatrixHessian
  change matrixD (covectorMatrixDerivative C U j) i p -
      (C i p)ᵀ * (matrixD U j p - (C j p)ᵀ * U p) -
      (∑ a, C i p a j • (matrixD U a p - (C a p)ᵀ * U p)) = _
  rw [hd]
  simp only [smul_sub, Finset.sum_sub_distrib, covectorHessianLower]
  abel

theorem covectorWave_split {g U : Metric4} {p : Four}
    (hC : ∀ i, ContDiffAt ℝ 1 (gamma g i) p) (hU : ContDiffAt ℝ 2 U p)
    (hgs : (g p).IsSymm) (k l : Index) :
    (∑ b, ∑ j, (g p)⁻¹ b j * covectorMatrixHessian (gamma g) U j b p k l) =
      box g (fun q => U q k l) p +
        ∑ b, ∑ j, (g p)⁻¹ b j * covectorHessianLower (gamma g) U j b p k l := by
  have hH (i j : Index) : covectorMatrixHessian (gamma g) U i j p k l =
      (d4 (d4 (fun q => U q k l) j) i p -
        ∑ a, connection g p a i j * d4 (fun q => U q k l) a p) +
      covectorHessianLower (gamma g) U i j p k l := by
    rw [covectorMatrixHessian_split hC hU i j]
    simp only [Matrix.add_apply, Matrix.sub_apply, matrixD_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, gamma_apply]
  simp only [hH, mul_add, Finset.sum_add_distrib]
  congr 1
  unfold box
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [hgs.inv.apply i j]

theorem wait_gaugeWave_split {c : Constants} {x : Realized c} (e : Canonical.Background x)
    {d : History} {i : ℕ} (hd : Canonical.Regular e d) (hi : i < d.length)
    {m : Metric4} {ψ : Function4}
    (hm : ∀ a b, ContDiffOn ℝ ∞ (fun q => m q a b) (interior d i ×ˢ univ))
    (hms : ∀ q ∈ interior d i ×ˢ (univ : Set Space3), (m q).IsSymm)
    (hψ : ContDiffOn ℝ ∞ ψ (interior d i ×ˢ univ))
    {p : Four} (hp : p.1 ∈ interior d i) (k l : Index) :
    let g := Canonical.waitMetric e d i
    let φ := Canonical.waitScalar e d i
    let U := waveGaugeColumns c.gamma g m φ ψ
    (∑ b, ∑ j, (g p)⁻¹ b j * covectorMatrixHessian (gamma g) U j b p k l) =
      box g (fun q => loweredWaveGauge c.gamma g m φ ψ q k) p +
        ∑ b, ∑ j, (g p)⁻¹ b j * covectorHessianLower (gamma g) U j b p k l := by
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
  obtain ⟨_, hΓ, _, _, _⟩ := open_metric_connection hS hg hs hu hpS
  exact covectorWave_split (fun j => (hΓ j).of_le (by norm_num)) hU (hs p hpS) k l

/-- A complete source gives a homogeneous gauge equation on the regular wait.
In coordinates each gauge component has the scalar wave principal part. -/
theorem wait_gaugeWave_coordinate_of_reduced_germ {c : Constants} {x : Realized c} (e : Canonical.Background x)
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
    box g (fun q => loweredWaveGauge c.gamma g m φ ψ q k) p +
      (∑ b, ∑ j, (g p)⁻¹ b j * covectorHessianLower (gamma g) U j b p k l) +
      (∑ a, (∑ b, (g p)⁻¹ a b * ricci g p b k) * U p a l) -
        c.gamma * (∑ a, scalarWaveGauge c.gamma g m φ ψ p a * d4 φ a p) * d4 φ k p = 0 := by
  have h := wait_gaugeWave_of_reduced_germ e hd hi hm hms hψ hJ hMetric hp hScalar k l
  have hs := wait_gaugeWave_split e hd hi hm hms hψ hp k l
  dsimp only at h hs ⊢
  rw [hs] at h
  exact h

theorem wait_gaugeWave_coordinate_of_reduced {c : Constants} {x : Realized c} (e : Canonical.Background x)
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
    box g (fun q => loweredWaveGauge c.gamma g m φ ψ q k) p +
      (∑ b, ∑ j, (g p)⁻¹ b j * covectorHessianLower (gamma g) U j b p k l) +
      (∑ a, (∑ b, (g p)⁻¹ a b * ricci g p b k) * U p a l) -
        c.gamma * (∑ a, scalarWaveGauge c.gamma g m φ ψ p a * d4 φ a p) * d4 φ k p = 0 := by
  have hnear : ∀ᶠ q : Four in 𝓝 p, q ∈ interior d i ×ˢ (univ : Set Space3) :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩
  exact wait_gaugeWave_coordinate_of_reduced_germ e hd hi hm hms hψ hJ
    (hnear.mono fun q hq => hMetric q hq) hp hScalar k l

end QG.Scalar.Fields
