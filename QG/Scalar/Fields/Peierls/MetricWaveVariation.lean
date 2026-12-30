import QG.Scalar.Fields.Peierls.ScalarWaveVariation
import QG.Scalar.Fields.Reconstruction.MetricJetRead

/-! Coordinate Ricci variation and the principal part of the coupled metric equation. -/

noncomputable section

open Filter Matrix
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry.Gauge

private abbrev MetricC2At (g : Metric4) (p : Four) : Prop :=
  ∀ i j, ContDiffAt ℝ 2 (fun q => g q i j) p

private theorem c2_differentiable {g : Metric4} {p : Four} (hg : MetricC2At g p) (i j : Index) :
    DifferentiableAt ℝ (fun q => g q i j) p := (hg i j).differentiableAt two_ne_zero

private theorem affineMetric_c2At {g m : Metric4} {p : Four}
    (hg : MetricC2At g p) (hm : MetricC2At m p) (t : ℝ) :
    MetricC2At (affineMetric g m t) p :=
  fun i j => (hg i j).add (contDiffAt_const.mul (hm i j))

private def metricSecond (g : Metric4) (p : Four) (k l a b : Index) : ℝ :=
  d4 (d4 (fun q => g q a b) l) k p

private def connectionNumeratorSecond (g : Metric4) (p : Four) (k b i j : Index) : ℝ :=
  metricSecond g p k i b j + metricSecond g p k j b i - metricSecond g p k b i j

private def inverseDerivative (g : Metric4) (p : Four) (k : Index) : Tensor :=
  -raise (g p) (matrixD g k p)

private def inverseDerivativeVariation (g m : Metric4) (p : Four) (k : Index) : Tensor :=
  let H := (g p)⁻¹
  let V := -raise (g p) (m p)
  Neg.neg ((V * matrixD g k p + H * matrixD m k p) * H + H * matrixD g k p * V)

private def coordinateConnectionDerivative (g : Metric4) (p : Four) (k a i j : Index) : ℝ :=
  (∑ b, ((inverseDerivative g p k) a b * connectionNumerator g p b i j +
    (g p)⁻¹ a b * connectionNumeratorSecond g p k b i j)) / 2

def connectionDerivativeVariationLower (g m : Metric4) (p : Four) (k a i j : Index) : ℝ :=
  (∑ b, (inverseDerivativeVariation g m p k a b * connectionNumerator g p b i j +
    inverseDerivative g p k a b * connectionNumerator m p b i j +
    (-raise (g p) (m p)) a b * connectionNumeratorSecond g p k b i j)) / 2

private def connectionDerivativeVariation (g m : Metric4) (p : Four)
    (k a i j : Index) : ℝ :=
  connectionDerivativeVariationLower g m p k a i j +
    (∑ b, (g p)⁻¹ a b * connectionNumeratorSecond m p k b i j) / 2

private theorem tensorDeriv_mul {A B : ℝ → Tensor} {D E : Tensor}
    (hA : ∀ a b, HasDerivAt (fun t => A t a b) (D a b) 0)
    (hB : ∀ a b, HasDerivAt (fun t => B t a b) (E a b) 0) (a b : Index) :
    HasDerivAt (fun t => (A t * B t) a b) ((D * B 0 + A 0 * E) a b) 0 := by
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib, Pi.mul_apply] using
    HasDerivAt.fun_sum fun j _ => (hA a j).mul (hB j b)

private theorem hasDerivAt_matrixD_affine {g m : Metric4} {p : Four}
    (hg : MetricC2At g p) (hm : MetricC2At m p) (k a b : Index) :
    HasDerivAt (fun t => matrixD (affineMetric g m t) k p a b) (matrixD m k p a b) 0 := by
  change HasDerivAt (fun t => d4 (affineScalar (fun q => g q a b) (fun q => m q a b) t) k p)
    (d4 (fun q => m q a b) k p) 0
  simp only [d4_affine (c2_differentiable hg a b) (c2_differentiable hm a b)]
  exact hasDerivAt_affine_value ..

private theorem hasDerivAt_metricSecond_affine {g m : Metric4} {p : Four}
    (hg : MetricC2At g p) (hm : MetricC2At m p) (k l a b : Index) :
    HasDerivAt (fun t => metricSecond (affineMetric g m t) p k l a b)
      (metricSecond m p k l a b) 0 := by
  change HasDerivAt
    (fun t => d4 (d4 (affineScalar (fun q => g q a b) (fun q => m q a b) t) l) k p)
    (d4 (d4 (fun q => m q a b) l) k p) 0
  simp only [d4_d4_affine (hg a b) (hm a b)]
  exact hasDerivAt_affine_value ..

private theorem hasDerivAt_connectionNumerator_affine {g m : Metric4} {p : Four}
    (hg : MetricC2At g p) (hm : MetricC2At m p) (b i j : Index) :
    HasDerivAt (fun t => connectionNumerator (affineMetric g m t) p b i j)
      (connectionNumerator m p b i j) 0 :=
  ((hasDerivAt_matrixD_affine hg hm i b j).add (hasDerivAt_matrixD_affine hg hm j b i)).sub
    (hasDerivAt_matrixD_affine hg hm b i j)

private theorem hasDerivAt_connectionNumeratorSecond_affine {g m : Metric4} {p : Four}
    (hg : MetricC2At g p) (hm : MetricC2At m p) (k b i j : Index) :
    HasDerivAt (fun t => connectionNumeratorSecond (affineMetric g m t) p k b i j)
      (connectionNumeratorSecond m p k b i j) 0 :=
  ((hasDerivAt_metricSecond_affine hg hm k i b j).add (hasDerivAt_metricSecond_affine hg hm k j b i)).sub
    (hasDerivAt_metricSecond_affine hg hm k b i j)

private theorem hasDerivAt_inverseDerivative_affine {g m : Metric4} {p : Four}
    (hg : MetricC2At g p) (hm : MetricC2At m p) (hd : IsUnit (g p).det) (k a b : Index) :
    HasDerivAt (fun t => inverseDerivative (affineMetric g m t) p k a b)
      (inverseDerivativeVariation g m p k a b) 0 := by
  have hInv (a b : Index) :
      HasDerivAt (fun t => (affineMetric g m t p)⁻¹ a b) ((-raise (g p) (m p)) a b) 0 :=
    hasDerivAt_inverseMetric_entry (g p) (m p) hd a b
  have h := (tensorDeriv_mul (tensorDeriv_mul hInv (hasDerivAt_matrixD_affine hg hm k)) hInv a b).neg
  convert h using 1
  · rfl
  · simp only [affineMetric_zero, inverseDerivativeVariation, raise, Matrix.neg_apply]

private theorem hasDerivAt_connectionDerivative_affine {g m : Metric4} {p : Four}
    (hg : MetricC2At g p) (hm : MetricC2At m p) (hd : IsUnit (g p).det)
    (k a i j : Index) :
    HasDerivAt (fun t => coordinateConnectionDerivative (affineMetric g m t) p k a i j)
      (connectionDerivativeVariation g m p k a i j) 0 := by
  have hInv (b : Index) :
      HasDerivAt (fun t => (affineMetric g m t p)⁻¹ a b) ((-raise (g p) (m p)) a b) 0 :=
    hasDerivAt_inverseMetric_entry (g p) (m p) hd a b
  have h := (HasDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) =>
    ((hasDerivAt_inverseDerivative_affine hg hm hd k a b).mul
      (hasDerivAt_connectionNumerator_affine hg hm b i j)).add
      ((hInv b).mul (hasDerivAt_connectionNumeratorSecond_affine hg hm k b i j))).div_const 2
  convert h using 1
  · rfl
  · simp only [connectionDerivativeVariation, connectionDerivativeVariationLower, affineMetric_zero,
      ← add_assoc, Finset.sum_add_distrib, add_div]

def ricciVariationQuadratic (g m : Metric4) (p : Four) (a i j : Index) : ℝ :=
  ∑ k, ((connectionVariation g m p a a k * connection g p k j i +
      connection g p a a k * connectionVariation g m p k j i) -
    (connectionVariation g m p a j k * connection g p k a i +
      connection g p a j k * connectionVariation g m p k a i))

def ricciVariation (g m : Metric4) (p : Four) : Tensor :=
  Matrix.of fun i j => ∑ a, ((connectionDerivativeVariation g m p a a j i -
    connectionDerivativeVariation g m p j a a i) + ricciVariationQuadratic g m p a i j)

/-- First variation of the canonical coordinate Ricci tensor along an affine metric family. -/
theorem hasDerivAt_ricci_affine {g m : Metric4} {p : Four}
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun q => g q i j) p)
    (hm : ∀ i j, ContDiffAt ℝ 2 (fun q => m q i j) p)
    (hd : IsUnit (g p).det) (i j : Index) :
    HasDerivAt (fun t => ricci (affineMetric g m t) p i j) (ricciVariation g m p i j) 0 := by
  let G := affineMetric g m
  have hΓ (a i j : Index) :=
    hasDerivAt_connection_affine (c2_differentiable hg) (c2_differentiable hm) hd a i j
  have hD (k a i j : Index) := hasDerivAt_connectionDerivative_affine hg hm hd k a i j
  have hquadratic (a : Index) :
      HasDerivAt
        (fun t => ∑ k, (connection (G t) p a a k * connection (G t) p k j i -
          connection (G t) p a j k * connection (G t) p k a i))
        (ricciVariationQuadratic g m p a i j) 0 := by
    simpa only [Pi.mul_apply, Pi.sub_apply, affineMetric_zero, ricciVariationQuadratic] using
      HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) =>
        ((hΓ a a k).mul (hΓ k j i)).sub ((hΓ a j k).mul (hΓ k a i))
  have hjet :
      HasDerivAt (fun t => ∑ a, jetRiemann (metricJetAt (G t) p) a i a j)
        (ricciVariation g m p i j) 0 := by
    exact HasDerivAt.fun_sum fun a _ =>
      ((hD a a j i).sub (hD j a a i)).add (hquadratic a)
  refine hjet.congr_of_eventuallyEq ?_
  have hcont : Continuous (fun t : ℝ => g p + t • m p) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hd0 : (g p + (0 : ℝ) • m p).det ≠ 0 := by simpa only [zero_smul, add_zero] using hd.ne_zero
  filter_upwards [hcont.matrix_det.continuousAt.eventually_ne hd0] with t ht
  change (∑ a, riemann (G t) p a i a j) = ∑ a, jetRiemann (metricJetAt (G t) p) a i a j
  exact Finset.sum_congr rfl fun a _ => (jetRiemann_eq (affineMetric_c2At hg hm t) ht a i a j).symm

/-- The rough wave principal part, acting on each coordinate component separately. -/
def metricWavePrincipal (g m : Metric4) (p : Four) (i j : Index) : ℝ :=
  ∑ a, ∑ b, (g p)⁻¹ a b * metricSecond m p a b i j

private def gaugeDerivativePrincipal (g m : Metric4) (p : Four) (k i : Index) : ℝ :=
  (∑ a, ∑ b, (g p)⁻¹ a b * metricSecond m p k a b i) -
    (∑ a, ∑ b, (g p)⁻¹ a b * metricSecond m p k i a b) / 2

def ricciVariationLower (g m : Metric4) (p : Four) (i j : Index) : ℝ :=
  ∑ a, ((connectionDerivativeVariationLower g m p a a j i -
    connectionDerivativeVariationLower g m p j a a i) + ricciVariationQuadratic g m p a i j)

private theorem metricSecond_comm {m : Metric4} {p : Four} (hm : MetricC2At m p)
    (k l a b : Index) : metricSecond m p k l a b = metricSecond m p l k a b := by
  have hd := ((hm a b).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hs := (hm a b).isSymmSndFDerivAt (by simp)
  unfold metricSecond d4
  simp [fderiv_clm_apply hd (differentiableAt_const _)]
  exact hs (unit4 k) (unit4 l)

private theorem metricSecond_symm {m : Metric4} {p : Four} (hm : ∀ᶠ q in 𝓝 p, (m q).IsSymm)
    (k l a b : Index) : metricSecond m p k l a b = metricSecond m p k l b a := by
  have he : d4 (fun q => m q a b) l =ᶠ[𝓝 p] d4 (fun q => m q b a) l := by
    filter_upwards [hm.eventually_nhds] with q hq
    have h : (fun z => m z a b) =ᶠ[𝓝 q] fun z => m z b a := hq.mono fun _ h => h.apply b a
    exact congrArg (fun F : Four →L[ℝ] ℝ => F (unit4 l)) (h.fderiv_eq (𝕜 := ℝ))
  exact congrArg (fun F : Four →L[ℝ] ℝ => F (unit4 k)) (he.fderiv_eq (𝕜 := ℝ))

private theorem ricciVariation_split {g m : Metric4} {p : Four}
    (hg : (g p).IsSymm) (hm : MetricC2At m p) (hms : ∀ᶠ q in 𝓝 p, (m q).IsSymm)
    (i j : Index) :
    ricciVariation g m p i j =
      (-metricWavePrincipal g m p i j +
        gaugeDerivativePrincipal g m p i j + gaugeDerivativePrincipal g m p j i) / 2 +
      ricciVariationLower g m p i j := by
  have hs (k l c d : Index) : metricSecond m p k l c d = metricSecond m p k l d c :=
    metricSecond_symm hms k l c d
  have hc (a b : Index) :
      connectionNumeratorSecond m p a b j i - connectionNumeratorSecond m p j b a i =
        metricSecond m p i a b j + metricSecond m p j b a i -
          metricSecond m p a b i j - metricSecond m p j i b a := by
    unfold connectionNumeratorSecond
    rw [metricSecond_comm hm a j b i, metricSecond_comm hm a i b j, hs a b j i]
    ring
  have hswap :
      (∑ a, ∑ b, (g p)⁻¹ a b * metricSecond m p j b a i) =
        ∑ a, ∑ b, (g p)⁻¹ a b * metricSecond m p j a b i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hg.inv.apply a b]
  have htrace :
      (∑ a, ∑ b, (g p)⁻¹ a b * metricSecond m p j i b a) =
        ∑ a, ∑ b, (g p)⁻¹ a b * metricSecond m p i j a b := by
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [metricSecond_comm hm j i b a, hs i j b a]
  have hprincipal :
      (∑ a, ∑ b, (g p)⁻¹ a b *
        (connectionNumeratorSecond m p a b j i - connectionNumeratorSecond m p j b a i)) =
      -metricWavePrincipal g m p i j +
        gaugeDerivativePrincipal g m p i j + gaugeDerivativePrincipal g m p j i := by
    simp only [hc, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, hswap, htrace,
      metricWavePrincipal, gaugeDerivativePrincipal]
    simp_rw [metricSecond_comm hm j i]
    ring
  have hsplit :
      ricciVariation g m p i j =
        (∑ a, ∑ b, (g p)⁻¹ a b *
          (connectionNumeratorSecond m p a b j i - connectionNumeratorSecond m p j b a i)) / 2 +
        ricciVariationLower g m p i j := by
    simp only [ricciVariation, Matrix.of_apply, connectionDerivativeVariation, ricciVariationLower,
      mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, sub_div,
      ← Finset.sum_div]
    ring
  rw [hsplit, hprincipal]

private theorem d4_add' {f h : Function4} {p : Four}
    (hf : DifferentiableAt ℝ f p) (hh : DifferentiableAt ℝ h p) (k : Index) :
    d4 (fun q => f q + h q) k p = d4 f k p + d4 h k p := by
  unfold d4
  rw [fderiv_fun_add hf hh]
  rfl

private theorem d4_sub' {f h : Function4} {p : Four}
    (hf : DifferentiableAt ℝ f p) (hh : DifferentiableAt ℝ h p) (k : Index) :
    d4 (fun q => f q - h q) k p = d4 f k p - d4 h k p := by
  unfold d4
  rw [fderiv_fun_sub hf hh]
  rfl

private theorem d4_div' {f : Function4} {p : Four}
    (hf : DifferentiableAt ℝ f p) (s : ℝ) (k : Index) :
    d4 (fun q => f q / s) k p = d4 f k p / s := by
  unfold d4
  simp only [div_eq_mul_inv, fderiv_mul_const hf, _root_.smul_apply, smul_eq_mul]
  exact mul_comm _ _

private theorem d4_neg' {f : Function4} {p : Four} (k : Index) :
    d4 (fun q => -f q) k p = -d4 f k p := by
  unfold d4
  rw [fderiv_fun_neg]
  rfl

private theorem differentiableAt_div_const' {f : Function4} {p : Four}
    (hf : DifferentiableAt ℝ f p) (s : ℝ) : DifferentiableAt ℝ (fun q => f q / s) p := by
  simpa only [div_eq_mul_inv] using hf.mul_const s⁻¹

private theorem differentiableAt_connection {g : Metric4} {p : Four} (hg : MetricC2At g p)
    (hd : IsUnit (g p).det) (a i j : Index) :
    DifferentiableAt ℝ (fun q => connection g q a i j) p := by
  simp only [connection_eq_sum]
  have hnum (b : Index) : DifferentiableAt ℝ (fun q => connectionNumerator g q b i j) p :=
    ((differentiableAt_d4 (hg b j) i).add (differentiableAt_d4 (hg b i) j)).sub
      (differentiableAt_d4 (hg i j) b)
  refine differentiableAt_div_const' ?_ 2
  exact DifferentiableAt.fun_sum fun b _ => (inv_differentiableAt (c2_differentiable hg)
    hd.ne_zero a b).mul (hnum b)

private def gaugeConnectionCorrection (g m : Metric4) (p : Four) (i a b : Index) : ℝ :=
  -(∑ c, (connection g p c i a * m p c b + m p a c * connection g p c i b))

private theorem gaugeConnectionCorrection_eq (g m : Metric4) (p : Four) (i a b : Index) :
    covariantMetricVariation g m p i a b =
      matrixD m i p a b + gaugeConnectionCorrection g m p i a b := by
  simp only [covariantMetricVariation, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    gamma_apply, gaugeConnectionCorrection, Finset.sum_add_distrib]
  ring

private def gaugeConnectionCorrectionDerivative (g m : Metric4) (p : Four)
    (k i a b : Index) : ℝ :=
  -(∑ c, ((d4 (fun q => connection g q c i a) k p * m p c b +
      connection g p c i a * matrixD m k p c b) +
    (matrixD m k p a c * connection g p c i b + m p a c * d4 (fun q => connection g q c i b) k p)))

private theorem differentiableAt_gaugeConnectionCorrection {g m : Metric4} {p : Four}
    (hg : MetricC2At g p) (hm : MetricC2At m p) (hd : IsUnit (g p).det) (i a b : Index) :
    DifferentiableAt ℝ (fun q => gaugeConnectionCorrection g m q i a b) p := by
  unfold gaugeConnectionCorrection
  exact (DifferentiableAt.fun_sum fun c _ =>
    ((differentiableAt_connection hg hd c i a).mul (c2_differentiable hm c b)).add
      ((c2_differentiable hm a c).mul (differentiableAt_connection hg hd c i b))).neg

private theorem d4_gaugeConnectionCorrection {g m : Metric4} {p : Four}
    (hg : MetricC2At g p) (hm : MetricC2At m p) (hd : IsUnit (g p).det) (k i a b : Index) :
    d4 (fun q => gaugeConnectionCorrection g m q i a b) k p =
      gaugeConnectionCorrectionDerivative g m p k i a b := by
  unfold gaugeConnectionCorrection gaugeConnectionCorrectionDerivative
  have hf (c : Index) :
      DifferentiableAt ℝ (fun q => connection g q c i a * m q c b) p :=
    (differentiableAt_connection hg hd c i a).mul (c2_differentiable hm c b)
  have hh (c : Index) :
      DifferentiableAt ℝ (fun q => m q a c * connection g q c i b) p :=
    (c2_differentiable hm a c).mul (differentiableAt_connection hg hd c i b)
  rw [d4_neg']
  have hsum (c : Index) : DifferentiableAt ℝ
      (fun q => connection g q c i a * m q c b + m q a c * connection g q c i b) p :=
    (hf c).add (hh c)
  rw [d4_sum _ (fun c _ => hsum c)]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  rw [d4_add' (hf c) (hh c),
    d4_mul (differentiableAt_connection hg hd c i a) (c2_differentiable hm c b),
    d4_mul (c2_differentiable hm a c) (differentiableAt_connection hg hd c i b)]
  rfl

private def gaugeSummand (g m : Metric4) (p : Four) (a b i : Index) : ℝ :=
  (matrixD m a p b i + gaugeConnectionCorrection g m p a b i) -
    (matrixD m i p a b + gaugeConnectionCorrection g m p i a b) / 2

private theorem differentiableAt_gaugeSummand {g m : Metric4} {p : Four}
    (hg : MetricC2At g p) (hm : MetricC2At m p) (hd : IsUnit (g p).det) (a b i : Index) :
    DifferentiableAt ℝ (fun q => gaugeSummand g m q a b i) p := by
  exact ((differentiableAt_d4 (hm b i) a).add
    (differentiableAt_gaugeConnectionCorrection hg hm hd a b i)).sub
      (differentiableAt_div_const' ((differentiableAt_d4 (hm a b) i).add
        (differentiableAt_gaugeConnectionCorrection hg hm hd i a b)) 2)

private theorem d4_gaugeSummand {g m : Metric4} {p : Four}
    (hg : MetricC2At g p) (hm : MetricC2At m p) (hd : IsUnit (g p).det) (k a b i : Index) :
    d4 (fun q => gaugeSummand g m q a b i) k p =
      metricSecond m p k a b i - metricSecond m p k i a b / 2 +
        (gaugeConnectionCorrectionDerivative g m p k a b i -
          gaugeConnectionCorrectionDerivative g m p k i a b / 2) := by
  have h (a b i : Index) : DifferentiableAt ℝ (fun q => matrixD m a q b i) p :=
    differentiableAt_d4 (hm b i) a
  have hΓ := differentiableAt_gaugeConnectionCorrection hg hm hd
  have hpart (a b i : Index) :
      DifferentiableAt ℝ (fun q => matrixD m a q b i + gaugeConnectionCorrection g m q a b i) p :=
    (h a b i).add (hΓ a b i)
  unfold gaugeSummand
  rw [d4_sub' (hpart a b i) (differentiableAt_div_const' (hpart i a b) 2),
    d4_div' (hpart i a b),
    d4_add' (h a b i) (hΓ a b i), d4_add' (h i a b) (hΓ i a b),
    d4_gaugeConnectionCorrection hg hm hd, d4_gaugeConnectionCorrection hg hm hd]
  simp only [matrixD_apply, metricSecond]
  ring

/-- The lowered gauge covector. -/
def loweredWaveGauge (γ : ℝ) (g m : Metric4) (φ ψ : Function4) (p : Four) : Form4 :=
  g p *ᵥ scalarWaveGauge γ g m φ ψ p

/-- The derivative of the lowered gauge covector using the background connection. -/
def waveGaugeCovariantDerivative (γ : ℝ) (g m : Metric4) (φ ψ : Function4)
    (p : Four) (k i : Index) : ℝ :=
  d4 (fun q => loweredWaveGauge γ g m φ ψ q i) k p -
    ∑ a, connection g p a k i * loweredWaveGauge γ g m φ ψ p a

def waveGaugeDerivativeLower (γ : ℝ) (g m : Metric4) (φ ψ : Function4)
    (p : Four) (k i : Index) : ℝ :=
  (∑ a, ∑ b, (inverseDerivative g p k a b * gaugeSummand g m p a b i +
    (g p)⁻¹ a b * (gaugeConnectionCorrectionDerivative g m p k a b i -
      gaugeConnectionCorrectionDerivative g m p k i a b / 2))) -
      γ * ψ p * d4 (d4 φ i) k p -
      ∑ a, connection g p a k i * loweredWaveGauge γ g m φ ψ p a

private theorem waveGaugeCovariantDerivative_split {g m : Metric4} {φ ψ : Function4} {p : Four}
    (hg : MetricC2At g p) (hm : MetricC2At m p) (hd : IsUnit (g p).det)
    (hgs : ∀ᶠ q in 𝓝 p, (g q).IsSymm) (hms : ∀ᶠ q in 𝓝 p, (m q).IsSymm)
    (hφ : ContDiffAt ℝ 2 φ p) (hψ : DifferentiableAt ℝ ψ p) (γ : ℝ) (k i : Index) :
    waveGaugeCovariantDerivative γ g m φ ψ p k i =
      gaugeDerivativePrincipal g m p k i - γ * d4 ψ k p * d4 φ i p +
        waveGaugeDerivativeLower γ g m φ ψ p k i := by
  let A (q : Four) := ∑ a, ∑ b, (g q)⁻¹ a b * gaugeSummand g m q a b i
  let B (q : Four) := γ * ψ q * d4 φ i q
  have hdet := (det_differentiableAt (c2_differentiable hg)).continuousAt.eventually_ne hd.ne_zero
  have he : (fun q => loweredWaveGauge γ g m φ ψ q i) =ᶠ[𝓝 p] fun q => A q - B q := by
    filter_upwards [hdet, hgs.eventually_nhds, hms.eventually_nhds] with q hq hdg hdm
    rw [loweredWaveGauge, lowered_scalarWaveGauge γ φ ψ hdg hdm (isUnit_iff_ne_zero.mpr hq)]
    simp only [A, B, gaugeSummand, gaugeConnectionCorrection_eq, mul_sub, mul_div_assoc,
      Finset.sum_sub_distrib, Finset.sum_div]
  have hB : DifferentiableAt ℝ B p := (hψ.const_mul γ).mul (differentiableAt_d4 hφ i)
  have hterm (a b : Index) : DifferentiableAt ℝ (fun q => (g q)⁻¹ a b * gaugeSummand g m q a b i) p :=
    (inv_differentiableAt (c2_differentiable hg) hd.ne_zero a b).mul
      (differentiableAt_gaugeSummand hg hm hd a b i)
  have hA : DifferentiableAt ℝ A p := DifferentiableAt.fun_sum fun a _ =>
    DifferentiableAt.fun_sum fun b _ => hterm a b
  have hdiff : d4 (fun q => loweredWaveGauge γ g m φ ψ q i) k p = d4 A k p - d4 B k p := by
    exact (congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 k)) (he.fderiv_eq (𝕜 := ℝ))).trans
      (d4_sub' hA hB k)
  have hgrad : d4 B k p = γ * d4 ψ k p * d4 φ i p + γ * ψ p * d4 (d4 φ i) k p := by
    change d4 (fun q => (fun z => γ * ψ z) q * d4 φ i q) k p = _
    rw [d4_mul (hψ.const_mul γ) (differentiableAt_d4 hφ i)]
    have hγ : d4 (fun q => γ * ψ q) k p = γ * d4 ψ k p := by
      unfold d4
      rw [fderiv_const_mul hψ]
      rfl
    rw [hγ]
  have hsum : d4 A k p =
      ∑ a, ∑ b, (inverseDerivative g p k a b * gaugeSummand g m p a b i +
        (g p)⁻¹ a b * (metricSecond m p k a b i - metricSecond m p k i a b / 2 +
          (gaugeConnectionCorrectionDerivative g m p k a b i -
            gaugeConnectionCorrectionDerivative g m p k i a b / 2))) := by
    unfold A
    rw [d4_sum _ (fun a _ => DifferentiableAt.fun_sum fun b _ => hterm a b)]
    apply Finset.sum_congr rfl
    intro a _
    rw [d4_sum _ (fun b _ => hterm a b)]
    apply Finset.sum_congr rfl
    intro b _
    rw [d4_mul (inv_differentiableAt (c2_differentiable hg) hd.ne_zero a b)
      (differentiableAt_gaugeSummand hg hm hd a b i), d4_gaugeSummand hg hm hd]
    have hginv := congrArg (fun M : Tensor => M a b)
      (d4Matrix_inv (c2_differentiable hg) hd.ne_zero k)
    exact congrArg (fun r : ℝ => r * gaugeSummand g m p a b i + _) hginv
  rw [waveGaugeCovariantDerivative, hdiff, hgrad, hsum]
  simp only [waveGaugeDerivativeLower, gaugeDerivativePrincipal, mul_add, mul_sub,
    ← mul_div_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
  ring

/-- Linearization of the Ricci equation after the matter gradient has been moved to the left. -/
def metricScalarRicciVariation (γ : ℝ) (g m : Metric4) (φ ψ : Function4)
    (p : Four) (i j : Index) : ℝ :=
  ricciVariation g m p i j - γ / 2 *
    (d4 ψ i p * d4 φ j p + d4 φ i p * d4 ψ j p)

theorem hasDerivAt_metricScalarRicci_affine {g m : Metric4} {φ ψ : Function4} {p : Four}
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun q => g q i j) p)
    (hm : ∀ i j, ContDiffAt ℝ 2 (fun q => m q i j) p)
    (hd : IsUnit (g p).det) (hφ : DifferentiableAt ℝ φ p) (hψ : DifferentiableAt ℝ ψ p)
    (γ : ℝ) (i j : Index) :
    HasDerivAt (fun t => ricci (affineMetric g m t) p i j -
      γ / 2 * (d4 (affineScalar φ ψ t) i p * d4 (affineScalar φ ψ t) j p))
      (metricScalarRicciVariation γ g m φ ψ p i j) 0 := by
  have hscalar (k : Index) : HasDerivAt (fun t => d4 (affineScalar φ ψ t) k p) (d4 ψ k p) 0 := by
    simp only [d4_affine hφ hψ]
    exact hasDerivAt_affine_value ..
  have h := (hasDerivAt_ricci_affine hg hm hd i j).sub (((hscalar i).mul (hscalar j)).const_mul (γ / 2))
  convert h using 1
  simp only [metricScalarRicciVariation, affineScalar_zero]

/-- The reduced metric equation has a diagonal second-order part.
The remaining metric and scalar variations enter through first or zeroth order terms. -/
theorem metricScalarRicciVariation_sub_gauge {g m : Metric4} {φ ψ : Function4} {p : Four}
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun q => g q i j) p)
    (hm : ∀ i j, ContDiffAt ℝ 2 (fun q => m q i j) p)
    (hd : IsUnit (g p).det) (hgs : ∀ᶠ q in 𝓝 p, (g q).IsSymm) (hms : ∀ᶠ q in 𝓝 p, (m q).IsSymm)
    (hφ : ContDiffAt ℝ 2 φ p) (hψ : DifferentiableAt ℝ ψ p) (γ : ℝ) (i j : Index) :
    metricScalarRicciVariation γ g m φ ψ p i j -
      (waveGaugeCovariantDerivative γ g m φ ψ p i j +
        waveGaugeCovariantDerivative γ g m φ ψ p j i) / 2 =
      -metricWavePrincipal g m p i j / 2 + ricciVariationLower g m p i j -
        (waveGaugeDerivativeLower γ g m φ ψ p i j +
          waveGaugeDerivativeLower γ g m φ ψ p j i) / 2 := by
  rw [metricScalarRicciVariation, ricciVariation_split hgs.self_of_nhds hm hms,
    waveGaugeCovariantDerivative_split hg hm hd hgs hms hφ hψ,
    waveGaugeCovariantDerivative_split hg hm hd hgs hms hφ hψ]
  ring

end QG.Scalar.Fields
