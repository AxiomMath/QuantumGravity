import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxHarmonicReducedField
import QG.Scalar.Geometry.Spacetime.ADMDerivatives
import Mathlib.Analysis.Analytic.Constructions

/-! The finite analytic coefficients of the reduced Einstein–scalar system. -/

noncomputable section
open QG.ScalarModel Matrix Filter
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- The component list for the covariant metric perturbation and scalar. -/
abbrev ReducedComponent := (Index × Index) ⊕ Unit

/-- A spacetime derivative of each component, with index zero denoting time. -/
abbrev ReducedRate := Index × ReducedComponent

/-- The actual covariant metric after adding the flat background. -/
def reducedMetric (z : ReducedComponent → ℝ) : Tensor :=
  assemble (1 : Mat3) 1 0 + Matrix.of (fun i j => z (.inl (i, j)))

def reducedInverse (z : ReducedComponent → ℝ) : Tensor :=
  (reducedMetric z)⁻¹

private theorem analyticAt_det_entries {M : (ReducedComponent → ℝ) → Tensor}
    (hM : ∀ i j, AnalyticAt ℝ (fun z => M z i j) 0) :
    AnalyticAt ℝ (fun z => (M z).det) 0 := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul
    (Finset.analyticAt_fun_prod _ fun i _ => hM (σ i) i)

private theorem reducedMetric_zero : reducedMetric 0 = assemble (1 : Mat3) 1 0 := by
  ext i j
  simp [reducedMetric]

private theorem reducedMetric_zero_diagonal :
    reducedMetric 0 = Matrix.diagonal (Fin.cases (-1 : ℝ) (fun _ => 1)) := by
  rw [reducedMetric_zero]
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [assemble, Matrix.diagonal_apply, Matrix.one_apply, Ne.symm (Fin.succ_ne_zero _)]

theorem analyticAt_reducedInverse (i j : Index) :
    AnalyticAt ℝ (fun z => reducedInverse z i j) 0 := by
  have hEntry (l : ReducedComponent) : AnalyticAt ℝ (fun z : ReducedComponent → ℝ => z l) 0 :=
    (ContinuousLinearMap.proj l : (ReducedComponent → ℝ) →L[ℝ] ℝ).analyticAt _
  have hM (a b : Index) : AnalyticAt ℝ (fun z => reducedMetric z a b) 0 :=
    analyticAt_const.fun_add (hEntry (.inl (a, b)))
  have hdet : (reducedMetric 0).det ≠ 0 := by
    rw [reducedMetric_zero_diagonal, Matrix.det_diagonal, Fin.prod_univ_succ]
    simp
  simp only [reducedInverse, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  apply ((analyticAt_det_entries hM).inv hdet).fun_mul
  apply analyticAt_det_entries
  intro a b
  by_cases ha : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact analyticAt_const
  · simpa only [Matrix.updateRow_ne ha] using hM a b

theorem reducedInverse_zero :
    reducedInverse 0 = Matrix.diagonal (Fin.cases (-1 : ℝ) (fun _ => 1)) := by
  rw [reducedInverse, reducedMetric_zero_diagonal]
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  induction i using Fin.cases <;> simp

private theorem reducedInverse_time_ne : reducedInverse 0 0 0 ≠ 0 := by
  rw [reducedInverse_zero]
  simp

theorem eventually_nearFlat_timeCoefficient :
    ∀ᶠ w in 𝓝 (0 : ReducedComponent → ℝ), reducedInverse w 0 0 < 0 := by
  have hn : reducedInverse 0 0 0 < 0 := by rw [reducedInverse_zero]; simp
  exact (analyticAt_reducedInverse 0 0).continuousAt.eventually (gt_mem_nhds hn)

/-- The principal coefficients after division by the time coefficient.
The time column acts on the spatial derivatives of the velocity. -/
def reducedPrincipal (z : ReducedComponent → ℝ) (a : Axis) (b : Index) : ℝ :=
  let B := reducedInverse z
  (Fin.cases (-(B a.succ 0 + B 0 a.succ)) (fun j => -B a.succ j.succ) b) / B 0 0

theorem analyticAt_reducedPrincipal (a : Axis) (b : Index) :
    AnalyticAt ℝ (fun z => reducedPrincipal z a b) 0 := by
  induction b using Fin.cases with
  | zero =>
    exact (((analyticAt_reducedInverse a.succ 0).fun_add (analyticAt_reducedInverse 0 a.succ)).fun_neg).fun_div
      (analyticAt_reducedInverse 0 0) reducedInverse_time_ne
  | succ j =>
    exact (analyticAt_reducedInverse a.succ j.succ).fun_neg.fun_div
      (analyticAt_reducedInverse 0 0) reducedInverse_time_ne

theorem reducedPrincipal_zero (a : Axis) (b : Index) :
    reducedPrincipal 0 a b = if b = a.succ then 1 else 0 := by
  unfold reducedPrincipal
  rw [reducedInverse_zero]
  induction b using Fin.cases with
  | zero => simp [Ne.symm (Fin.succ_ne_zero _)]
  | succ b => by_cases h : a = b <;> simp [Matrix.diagonal_apply, h, eq_comm]

private def connectionRate (B : Tensor) (U : Index → Tensor) (a i j : Index) : ℝ :=
  (∑ b, B a b * (U i b j + U j b i - U b i j)) / 2

private def inverseRate (B : Tensor) (U : Index → Tensor) (k : Index) : Tensor :=
  -(B * U k * B)

private def connectionRateProduct (B : Tensor) (U V : Index → Tensor) (k a i j : Index) : ℝ :=
  connectionRate (inverseRate B U k) V a i j

private def traceRateProduct (B : Tensor) (U V : Index → Tensor) (k i : Index) : ℝ :=
  ∑ a, ∑ b, inverseRate B U k a b * (V a b i - V i a b / 2)

private def ricciRateProduct (B : Tensor) (U V : Index → Tensor) (i j : Index) : ℝ :=
  (∑ a, ((connectionRateProduct B U V a a j i - connectionRateProduct B U V j a a i) +
    ∑ k, (connectionRate B U a a k * connectionRate B V k j i -
      connectionRate B U a j k * connectionRate B V k a i))) -
    (traceRateProduct B U V i j + traceRateProduct B U V j i) / 2

private theorem ricciRateProduct_diag (B : Tensor) (U : Index → Tensor) (i j : Index) :
    ricciRateProduct B U U i j = Gauge.harmonicRicciRemainder B U i j := rfl

private def metricJet (w : ReducedRate → ℝ) (a : Index) : Tensor :=
  Matrix.of fun i j => w (a, .inl (i, j))

private def scalarJet (w : ReducedRate → ℝ) (a : Index) : ℝ :=
  w (a, .inr ())

private def reducedRateProduct (c : Constants) (B : Tensor) (j : ReducedComponent)
    (w v : ReducedRate → ℝ) : ℝ :=
  j.elim
    (fun ij => (2 * ricciRateProduct B (metricJet w) (metricJet v) ij.1 ij.2 -
      c.gamma * (scalarJet w ij.1 * scalarJet v ij.2)) / B 0 0)
    (fun _ => 0)

private abbrev RateForm := (ReducedRate → ℝ) →ₗ[ℝ] ℝ

private def metricForm (a b d : Index) : RateForm := LinearMap.proj (a, .inl (b, d))

private def connectionNumeratorForm (b i j : Index) : RateForm :=
  metricForm i b j + metricForm j b i - metricForm b i j

private def connectionForm (B : Tensor) (a i j : Index) : RateForm :=
  (2 : ℝ)⁻¹ • ∑ b, B a b • connectionNumeratorForm b i j

private theorem connectionForm_apply (B : Tensor) (a i j : Index) (w : ReducedRate → ℝ) :
    connectionForm B a i j w = connectionRate B (metricJet w) a i j := by
  simp [connectionForm, connectionNumeratorForm, metricForm, connectionRate, metricJet,
    LinearMap.sum_apply, div_eq_mul_inv, mul_comm]

private def inverseForm (B : Tensor) (k a b : Index) : RateForm :=
  -∑ l, ∑ q, (B a q * B l b) • metricForm k q l

private theorem inverseForm_apply (B : Tensor) (k a b : Index) (w : ReducedRate → ℝ) :
    inverseForm B k a b w = inverseRate B (metricJet w) k a b := by
  simp only [inverseForm, inverseRate, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, metricForm, LinearMap.proj_apply, Matrix.neg_apply, Matrix.mul_apply,
    metricJet, Matrix.of_apply, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun q _ => by ring

private def formProduct (f g : RateForm) :
    (ReducedRate → ℝ) →ₗ[ℝ] (ReducedRate → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun w v => f w * g v)
    (fun w u v => by rw [map_add, add_mul])
    (fun a w v => by rw [map_smul]; simp [mul_assoc])
    (fun w u v => by rw [map_add, mul_add])
    (fun a w v => by rw [map_smul]; simp [mul_left_comm])

private theorem formProduct_apply (f g : RateForm) (w v : ReducedRate → ℝ) :
    formProduct f g w v = f w * g v := rfl

private def connectionBilinear (B : Tensor) (k a i j : Index) :
    (ReducedRate → ℝ) →ₗ[ℝ] (ReducedRate → ℝ) →ₗ[ℝ] ℝ :=
  (2 : ℝ)⁻¹ • ∑ b, formProduct (inverseForm B k a b) (connectionNumeratorForm b i j)

private theorem connectionBilinear_apply (B : Tensor) (k a i j : Index) (w v : ReducedRate → ℝ) :
    connectionBilinear B k a i j w v = connectionRateProduct B (metricJet w) (metricJet v) k a i j := by
  simp [connectionBilinear, connectionRateProduct, connectionRate, formProduct_apply, inverseForm_apply,
    connectionNumeratorForm, metricForm, metricJet, LinearMap.sum_apply, div_eq_mul_inv, mul_comm]

private def traceBilinear (B : Tensor) (k i : Index) :
    (ReducedRate → ℝ) →ₗ[ℝ] (ReducedRate → ℝ) →ₗ[ℝ] ℝ :=
  ∑ a, ∑ b, formProduct (inverseForm B k a b)
    (metricForm a b i - (2 : ℝ)⁻¹ • metricForm i a b)

private theorem traceBilinear_apply (B : Tensor) (k i : Index) (w v : ReducedRate → ℝ) :
    traceBilinear B k i w v = traceRateProduct B (metricJet w) (metricJet v) k i := by
  simp [traceBilinear, traceRateProduct, formProduct_apply, inverseForm_apply, metricForm,
    metricJet, LinearMap.sum_apply, div_eq_mul_inv, mul_comm]

private def ricciBilinear (B : Tensor) (i j : Index) :
    (ReducedRate → ℝ) →ₗ[ℝ] (ReducedRate → ℝ) →ₗ[ℝ] ℝ :=
  (∑ a, ((connectionBilinear B a a j i - connectionBilinear B j a a i) +
    ∑ k, (formProduct (connectionForm B a a k) (connectionForm B k j i) -
      formProduct (connectionForm B a j k) (connectionForm B k a i)))) -
    (2 : ℝ)⁻¹ • (traceBilinear B i j + traceBilinear B j i)

private theorem ricciBilinear_apply (B : Tensor) (i j : Index) (w v : ReducedRate → ℝ) :
    ricciBilinear B i j w v = ricciRateProduct B (metricJet w) (metricJet v) i j := by
  simp [ricciBilinear, ricciRateProduct, connectionBilinear_apply, traceBilinear_apply,
    formProduct_apply, connectionForm_apply, LinearMap.sum_apply, div_eq_mul_inv, mul_comm]
  ring

private def reducedRateBilinear (c : Constants) (B : Tensor) (j : ReducedComponent) :
    (ReducedRate → ℝ) →ₗ[ℝ] (ReducedRate → ℝ) →ₗ[ℝ] ℝ :=
  j.elim (fun ij => (B 0 0)⁻¹ • ((2 : ℝ) • ricciBilinear B ij.1 ij.2 -
    c.gamma • formProduct (LinearMap.proj (ij.1, .inr ())) (LinearMap.proj (ij.2, .inr ())))) (fun _ => 0)

private theorem reducedRateBilinear_apply (c : Constants) (B : Tensor) (j : ReducedComponent)
    (w v : ReducedRate → ℝ) :
    reducedRateBilinear c B j w v = reducedRateProduct c B j w v := by
  cases j <;> simp [reducedRateBilinear, reducedRateProduct, ricciBilinear_apply, formProduct_apply,
    scalarJet, div_eq_mul_inv, mul_comm]

/-- Coefficient in the finite quadratic expansion of the divided lower order term. -/
def reducedQuadratic (c : Constants) (z : ReducedComponent → ℝ) (j : ReducedComponent)
    (i k : ReducedRate) : ℝ :=
  reducedRateProduct c (reducedInverse z) j (Pi.single i 1) (Pi.single k 1)

theorem analyticAt_reducedQuadratic (c : Constants) (j : ReducedComponent) (i k : ReducedRate) :
    AnalyticAt ℝ (fun z => reducedQuadratic c z j i k) 0 := by
  let U := metricJet (Pi.single i 1)
  let V := metricJet (Pi.single k 1)
  have hConnection (W : Index → Tensor) (a b d : Index) :
      AnalyticAt ℝ (fun z => connectionRate (reducedInverse z) W a b d) 0 :=
    (Finset.analyticAt_fun_sum _ fun l _ =>
      (analyticAt_reducedInverse a l).fun_mul analyticAt_const).fun_div analyticAt_const two_ne_zero
  have hInverse (a b d : Index) :
      AnalyticAt ℝ (fun z => inverseRate (reducedInverse z) U a b d) 0 := by
    simp only [inverseRate, Matrix.neg_apply, Matrix.mul_apply]
    exact (Finset.analyticAt_fun_sum _ fun l _ =>
      (Finset.analyticAt_fun_sum _ fun q _ =>
        (analyticAt_reducedInverse b q).fun_mul analyticAt_const).fun_mul
          (analyticAt_reducedInverse l d)).fun_neg
  have hProduct (a b d e : Index) :
      AnalyticAt ℝ (fun z => connectionRateProduct (reducedInverse z) U V a b d e) 0 := by
    exact (Finset.analyticAt_fun_sum _ fun l _ =>
      (hInverse a b l).fun_mul analyticAt_const).fun_div analyticAt_const two_ne_zero
  have hTrace (a b : Index) :
      AnalyticAt ℝ (fun z => traceRateProduct (reducedInverse z) U V a b) 0 :=
    Finset.analyticAt_fun_sum _ fun l _ => Finset.analyticAt_fun_sum _ fun q _ =>
      (hInverse a l q).fun_mul analyticAt_const
  have hRicci (a b : Index) :
      AnalyticAt ℝ (fun z => ricciRateProduct (reducedInverse z) U V a b) 0 :=
    (Finset.analyticAt_fun_sum _ fun l _ =>
      ((hProduct l l b a).fun_sub (hProduct b l l a)).fun_add
        (Finset.analyticAt_fun_sum _ fun q _ =>
          ((hConnection U l l q).fun_mul (hConnection V q b a)).fun_sub
            ((hConnection U l b q).fun_mul (hConnection V q l a)))).fun_sub
      (((hTrace a b).fun_add (hTrace b a)).fun_div analyticAt_const two_ne_zero)
  rcases j with ab | u
  · exact ((analyticAt_const.fun_mul (hRicci ab.1 ab.2)).fun_sub analyticAt_const).fun_div
      (analyticAt_reducedInverse 0 0) reducedInverse_time_ne
  · exact analyticAt_const

private theorem reducedRate_sum_single (v : ReducedRate → ℝ) :
    ∑ i, v i • Pi.single i (1 : ℝ) = v := by
  classical
  funext k
  rw [Finset.sum_apply]
  simp [Pi.single_apply, mul_ite]

theorem reducedQuadratic_sum (c : Constants) (z : ReducedComponent → ℝ) (j : ReducedComponent)
    (w : ReducedRate → ℝ) :
    (∑ i, ∑ k, reducedQuadratic c z j i k * (w i * w k)) =
      reducedRateProduct c (reducedInverse z) j w w := by
  let B := reducedRateBilinear c (reducedInverse z) j
  rw [← reducedRateBilinear_apply]
  change _ = B w w
  conv_rhs => rw [← reducedRate_sum_single w]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
    rw [show w k * (w i * B (Pi.single i 1) (Pi.single k 1)) =
        w i * (w k * B (Pi.single i 1) (Pi.single k 1)) by ring,
      show B (Pi.single i 1) (Pi.single k 1) = reducedQuadratic c z j i k from
      reducedRateBilinear_apply _ _ _ _ _]
    ring

/-- The acceleration computed from the actual rates and their spatial derivatives.
The supplied spatial jet has entry `m a b` for the derivative in direction
`a` of the rate in direction `b`. -/
def reducedAcceleration (c : Constants) (z : ReducedComponent → ℝ) (j : ReducedComponent)
    (w : ReducedRate → ℝ) (m : Axis → Index → ℝ) : ℝ :=
  (∑ a, ∑ b, reducedPrincipal z a b * m a b) +
    ∑ i, ∑ k, reducedQuadratic c z j i k * (w i * w k)


private theorem reducedWave_eq_iff (c : Constants) (z : ReducedComponent → ℝ)
    (j : ReducedComponent) (w : ReducedRate → ℝ) (D : Index → Index → ℝ)
    (hB : reducedInverse z 0 0 ≠ 0) (hD : ∀ a : Axis, D 0 a.succ = D a.succ 0) :
    (∑ a, ∑ b, reducedInverse z a b * D a b =
      reducedInverse z 0 0 * reducedRateProduct c (reducedInverse z) j w w) ↔
      D 0 0 = reducedAcceleration c z j w (fun a b => D a.succ b) := by
  let B := reducedInverse z
  let P := ∑ a, ∑ b, reducedPrincipal z a b * D a.succ b
  let T := ∑ a : Axis, ((B a.succ 0 + B 0 a.succ) * D a.succ 0 +
    ∑ b : Axis, B a.succ b.succ * D a.succ b.succ)
  have hterm (v x : ℝ) : (-v / B 0 0 * x) * B 0 0 = -(v * x) := by
    field_simp [show B 0 0 ≠ 0 from hB]
  have hp : P * B 0 0 = -T := by
    unfold P T
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_mul, Fin.sum_univ_succ]
    simp only [reducedPrincipal, Fin.cases_zero, Fin.cases_succ]
    change ((-(B a.succ 0 + B 0 a.succ) / B 0 0 * D a.succ 0) * B 0 0 +
      ∑ b : Axis, (-B a.succ b.succ / B 0 0 * D a.succ b.succ) * B 0 0) = _
    simp only [hterm]
    rw [Finset.sum_neg_distrib, neg_add]
  have hsplit : (∑ a, ∑ b, B a b * D a b) = B 0 0 * D 0 0 + T := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun b => B 0 b * D 0 b)]
    have he (a : Axis) : (∑ b, B a.succ b * D a.succ b) =
        B a.succ 0 * D a.succ 0 + ∑ b : Axis, B a.succ b.succ * D a.succ b.succ :=
      Fin.sum_univ_succ _
    simp only [he, hD, T, add_mul, Finset.sum_add_distrib]
    ring
  change (∑ a, ∑ b, B a b * D a b = _) ↔ _
  rw [hsplit]
  simp only [reducedAcceleration, reducedQuadratic_sum]
  let R := reducedRateProduct c B j w w
  change (B 0 0 * D 0 0 + T = B 0 0 * R) ↔ D 0 0 = P + R
  have hp' : B 0 0 * P = -T := by rw [mul_comm]; exact hp
  constructor
  · intro h
    apply mul_left_cancel₀ hB
    change B 0 0 * D 0 0 = B 0 0 * (P + R)
    rw [mul_add, hp']
    linarith only [h]
  · intro h
    have he := congrArg (fun x : ℝ => B 0 0 * x) h
    change B 0 0 * D 0 0 = B 0 0 * (P + R) at he
    rw [mul_add, hp'] at he
    linarith only [he]

private def reducedField (g : Metric4) (φ : Function4) (j : ReducedComponent) : Function4 :=
  j.elim (fun ij p => g p ij.1 ij.2) (fun _ => φ)

/-- The analytic velocity equation is equivalent to the original reduced
system on the same metric and scalar. Gradient compatibility of the
spatial rates uses symmetry of the second differential. -/
theorem reducedEinsteinScalar_iff_acceleration (c : Constants) (z : ReducedComponent → ℝ)
    (g : Metric4) (φ : Function4) (p : Four) (hz : reducedMetric z = g p)
    (hB : (g p)⁻¹ 0 0 ≠ 0) (hg : ContDiffAt ℝ 2 g p) (hφ : ContDiffAt ℝ 2 φ p) :
    Gauge.ReducedEinsteinScalar c g φ p ↔
      ∀ j : ReducedComponent,
        d4 (d4 (reducedField g φ j) 0) 0 p =
          reducedAcceleration c z j
            (fun k => d4 (reducedField g φ k.2) k.1 p)
            (fun a b => d4 (d4 (reducedField g φ j) b) a.succ p) := by
  let w : ReducedRate → ℝ := fun k => d4 (reducedField g φ k.2) k.1 p
  let D (j : ReducedComponent) (a b : Index) := d4 (d4 (reducedField g φ j) b) a p
  have hInv : reducedInverse z = (g p)⁻¹ := congrArg (fun M : Tensor => M⁻¹) hz
  have hJet : metricJet w = fun a => Gauge.matrixD g a p := by
    funext a
    ext i j
    rfl
  have hScalar (a : Index) : scalarJet w a = d4 φ a p := rfl
  have hs (j : ReducedComponent) : ContDiffAt ℝ 2 (reducedField g φ j) p := by
    cases j with
    | inl ij => exact ADM.contDiffAt_metric_iff.mp hg ij.1 ij.2
    | inr u => exact hφ
  have hEquiv (j : ReducedComponent) :=
    reducedWave_eq_iff c z j w (D j) (by simpa only [hInv] using hB)
      (fun a => ADM.d4_comm_at (hs j) a.succ 0)
  have hm (i j : Index) : (Gauge.metricWaveTerm g i j p =
      2 * Gauge.harmonicRicciRemainder (g p)⁻¹ (fun k => Gauge.matrixD g k p) i j -
        c.gamma * (d4 φ i p * d4 φ j p)) ↔
      D (.inl (i, j)) 0 0 = reducedAcceleration c z (.inl (i, j)) w
        (fun a b => D (.inl (i, j)) a.succ b) := by
    have he := hEquiv (.inl (i, j))
    simp only [reducedRateProduct, Sum.elim_inl, hJet, hScalar, hInv, ricciRateProduct_diag] at he
    rw [mul_div_cancel₀ _ hB] at he
    simpa only [Gauge.metricWaveTerm, D, reducedField, Sum.elim_inl] using he
  have hS (u : Unit) : (∑ a, ∑ b, (g p)⁻¹ a b * d4 (d4 φ b) a p = 0) ↔
      D (.inr u) 0 0 = reducedAcceleration c z (.inr u) w (fun a b => D (.inr u) a.succ b) := by
    simpa only [reducedRateProduct, Sum.elim_inr, mul_zero, hInv, D, reducedField] using hEquiv (.inr u)
  constructor
  · intro h j
    cases j with
    | inl ij => exact (hm ij.1 ij.2).mp (h.1 ij.1 ij.2)
    | inr u => exact (hS u).mp h.2
  · intro h
    exact ⟨fun i j => (hm i j).mpr (h (.inl (i, j))), (hS ()).mpr (h (.inr ()))⟩

end QG.Scalar.Geometry.AuxiliaryPrice
