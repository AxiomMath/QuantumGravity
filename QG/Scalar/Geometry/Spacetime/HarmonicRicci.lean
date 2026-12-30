import QG.Scalar.Geometry.Spacetime.GaugeCalculus
import QG.Scalar.Geometry.Spacetime.MetricDifferential
import Mathlib.Analysis.Calculus.MeanValue

/-! The second derivative terms in Ricci curvature in spacetime wave coordinates. -/

noncomputable section
open Filter QG.ScalarModel Matrix
open scoped Topology NNReal ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.Gauge

set_option synthInstance.maxSize 2048

private abbrev SecondJet := Index → Index → Index → Index → ℝ

private def traceJet (B : Tensor) (D : SecondJet) (i j : Index) : ℝ :=
  ∑ a, ∑ b, B a b * (D i a b j - D i j a b / 2)

private def waveJet (B : Tensor) (D : SecondJet) (i j : Index) : ℝ :=
  ∑ a, ∑ b, B a b * D a b i j

private theorem ricciPrincipal_eq (B : Tensor) (D : SecondJet)
    (hB : B.IsSymm) (hc : ∀ a b i j, D a b i j = D b a i j)
    (hs : ∀ a b i j, D a b i j = D a b j i) (i j : Index) :
    (∑ a, ∑ b, B a b * ((D a j b i + D a i b j - D a b j i) -
      (D j a b i + D j i b a - D j b a i))) =
      traceJet B D i j + traceJet B D j i - waveJet B D i j := by
  have hswap : (∑ a, ∑ b, B a b * D j b a i) = ∑ a, ∑ b, B a b * D j a b i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hB.apply a b]
  simp only [traceJet, waveJet, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hswap]
  have h₁ (a b : Index) : D a j b i = D j a b i := hc a j b i
  have h₂ (a b : Index) : D a i b j = D i a b j := hc a i b j
  have h₃ (a b : Index) : D a b j i = D a b i j := hs a b j i
  have h₄ (a b : Index) : D j i b a = D i j a b := (hs j i b a).trans (hc j i a b)
  have htrace : (∑ a, ∑ b, B a b * D i j b a) = ∑ a, ∑ b, B a b * D i j a b := by
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hs i j b a]
  simp only [h₁, h₂, h₃, h₄, ← mul_div_assoc, ← Finset.sum_div, htrace]
  ring

/-- The lower-index contracted harmonic gauge source. -/
def harmonicSource (g : Metric4) (i : Index) (x : Four) : ℝ :=
  ∑ a, ∑ b, (g x)⁻¹ a b * (d4 (fun p => g p b i) a x - d4 (fun p => g p a b) i x / 2)

/-- The reduced second-order operator on a metric component. -/
def metricWaveTerm (g : Metric4) (i j : Index) (x : Four) : ℝ :=
  ∑ a, ∑ b, (g x)⁻¹ a b * d4 (d4 (fun p => g p i j) b) a x

private def firstJet (g : Metric4) (x : Four) : Index → Tensor :=
  fun a => matrixD g a x

private def secondJet (g : Metric4) (x : Four) : SecondJet :=
  fun a b => matrixD (matrixD g b) a x

private def connectionNumerator (U : Index → Tensor) (b i j : Index) : ℝ :=
  U i b j + U j b i - U b i j

private def inverseJet (B : Tensor) (U : Index → Tensor) (k : Index) : Tensor :=
  -(B * U k * B)

private def connectionProduct (B : Tensor) (U : Index → Tensor) (a i j : Index) : ℝ :=
  (∑ b, B a b * connectionNumerator U b i j) / 2

private def connectionRemainder (B : Tensor) (U : Index → Tensor)
    (k a i j : Index) : ℝ :=
  (∑ b, inverseJet B U k a b * connectionNumerator U b i j) / 2

private def traceRemainder (B : Tensor) (U : Index → Tensor) (k i : Index) : ℝ :=
  ∑ a, ∑ b, inverseJet B U k a b * (U a b i - U i a b / 2)

/-- The lower-order part of Ricci in harmonic coordinates. -/
def harmonicRicciRemainder (B : Tensor) (U : Index → Tensor) (i j : Index) : ℝ :=
  (∑ a, ((connectionRemainder B U a a j i - connectionRemainder B U j a a i) +
    ∑ k, (connectionProduct B U a a k * connectionProduct B U k j i -
      connectionProduct B U a j k * connectionProduct B U k a i))) -
    (traceRemainder B U i j + traceRemainder B U j i) / 2

private theorem d4_inverseEntry {g : Metric4} {x : Four}
    (hg : DifferentiableAt ℝ g x) (hn : IsUnit (g x).det) (k a b : Index) :
    d4 (fun p => (g p)⁻¹ a b) k x = inverseJet (g x)⁻¹ (firstJet g x) k a b :=
  congrArg (fun B : Tensor => B a b) (ADM.matrixD_inv hg hn k)

private theorem derivativeEntry {g : Metric4} {x : Four}
    (hg : ContDiffAt ℝ 2 g x) (k a b : Index) :
    DifferentiableAt ℝ (d4 (fun p => g p a b) k) x := by
  have he := ADM.contDiffAt_metric_iff.mp hg a b
  exact ((he.fderiv_right (m := 1) (by norm_num)).clm_apply
    contDiffAt_const).differentiableAt one_ne_zero

private theorem d4_connection_eq {g : Metric4} {x : Four}
    (hg : ContDiffAt ℝ 2 g x) (hn : IsUnit (g x).det) (k a i j : Index) :
    d4 (fun p => connection g p a i j) k x =
      connectionRemainder (g x)⁻¹ (firstJet g x) k a i j +
      (∑ b, (g x)⁻¹ a b *
        (secondJet g x k i b j + secondJet g x k j b i - secondJet g x k b i j)) / 2 := by
  have hd := hg.differentiableAt two_ne_zero
  have hinv (b : Index) : DifferentiableAt ℝ (fun p => (g p)⁻¹ a b) x :=
    ((LinearMap.toContinuousLinearMap
      ({ toFun := fun M : Tensor => M a b
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : Tensor →ₗ[ℝ] ℝ)).differentiableAt).comp x
      (ADM.matrix_inv_differentiableAt hd hn)
  have hD := derivativeEntry hg
  let f (b : Index) (p : Four) :=
    d4 (fun w => g w b j) i p + d4 (fun w => g w b i) j p - d4 (fun w => g w i j) b p
  have hf (b : Index) : DifferentiableAt ℝ (f b) x :=
    ((hD i b j).add (hD j b i)).sub (hD b i j)
  have hf' (b : Index) : d4 (f b) k x =
      secondJet g x k i b j + secondJet g x k j b i - secondJet g x k b i j := by
    have h := (((hD i b j).hasFDerivAt.add (hD j b i).hasFDerivAt).sub
      (hD b i j).hasFDerivAt).fderiv
    exact congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 k)) h
  have hSum : DifferentiableAt ℝ (fun p => ∑ b, (g p)⁻¹ a b * f b p) x :=
    by
    let A (b : Index) : Four → ℝ := fun p => (g p)⁻¹ a b * f b p
    have hA : (∑ b, A b) = fun p => ∑ b, (g p)⁻¹ a b * f b p := by
      funext p
      exact Finset.sum_apply p Finset.univ A
    rw [← hA]
    exact DifferentiableAt.sum fun b _ => (hinv b).mul (hf b)
  change d4 (fun p => (∑ b, (g p)⁻¹ a b * f b p) / 2) k x = _
  rw [show d4 (fun p => (∑ b, (g p)⁻¹ a b * f b p) / 2) k x =
      d4 (fun p => ∑ b, (g p)⁻¹ a b * f b p) k x / 2 by
    simp only [div_eq_mul_inv]
    rw [d4_mul hSum (differentiableAt_const _)]
    simp [d4]]
  rw [d4_sum (f := fun b p => (g p)⁻¹ a b * f b p) Finset.univ
    (fun b _ => (hinv b).mul (hf b))]
  simp_rw [d4_mul (hinv _) (hf _) k, d4_inverseEntry hd hn, hf']
  rw [Finset.sum_add_distrib, add_div]
  rfl

private theorem d4_harmonicSource_eq {g : Metric4} {x : Four}
    (hg : ContDiffAt ℝ 2 g x) (hn : IsUnit (g x).det) (k i : Index) :
    d4 (harmonicSource g i) k x =
      traceRemainder (g x)⁻¹ (firstJet g x) k i + traceJet (g x)⁻¹ (secondJet g x) k i := by
  have hd := hg.differentiableAt two_ne_zero
  have hi (a b : Index) : DifferentiableAt ℝ (fun p => (g p)⁻¹ a b) x :=
    ((LinearMap.toContinuousLinearMap
      ({ toFun := fun M : Tensor => M a b
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : Tensor →ₗ[ℝ] ℝ)).differentiableAt).comp x
      (ADM.matrix_inv_differentiableAt hd hn)
  have hD := derivativeEntry hg
  let f (a b : Index) (p : Four) :=
    d4 (fun w => g w b i) a p - d4 (fun w => g w a b) i p / 2
  have hV (a b : Index) := (hD a b i).hasFDerivAt.sub
    ((hD i a b).hasFDerivAt.mul_const ((2 : ℝ)⁻¹))
  have he (a b : Index) : f a b = d4 (fun p => g p b i) a -
      (fun p => d4 (fun w => g w a b) i p * (2 : ℝ)⁻¹) :=
    by funext p; simp only [f, Pi.sub_apply, div_eq_mul_inv]
  have hf (a b : Index) : DifferentiableAt ℝ (f a b) x :=
    (he a b).symm ▸ (hV a b).differentiableAt
  have hf' (a b : Index) : d4 (f a b) k x =
      secondJet g x k a b i - secondJet g x k i a b / 2 := by
    have h := (hV a b).fderiv
    rw [← he a b] at h
    change (fderiv ℝ (f a b) x) (unit4 k) =
      (fderiv ℝ (d4 (fun p => g p b i) a) x) (unit4 k) -
        (fderiv ℝ (d4 (fun p => g p a b) i) x) (unit4 k) / 2
    simpa only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 k)) h
  change d4 (fun p => ∑ a, ∑ b, (g p)⁻¹ a b * f a b p) k x = _
  have hsum (a : Index) : DifferentiableAt ℝ (fun p => ∑ b, (g p)⁻¹ a b * f a b p) x := by
    let A (b : Index) : Four → ℝ := fun p => (g p)⁻¹ a b * f a b p
    have hA : (∑ b, A b) = fun p => ∑ b, (g p)⁻¹ a b * f a b p :=
      funext fun p => Finset.sum_apply p Finset.univ A
    rw [← hA]
    exact DifferentiableAt.sum fun b _ => (hi a b).mul (hf a b)
  rw [d4_sum (f := fun a p => ∑ b, (g p)⁻¹ a b * f a b p) Finset.univ (fun a _ => hsum a)]
  have hInner (a : Index) := d4_sum (f := fun b p => (g p)⁻¹ a b * f a b p)
    Finset.univ (fun b _ => (hi a b).mul (hf a b)) k
  simp_rw [hInner, d4_mul (hi _ _) (hf _ _) k, d4_inverseEntry hd hn, hf', Finset.sum_add_distrib]
  rfl

/-- Ricci is the diagonal wave operator plus the differentiated harmonic
source and a term depending only on the inverse metric and the first jet of the metric. -/
theorem ricci_harmonic_reduction {g : Metric4} {x : Four}
    (hg : ContDiffAt ℝ 2 g x) (hn : IsUnit (g x).det)
    (hs : ∀ᶠ p in 𝓝 x, (g p).IsSymm) (i j : Index) :
    ricci g x i j =
      (d4 (harmonicSource g j) i x + d4 (harmonicSource g i) j x -
        metricWaveTerm g i j x) / 2 +
      harmonicRicciRemainder (g x)⁻¹ (fun k => matrixD g k x) i j := by
  let B := (g x)⁻¹
  let D := secondJet g x
  have hc (a b k l : Index) : D a b k l = D b a k l := by
    have h := ADM.contDiffAt_metric_iff.mp hg k l
    have hd := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hm := h.isSymmSndFDerivAt (by norm_num)
    change d4 (d4 (fun p => g p k l) b) a x = d4 (d4 (fun p => g p k l) a) b x
    unfold d4
    simp [fderiv_clm_apply hd (differentiableAt_const _)]
    exact hm _ _
  have hs' (a b k l : Index) : D a b k l = D a b l k := by
    have he : (fun p => g p k l) =ᶠ[𝓝 x] fun p => g p l k := hs.mono fun p hp => (hp.apply k l).symm
    have h₁ : d4 (fun p => g p k l) b =ᶠ[𝓝 x] d4 (fun p => g p l k) b :=
      ((Filter.EventuallyEq.fderiv (𝕜 := ℝ) he)).fun_comp fun L : Four →L[ℝ] ℝ => L (unit4 b)
    exact congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 a)) h₁.fderiv_eq
  have hprincipal := ricciPrincipal_eq B D hs.self_of_nhds.inv hc hs' i j
  rw [d4_harmonicSource_eq hg hn, d4_harmonicSource_eq hg hn]
  have h₁ : metricWaveTerm g i j x = waveJet B D i j := rfl
  rw [h₁]
  have h₂ (a b c : Index) :
      connection g x a b c = connectionProduct B (firstJet g x) a b c := rfl
  have hP :
      (∑ a, ((∑ b, B a b * (D a j b i + D a i b j - D a b j i)) -
          ∑ b, B a b * (D j a b i + D j i b a - D j b a i)) / 2) =
        (traceJet B D i j + traceJet B D j i - waveJet B D i j) / 2 := by
    rw [← Finset.sum_div, ← hprincipal]
    exact congrArg (fun z : ℝ => z / 2) (Finset.sum_congr rfl fun a _ => by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => (mul_sub _ _ _).symm)
  simp only [ricci, Matrix.of_apply, riemann, d4_connection_eq hg hn, h₂,
    harmonicRicciRemainder, add_sub_add_comm, ← add_assoc, Finset.sum_add_distrib, ← sub_div]
  dsimp only [B, D] at hP
  rw [hP]
  change _ = (traceRemainder B (firstJet g x) i j + traceJet B D i j +
    traceRemainder B (firstJet g x) j i + traceJet B D j i - waveJet B D i j) / 2 +
    ((∑ a, (connectionRemainder B (firstJet g x) a a j i -
        connectionRemainder B (firstJet g x) j a a i)) +
      (∑ a, ∑ k, (connectionProduct B (firstJet g x) a a k * connectionProduct B (firstJet g x) k j i -
        connectionProduct B (firstJet g x) a j k * connectionProduct B (firstJet g x) k a i)) -
      (traceRemainder B (firstJet g x) i j + traceRemainder B (firstJet g x) j i) / 2)
  ring

/-- The contracted connection in the coordinate wave equation. -/
def contractedConnection (g : Metric4) (k : Index) (x : Four) : ℝ :=
  ∑ a, ∑ b, (g x)⁻¹ a b * connection g x k a b

theorem harmonicSource_eq_lowered {g : Metric4} {x : Four} (hn : IsUnit (g x).det)
    (hs : ∀ᶠ p in 𝓝 x, (g p).IsSymm) (i : Index) :
    harmonicSource g i x = ∑ k, g x i k * contractedConnection g k x := by
  let B := (g x)⁻¹
  let U := firstJet g x
  have hΓ (a : Index) :
      gamma g a x = B * Matrix.of (fun k b => connectionNumerator U k a b / 2) := by
    ext k b
    simp only [gamma_apply, connection, Matrix.mul_apply, Matrix.of_apply, mul_div_assoc,
      Finset.sum_div, B, U, firstJet, connectionNumerator, matrixD_apply]
  have huv (a b : Index) : (∑ k, g x i k * connection g x k a b) =
      connectionNumerator U i a b / 2 := by
    have hh := congrArg (fun M : Tensor => M i b)
      (Matrix.mul_nonsing_inv_cancel_left (g x)
        (Matrix.of fun k b => connectionNumerator U k a b / 2) hn)
    rw [← hΓ a] at hh
    exact hh
  have hB : B.IsSymm := hs.self_of_nhds.inv
  have hU (a b c : Index) : U a b c = U a c b := by
    have he : (fun p => g p b c) =ᶠ[𝓝 x] fun p => g p c b :=
      hs.mono fun p hp => (hp.apply b c).symm
    exact congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 a)) he.fderiv_eq
  have hswap : (∑ a, ∑ b, B a b * U b i a) = ∑ a, ∑ b, B a b * U a i b := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [hB.apply a b]
  have hsum (k : Index) :
      g x i k * contractedConnection g k x =
        ∑ a, ∑ b, B a b * (g x i k * connection g x k a b) := by
    simp only [contractedConnection, B, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp_rw [hsum]
  rw [Finset.sum_comm]
  have hc (a : Index) :
      (∑ k, ∑ b, B a b * (g x i k * connection g x k a b)) =
        ∑ b, B a b * (connectionNumerator U i a b / 2) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, huv]
  simp_rw [hc]
  change (∑ a, ∑ b, B a b * (U a b i - U i a b / 2)) = _
  simp only [connectionNumerator, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← mul_div_assoc, ← Finset.sum_div]
  rw [hswap]
  have he (a b : Index) : U a i b = U a b i := hU a i b
  simp only [he]
  ring

/-- At a harmonic-coordinate point, the scalar wave equation has the same
diagonal principal operator as the reduced Ricci equation. -/
theorem box_eq_harmonic {g : Metric4} {u : Function4} {x : Four}
    (h : ∀ i, contractedConnection g i x = 0) :
    box g u x = ∑ a, ∑ b, (g x)⁻¹ a b * d4 (d4 u b) a x := by
  unfold box
  simp only [mul_sub, Finset.sum_sub_distrib]
  have hterm : (∑ a, ∑ b, (g x)⁻¹ a b * ∑ k, connection g x k a b * d4 u k x) =
      ∑ k, contractedConnection g k x * d4 u k x := by
    let T (a b k : Index) := (g x)⁻¹ a b * (connection g x k a b * d4 u k x)
    calc
      _ = ∑ a, ∑ b, ∑ k, T a b k := by simp only [T, Finset.mul_sum]
      _ = ∑ a, ∑ k, ∑ b, T a b k :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ k, ∑ a, ∑ b, T a b k := Finset.sum_comm
      _ = _ := by simp only [T, contractedConnection, Finset.sum_mul, mul_assoc]
  rw [hterm]
  simp [h]

theorem ricci_eq_harmonic {g : Metric4} {x : Four}
    (hg : ContDiffAt ℝ 2 g x) (hn : ∀ᶠ p in 𝓝 x, IsUnit (g p).det)
    (hs : ∀ᶠ p in 𝓝 x, (g p).IsSymm)
    (h : ∀ᶠ p in 𝓝 x, ∀ i, contractedConnection g i p = 0) (i j : Index) :
    ricci g x i j = -metricWaveTerm g i j x / 2 +
      harmonicRicciRemainder (g x)⁻¹ (fun k => matrixD g k x) i j := by
  have hz (a b : Index) : d4 (harmonicSource g a) b x = 0 := by
    have he : harmonicSource g a =ᶠ[𝓝 x] 0 := by
      filter_upwards [hn, hs.eventually_nhds, h] with p hp hsp hc
      rw [harmonicSource_eq_lowered hp hsp]
      simp [hc]
    unfold d4
    rw [he.fderiv_eq]
    simp
  rw [ricci_harmonic_reduction hg hn.self_of_nhds hs, hz, hz, zero_add, zero_sub]

private abbrev MetricJetData := Tensor × (Index → Tensor)

private theorem entry_contDiff (l : MetricJetData →ₗ[ℝ] ℝ) :
    ContDiff ℝ 1 l := l.toContinuousLinearMap.contDiff

/-- The lower Ricci term is a polynomial of the inverse metric and the
first metric jet. In particular its derivative is bounded on bounded
sets of those finite-dimensional variables. -/
theorem harmonicRicciRemainder_contDiff (i j : Index) :
    ContDiff ℝ 1 (fun Z : Tensor × (Index → Tensor) => harmonicRicciRemainder Z.1 Z.2 i j) := by
  have hB (a b : Index) : ContDiff ℝ 1 (fun Z : MetricJetData => Z.1 a b) :=
    entry_contDiff
      { toFun := fun Z => Z.1 a b
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hU (a b k : Index) : ContDiff ℝ 1 (fun Z : MetricJetData => Z.2 k a b) :=
    entry_contDiff
      { toFun := fun Z => Z.2 k a b
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hN (a b k : Index) :
      ContDiff ℝ 1 (fun Z : MetricJetData => connectionNumerator Z.2 a b k) :=
    ((hU a k b).add (hU a b k)).sub (hU b k a)
  have hI (k a b : Index) : ContDiff ℝ 1 (fun Z : MetricJetData => inverseJet Z.1 Z.2 k a b) := by
    simp only [inverseJet, Matrix.neg_apply, Matrix.mul_apply]
    exact (ContDiff.sum fun u _ =>
      (ContDiff.sum fun v _ => (hB a v).mul (hU v u k)).mul (hB u b)).neg
  have hP (a b k : Index) :
      ContDiff ℝ 1 (fun Z : MetricJetData => connectionProduct Z.1 Z.2 a b k) :=
    (ContDiff.sum fun d _ => (hB a d).mul (hN d b k)).div_const 2
  have hR (d a b k : Index) :
      ContDiff ℝ 1 (fun Z : MetricJetData => connectionRemainder Z.1 Z.2 d a b k) :=
    (ContDiff.sum fun u _ => (hI d a u).mul (hN u b k)).div_const 2
  have hT (d a : Index) :
      ContDiff ℝ 1 (fun Z : MetricJetData => traceRemainder Z.1 Z.2 d a) :=
    ContDiff.sum fun u _ => ContDiff.sum fun v _ =>
      (hI d u v).mul ((hU v a u).sub ((hU u v a).div_const 2))
  unfold harmonicRicciRemainder
  exact (ContDiff.sum fun a _ => ((hR a a j i).sub (hR j a a i)).add
    (ContDiff.sum fun k _ => ((hP a a k).mul (hP k j i)).sub
      ((hP a j k).mul (hP k a i)))).sub (((hT i j).add (hT j i)).div_const 2)

theorem harmonicRicciRemainder_lipschitzOn_closedBall (R : ℝ) (i j : Index) :
    ∃ C : ℝ≥0, LipschitzOnWith C
      (fun Z : Tensor × (Index → Tensor) => harmonicRicciRemainder Z.1 Z.2 i j)
      (Metric.closedBall 0 R) := by
  let f := fun Z : MetricJetData => harmonicRicciRemainder Z.1 Z.2 i j
  have hf : ContDiff ℝ 1 f := harmonicRicciRemainder_contDiff i j
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : MetricJetData) R).exists_bound_of_continuousOn
    (hf.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨⟨max C 0, le_max_right _ _⟩,
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le (fun p _ => hf.differentiable one_ne_zero p) ?_
      (convex_closedBall (0 : MetricJetData) R)⟩
  intro p hp
  exact_mod_cast (hC p hp).trans (le_max_left _ _)

end QG.Scalar.Geometry.Gauge
