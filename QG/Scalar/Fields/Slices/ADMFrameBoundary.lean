import QG.Scalar.Geometry.Spacetime.ADMGauss

/-! The Einstein–Hilbert boundary covector contracted with the lapse-scaled
normal, in the shift frame. -/

noncomputable section
open Filter QG.ScalarModel Matrix QG.Scalar.Geometry.Gauge
open scoped Classical Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.ADM

open private diagBlocks diagBlocks_inv diagBlocks_contract
  from QG.Scalar.Geometry.Spacetime.ADMGauss

/-- Components of an ADM metric variation in the background shift frame. -/
def admFrameVariation (h : Four → Mat3) (N δN : Function4)
    (δV : Axis → Function4) (δh : Four → Mat3) (p : Four) : Tensor :=
  let w (j : Axis) := ∑ k, h p j k * δV k p
  Matrix.of (Fin.cases (Fin.cases (-2 * N p * δN p) w)
    (fun i => Fin.cases (w i) (δh p i)))

/-- Covariant derivative of the supplied frame components of a two-tensor. -/
def frameCovariantVariation (g Q b : Metric4) (i : Index) (p : Four) : Tensor :=
  frameD Q b i p - (frameConnection g Q i p)ᵀ * b p - b p * frameConnection g Q i p

private theorem frameMetric_inv_adm {h : Four → Mat3} {N : Function4}
    {V : Axis → Function4} {p : Four} (hp : (h p).PosDef) (hn : 0 < N p) :
    (frameMetric (admMetric h N V) (admFrame V) p)⁻¹ =
      diagBlocks (-(N p)^2)⁻¹ (h p)⁻¹ := by
  rw [admFrame_metric p (isHermitian_iff_isSymm.mp hp.1)]
  exact diagBlocks_inv (neg_ne_zero.mpr (pow_ne_zero _ hn.ne'))
    (isUnit_iff_ne_zero.mpr hp.det_pos.ne')

theorem admFrameVariation_trace {h : Four → Mat3} {N δN : Function4}
    {V δV : Axis → Function4} {δh : Four → Mat3} {p : Four}
    (hp : (h p).PosDef) (hn : 0 < N p) :
    contract (frameMetric (admMetric h N V) (admFrame V) p)⁻¹
      (admFrameVariation h N δN δV δh p) =
      2 * (δN p / N p) + dot3 (h p)⁻¹ (δh p) := by
  rw [frameMetric_inv_adm hp hn, diagBlocks_contract]
  change (-(N p)^2)⁻¹ * (-2 * N p * δN p) + dot3 (h p)⁻¹ (δh p) = _
  field_simp [hn.ne']

private theorem slice_metric_derivative {h : Four → Mat3} {N : Function4}
    {V : Axis → Function4} {p : Four} (H : RegularADM h N V p) (i j k : Axis) :
    d4 (fun q => h q j k) i.succ p =
      (∑ a, sliceConnection h p a i j * h p a k) +
        ∑ a, h p j a * sliceConnection h p a i k := by
  let M : Metric4 := frameMetric (admMetric h N V) (admFrame V)
  have hM : (fun q => M q j.succ k.succ) =ᶠ[𝓝 p] fun q => h q j k := by
    filter_upwards [H.positive] with q hq
    change frameMetric (admMetric h N V) (admFrame V) q j.succ k.succ = _
    rw [admFrame_metric q (isHermitian_iff_isSymm.mp hq.1.1)]
    rfl
  have hc := frameMetric_compatible (H.metric.of_le (show 1 ≤ 2 by norm_num))
    (H.frame.of_le (show 1 ≤ 2 by norm_num)) (shiftFrame_isUnit_det fun a => V a p)
    (fun a => (H.compatibility_germ a).eq_of_nhds) i.succ
  have he := congrArg (fun A : Tensor => A j.succ k.succ) hc
  change frameD (admFrame V) M i.succ p j.succ k.succ =
    ((frameConnection (admMetric h N V) (admFrame V) i.succ p)ᵀ * M p +
      M p * frameConnection (admMetric h N V) (admFrame V) i.succ p) j.succ k.succ at he
  have hMp : M p = diagBlocks (-(N p)^2) (h p) :=
    admFrame_metric p (isHermitian_iff_isSymm.mp H.positive.self_of_nhds.1.1)
  rw [frameD_spatial, d4, hM.fderiv_eq, ← d4,
    (H.connection_germ i.succ).eq_of_nhds, hMp] at he
  simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_succ (n := 3), diagBlocks, admConnection, Matrix.of_apply,
    Fin.cases_zero, Fin.cases_succ, Pi.zero_apply, zero_mul, mul_zero, zero_add] using he

private theorem inverse_contract_lower {h : Mat3} (hp : h.PosDef)
    (u : Axis → Axis → ℝ) :
    (∑ i : Axis, ∑ j : Axis, h⁻¹ i j * ∑ k : Axis, h j k * u i k) =
      ∑ i : Axis, u i i := by
  have hh' : h⁻¹ * h = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne')
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← Finset.sum_mul]
  change ∑ k, (h⁻¹ * h) i k * u i k = _
  rw [hh']
  simp [Matrix.one_apply]

private theorem inverse_lower_dot {h : Mat3} (hp : h.PosDef) (u v : Axis → ℝ) :
    (∑ i : Axis, (h⁻¹ *ᵥ u) i * (h *ᵥ v) i) = ∑ i : Axis, u i * v i := by
  change (h⁻¹ *ᵥ u) ⬝ᵥ (h *ᵥ v) = u ⬝ᵥ v
  have hs : h.IsSymm := isHermitian_iff_isSymm.mp hp.1
  have hvec : (h⁻¹ *ᵥ u) ᵥ* h = u := by
    calc
      _ = hᵀ *ᵥ (h⁻¹ *ᵥ u) := by
        simpa only [Matrix.transpose_transpose] using Matrix.vecMul_transpose hᵀ (h⁻¹ *ᵥ u)
      _ = u := by
        rw [hs.eq, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne'), Matrix.one_mulVec]
  rw [dotProduct_mulVec, hvec]

private theorem frameVariation_normal00 {h : Four → Mat3} {N δN : Function4}
    {V δV : Axis → Function4} {δh : Four → Mat3} {p : Four}
    (H : RegularADM h N V p) (hδN : DifferentiableAt ℝ δN p) :
    (-(N p)^2)⁻¹ *
      frameCovariantVariation (admMetric h N V) (admFrame V)
        (admFrameVariation h N δN δV δh) 0 p 0 0 =
        2 * (normalD V δN p / N p - δN p * normalD V N p / (N p)^2) +
          2 * (∑ i, d4 N i.succ p * δV i p) / N p := by
  have hN := H.lapse.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hn := H.positive.self_of_nhds.2.ne'
  have hder :
      normalD V (fun q => -2 * N q * δN q) p =
        -2 * normalD V N p * δN p + -2 * N p * normalD V δN p := by
    rw [normalD_mul (f := fun q => -2 * N q)
      ((differentiableAt_const (-2 : ℝ)).mul hN) hδN,
      normalD_mul (differentiableAt_const (-2 : ℝ)) hN]
    simp [normalD, d4]
  rw [frameCovariantVariation, Matrix.sub_apply, Matrix.sub_apply, frameD_zero,
    (H.connection_germ 0).eq_of_nhds]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ (n := 3),
    admFrameVariation, admConnection, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
  rw [hder]
  have hu := inverse_lower_dot H.positive.self_of_nhds.1
    (lapseGradient N p) (fun i => δV i p)
  change (∑ i, ((h p)⁻¹ *ᵥ lapseGradient N p) i * ∑ k, h p i k * δV k p) = _ at hu
  have hw :
      (∑ i, (N p * ((h p)⁻¹ *ᵥ lapseGradient N p) i) * ∑ k, h p i k * δV k p) =
        N p * ∑ i, d4 N i.succ p * δV i p := by
    simp only [mul_assoc, ← Finset.mul_sum, hu, lapseGradient]
  have hw' :
      (∑ i, (∑ k, h p i k * δV k p) * (N p * ((h p)⁻¹ *ᵥ lapseGradient N p) i)) =
        N p * ∑ i, d4 N i.succ p * δV i p := by
    simpa only [mul_comm (∑ k, h p _ k * δV k p)] using hw
  rw [hw, hw']
  field_simp [hn]
  ring

private theorem slice_loweredVariation_derivative {h : Four → Mat3} {N : Function4}
    {V δV : Axis → Function4} {p : Four} (H : RegularADM h N V p)
    (hδV : ∀ k, DifferentiableAt ℝ (δV k) p) (i j : Axis) :
    d4 (fun q => ∑ k, h q j k * δV k q) i.succ p -
      (∑ a, (∑ k, h p a k * δV k p) * sliceConnection h p a i j) =
      ∑ a, h p j a * (d4 (δV a) i.succ p + ∑ k, sliceConnection h p a i k * δV k p) := by
  have hh (a b : Axis) := (H.spatial a b).differentiableAt
    (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  rw [Gauge.d4_sum (f := fun k q => h q j k * δV k q) Finset.univ
    (fun k _ => (hh j k).mul (hδV k))]
  simp only [Gauge.d4_mul (hh j _) (hδV _), slice_metric_derivative H i j]
  simp only [Fin.sum_univ_three]
  ring

private theorem frameVariation_spatial0j {h : Four → Mat3} {N δN : Function4}
    {V δV : Axis → Function4} {δh : Four → Mat3} {p : Four}
    (H : RegularADM h N V p) (hδV : ∀ k, DifferentiableAt ℝ (δV k) p) (i j : Axis) :
    frameCovariantVariation (admMetric h N V) (admFrame V)
        (admFrameVariation h N δN δV δh) i.succ p 0 j.succ =
      (∑ a, h p j a * (d4 (δV a) i.succ p +
        (∑ k, sliceConnection h p a i k * δV k p) -
        (d4 N i.succ p / N p) * δV a p)) -
      (∑ a, mixedLapseCurvature h V p a i * δh p a j) +
      (2 * δN p / N p) * lapseCurvature h V p i j := by
  rw [frameCovariantVariation, Matrix.sub_apply, Matrix.sub_apply, frameD_spatial,
    (H.connection_germ i.succ).eq_of_nhds]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ (n := 3),
    admFrameVariation, admConnection, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
  have hder := slice_loweredVariation_derivative H hδV i j
  rw [sub_eq_iff_eq_add] at hder
  rw [hder]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm (h p j _),
    ← Finset.mul_sum]
  field_simp [H.positive.self_of_nhds.2.ne']
  ring

/-- Divergence of the shift variation for the spatial Levi-Civita connection. -/
def shiftVariationDivergence (h : Four → Mat3) (δV : Axis → Function4)
    (p : Four) : ℝ :=
  ∑ i, (d4 (δV i) i.succ p + ∑ k, sliceConnection h p i i k * δV k p)

private theorem doubleRaised_lapseCurvature_contract {h : Four → Mat3}
    {V : Axis → Function4} {p : Four} (B : Mat3) :
    (∑ i : Axis, ∑ j : Axis, (h p)⁻¹ i j *
      ∑ a, mixedLapseCurvature h V p a i * B a j) =
      dot3 ((h p)⁻¹ * Matrix.of (lapseCurvature h V p) * (h p)⁻¹) B := by
  let A := (h p)⁻¹ * Matrix.of (lapseCurvature h V p)
  let C := (h p)⁻¹
  change (∑ i : Axis, ∑ j : Axis, C i j * ∑ a, A a i * B a j) = dot3 (A * C) B
  simp only [Finset.mul_sum, dot3, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [show ∀ j, (∑ i : Axis, ∑ a : Axis, C i j * (A a i * B a j)) =
      ∑ a : Axis, ∑ i : Axis, C i j * (A a i * B a j) from fun j => Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem spatialVariation_contraction {h : Four → Mat3} {N δN : Function4}
    {V δV : Axis → Function4} {δh : Four → Mat3} {p : Four}
    (H : RegularADM h N V p) (hδV : ∀ k, DifferentiableAt ℝ (δV k) p) :
    (∑ i : Axis, ∑ j : Axis, (h p)⁻¹ i j *
      frameCovariantVariation (admMetric h N V) (admFrame V)
        (admFrameVariation h N δN δV δh) i.succ p 0 j.succ) =
      shiftVariationDivergence h δV p - (∑ i, d4 N i.succ p * δV i p) / N p -
      dot3 ((h p)⁻¹ * Matrix.of (lapseCurvature h V p) * (h p)⁻¹) (δh p) +
      (2 * δN p / N p) * dot3 (h p)⁻¹ (Matrix.of (lapseCurvature h V p)) := by
  have hp := H.positive.self_of_nhds.1
  simp only [frameVariation_spatial0j H hδV, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [inverse_contract_lower hp, doubleRaised_lapseCurvature_contract]
  rw [show (∑ i : Axis, ∑ j : Axis, (h p)⁻¹ i j *
        ((2 * δN p / N p) * lapseCurvature h V p i j)) =
      (2 * δN p / N p) * dot3 (h p)⁻¹ (Matrix.of (lapseCurvature h V p)) by
    simp only [dot3, Matrix.of_apply, Finset.mul_sum, mul_left_comm]]
  simp only [shiftVariationDivergence, Finset.sum_add_distrib, div_mul_eq_mul_div,
    Finset.sum_div]

private theorem normalD_add {f g : Function4} {V : Axis → Function4} {p : Four}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    normalD V (fun q => f q + g q) p = normalD V f p + normalD V g p := by
  have hd (i : Index) : d4 (fun q => f q + g q) i p = d4 f i p + d4 g i p := by
    simp only [d4, fderiv_fun_add hf hg, _root_.add_apply]
  simp only [normalD, hd, mul_add, Finset.sum_add_distrib]
  ring

private theorem normalD_two_div {f g : Function4} {V : Axis → Function4} {p : Four}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hg0 : g p ≠ 0) :
    normalD V (fun q => 2 * (f q / g q)) p =
      2 * (normalD V f p / g p - f p * normalD V g p / (g p)^2) := by
  have hi := (hasFDerivAt_inv hg0).comp p hg.hasFDerivAt
  have hdi (i : Index) : d4 (fun q => (g q)⁻¹) i p = -(g p ^ 2)⁻¹ * d4 g i p := by
    unfold d4
    rw [show fderiv ℝ (fun q => (g q)⁻¹) p = _ from hi.fderiv]
    simp [ContinuousLinearMap.comp_apply, mul_comm]
  have hdi' : normalD V (fun q => (g q)⁻¹) p = -(g p ^ 2)⁻¹ * normalD V g p := by
    simp only [normalD, hdi, mul_sub, Finset.mul_sum, mul_left_comm (V _ p)]
  have hInv : DifferentiableAt ℝ (fun q => (g q)⁻¹) p := hi.differentiableAt
  have hmul : DifferentiableAt ℝ (fun q => f q * (g q)⁻¹) p := hf.mul hInv
  simp only [div_eq_mul_inv]
  rw [normalD_mul (f := fun _ => 2) (differentiableAt_const (2 : ℝ)) hmul,
    normalD_mul hf hInv, hdi']
  have hc : normalD V (fun _ => (2 : ℝ)) p = 0 := by simp [normalD, d4]
  rw [hc]
  ring

/-- ADM expression for the Einstein–Hilbert boundary covector on `∂t−V`. The
curvature matrix in the formula is `N K`. -/
theorem RegularADM.frameBoundaryContraction {h : Four → Mat3}
    {N δN : Function4} {V δV : Axis → Function4} {δh : Four → Mat3} {p : Four}
    (H : RegularADM h N V p) (hδN : DifferentiableAt ℝ δN p)
    (hδV : ∀ i, DifferentiableAt ℝ (δV i) p)
    (hδh : ∀ i j, DifferentiableAt ℝ (fun q => δh q i j) p) :
    let g := admMetric h N V
    let Q := admFrame V
    let b := admFrameVariation h N δN δV δh
    let L := Matrix.of (lapseCurvature h V p)
    (∑ i : Index, ∑ j : Index, (frameMetric g Q p)⁻¹ i j *
      frameCovariantVariation g Q b i p 0 j) -
      normalD V (fun q => contract (frameMetric g Q q)⁻¹ (b q)) p =
      shiftVariationDivergence h δV p + (∑ i, d4 N i.succ p * δV i p) / N p -
      dot3 ((h p)⁻¹ * L * (h p)⁻¹) (δh p) +
      (2 * δN p / N p) * dot3 (h p)⁻¹ L -
      normalD V (fun q => dot3 (h q)⁻¹ (δh q)) p := by
  dsimp only
  have hN := H.lapse.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hn := H.positive.self_of_nhds.2.ne'
  have htrace : (fun q => contract (frameMetric (admMetric h N V) (admFrame V) q)⁻¹
      (admFrameVariation h N δN δV δh q)) =ᶠ[𝓝 p]
      (fun q => 2 * (δN q / N q) + dot3 (h q)⁻¹ (δh q)) :=
    H.positive.mono fun q hq => admFrameVariation_trace hq.1 hq.2
  have htraceD : normalD V (fun q => contract
      (frameMetric (admMetric h N V) (admFrame V) q)⁻¹
      (admFrameVariation h N δN δV δh q)) p =
      normalD V (fun q => 2 * (δN q / N q) + dot3 (h q)⁻¹ (δh q)) p := by
    simp only [normalD, d4, htrace.fderiv_eq]
  have hd : DifferentiableAt ℝ (fun q => dot3 (h q)⁻¹ (δh q)) p := by
    have hB := contDiffAt_mat3_iff.mp H.spatial_inv
    unfold dot3
    exact DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
      ((hB i j).differentiableAt (by norm_num)).mul (hδh i j)
  have hInv : DifferentiableAt ℝ (fun q => (N q)⁻¹) p :=
    ((hasFDerivAt_inv hn).comp p hN.hasFDerivAt).differentiableAt
  have hratio : DifferentiableAt ℝ (fun q => 2 * (δN q / N q)) p := by
    simp only [div_eq_mul_inv]
    exact (hδN.mul hInv).const_mul 2
  rw [htraceD, normalD_add hratio hd, normalD_two_div hδN hN hn,
    frameMetric_inv_adm H.positive.self_of_nhds.1 H.positive.self_of_nhds.2]
  simp only [Fin.sum_univ_succ (n := 3), diagBlocks, Matrix.of_apply,
    Fin.cases_zero, Fin.cases_succ, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    zero_add, add_zero]
  rw [frameVariation_normal00 H hδN, spatialVariation_contraction H hδV]
  ring

end QG.Scalar.Geometry.ADM
