import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMetricRegular
import QG.Scalar.Measurements.Area.VacuumArea
import QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra

/-! First variations of the canonical metric pairing and screen normalization. -/

noncomputable section
open Filter MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null
open QG.Scalar.Geometry QG.Scalar.Barriers
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private project_mul_crossMatrix project_transpose trace_mul_crossMatrix_eq_zero
  crossMatrix_mul_normal from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra
open private tangent_axis_inner round_screen_det from QG.Scalar.Measurements.Area.VacuumArea
open private freeMetricEntry flatBlock flatCone_metric_block from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMetricRegular

set_option maxHeartbeats 650000

private theorem hasDerivAt_metricPair {g : ℝ → Tensor} {V W : ℝ → Four}
    {G : Tensor} {v w : Four} (hG : ∀ i j,
      HasDerivAt (fun a => g a i j) (G i j) 0)
    (hV : HasDerivAt V v 0) (hW : HasDerivAt W w 0) :
    HasDerivAt (fun a => metricPair (g a) (V a) (W a))
      (metricPair G (V 0) (W 0) + metricPair (g 0) v (W 0) +
        metricPair (g 0) (V 0) w) 0 := by
  have hVC (i : Index) : HasDerivAt (fun a => at4 (V a) i) (at4 v i) 0 := by
    simpa only [Function.comp_def,Gauge.coordinate_apply] using
      (Gauge.coordinate i).hasFDerivAt.comp_hasDerivAt 0 hV
  have hWC (j : Index) : HasDerivAt (fun a => at4 (W a) j) (at4 w j) 0 := by
    simpa only [Function.comp_def,Gauge.coordinate_apply] using
      (Gauge.coordinate j).hasFDerivAt.comp_hasDerivAt 0 hW
  unfold metricPair
  simp only [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => by
    apply (((hG i j).mul (hVC i)).mul (hWC j)).congr_deriv
    simp only [Pi.mul_apply]
    ring

private theorem zeroAmplitude_metric (c : Constants) (z : Amp) (p : Four) :
    Canonical.FlatCone.metric c z 0 p = flatBlock 1 := by
  rw [flatCone_metric_block,zero_smul,add_zero]

private def freeVariationTensor (c : Constants) (z : Amp) (p : Four) : Tensor :=
  Matrix.of (Fin.cases (fun _ => 0) (fun i => Fin.cases 0 (freeMetricEntry c z p i)))

private theorem matchedMetric_firstVariation {c : Constants} {I : Band} {z : Amp}
    (hz : Annular z) {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U)
    (n : Angle) {r : ℝ} (hr : 0 < r) (i j : Index) :
    HasDerivAt (fun a => Canonical.FlatCone.metric c z a (U a n.val r) i j)
      (freeVariationTensor c z (2 * I.center - r, r • n.val) i j) 0 := by
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp_rw [flatCone_metric_block]
    exact hasDerivAt_const _ _
  · simp_rw [flatCone_metric_block]
    exact hasDerivAt_const _ _
  · simp_rw [flatCone_metric_block]
    exact hasDerivAt_const _ _
  · exact oddQuadrupole_matchedSpatialMetric_hasDerivAt hz hU n hr i j

/-- Differentiate the mixed Gauss identity using the same signed ray
variation as in the metric. The generator and angular derivatives in
amplitude are the supplied velocities. -/
theorem matchedSky_mixedVariation {c : Constants} {I : Band} {z : Amp} (hz : Annular z)
    {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U)
    (n : Angle) {X : Space3} (hX : ⟪n.val,X⟫_ℝ = 0) {r : ℝ} (hr : 0 < r)
    {v w : Four}
    (hv : HasDerivAt (fun a => deriv (U a n.val) r) v 0)
    (hw : HasDerivAt (fun a => fderiv ℝ (fun m => U a m r) n.val X) w 0) :
    let V := deriv (U 0 n.val) r
    let W := fderiv ℝ (fun m => U 0 m r) n.val X
    metricPair (freeVariationTensor c z (2 * I.center - r, r • n.val)) V W +
      metricPair (flatBlock 1) v W + metricPair (flatBlock 1) V w = 0 := by
  let Γ (a : ℝ) := metricPair (Canonical.FlatCone.metric c z a (U a n.val r))
    (deriv (U a n.val) r) (fderiv ℝ (fun m => U a m r) n.val X)
  have hΓ : Γ =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 :=
    matchedSky_tangentGauss hz hU (mem_sphere_zero_iff_norm.mp n.property) hX hr
  have hd := hasDerivAt_metricPair (matchedMetric_firstVariation hz hU n hr) hv hw
  simpa only [zeroAmplitude_metric] using hd.unique
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hΓ)

private theorem mixedProductDerivative {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ × E → Four} {x w : E}
    (hf : ContDiffAt ℝ 2 f (0,x)) :
    HasDerivAt (fun a : ℝ => fderiv ℝ (fun y => f (a,y)) x w)
      (fderiv ℝ (fun y => deriv (fun a => f (a,y)) 0) x w) 0 := by
  let L : E →L[ℝ] ℝ × E := (0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)
  have ha (a : ℝ) : HasFDerivAt (fun y : E => (a,y)) L x :=
    (hasFDerivAt_const a x).prodMk (hasFDerivAt_id x)
  have hSlice : (fun a : ℝ => fderiv ℝ (fun y => f (a,y)) x w) =ᶠ[𝓝 0]
      fun a => fderiv ℝ f (a,x) (0,w) := by
    have hCond : ∀ᶠ p in 𝓝 ((0 : ℝ),x), ContDiffAt ℝ 2 f p :=
      hf.eventually (by norm_num)
    have hNear : ∀ᶠ a : ℝ in 𝓝 0, ContDiffAt ℝ 2 f (a,x) :=
      ((continuous_id.prodMk continuous_const).continuousAt (x := (0 : ℝ))).tendsto.eventually hCond
    filter_upwards [hNear] with a hd
    exact congrArg (fun M : E →L[ℝ] Four => M w)
      (((hd.differentiableAt (by norm_num)).hasFDerivAt.comp x (ha a)).fderiv)
  have hv : (fun y => deriv (fun a : ℝ => f (a,y)) 0) =ᶠ[𝓝 x]
      fun y => fderiv ℝ f (0,y) (1,0) := by
    have hCond : ∀ᶠ p in 𝓝 ((0 : ℝ),x), ContDiffAt ℝ 2 f p :=
      hf.eventually (by norm_num)
    have hNear : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f (0,y) :=
      ((continuous_const.prodMk continuous_id).continuousAt (x := x)).tendsto.eventually hCond
    filter_upwards [hNear] with y hd
    exact ((hd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) y))).deriv
  have hD : DifferentiableAt ℝ (fderiv ℝ f) (0,x) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hLeft := ((hD.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x))).clm_apply
      (hasDerivAt_const (0 : ℝ) ((0,w) : ℝ × E)))
  have hRight := ((ContinuousLinearMap.apply ℝ Four ((1,0) : ℝ × E)).hasFDerivAt.comp x
    (hD.hasFDerivAt.comp x (ha 0)))
  have hEqual : fderiv ℝ (fun y => deriv (fun a => f (a,y)) 0) x w =
      fderiv ℝ (fderiv ℝ f) (0,x) (1,0) (0,w) := by
    rw [hv.fderiv_eq]
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ Four ((1,0) : ℝ × E)) ∘
      (fderiv ℝ f ∘ fun y => (0,y))) x w = _
    rw [hRight.fderiv]
    exact hf.isSymmSndFDerivAt (by norm_num) (0,w) (1,0)
  rw [hEqual]
  apply HasDerivAt.congr_of_eventuallyEq _ hSlice
  simpa only [Function.comp_def, smul_zero, map_zero, add_zero] using hLeft

private theorem matchedSky_smoothAt {c : Constants} {I : Band} {z : Amp} {U : ℝ → Rays}
    (hU : Canonical.FlatCone.RaysAt c I z U) {n : Space3} (hn : 0 < ‖n‖)
    {r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ 2 (fun p : ℝ × Space3 × ℝ => U p.1 p.2.1 p.2.2) (0,n,r) := by
  obtain ⟨_, _, _, hSky⟩ := hU.2.1
  obtain ⟨ε,hε,hSmooth,_⟩ := hSky (r+1) (by linarith)
  have hO : IsOpen (Ioo (-ε) ε ×ˢ {m : Space3 | 0 < ‖m‖} ×ˢ Ioo 0 (r+1)) :=
    isOpen_Ioo.prod ((isOpen_lt continuous_const continuous_norm).prod isOpen_Ioo)
  exact ((hSmooth 2).2.1.mono (prod_mono_right (prod_mono_right Ioo_subset_Icc_self))).contDiffAt
    (hO.mem_nhds ⟨⟨neg_lt_zero.mpr hε,hε⟩,hn,hr,by linarith⟩)

/-- The mixed amplitude-angle derivative is the angular derivative of the
ray displacement. Both derivatives use the interior smoothness in the
matched sky. -/
theorem matchedSky_angularDisplacement_hasDerivAt {c : Constants} {I : Band}
    {z : Amp} {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U) {n : Space3}
    (hn : 0 < ‖n‖) {r : ℝ} (hr : 0 < r) (X : Space3) :
    HasDerivAt (fun a => fderiv ℝ (fun m => U a m r) n X)
      (fderiv ℝ (fun m => deriv (fun a => U a m r) 0) n X) 0 := by
  have hMap : ContDiff ℝ 2 (fun p : ℝ × Space3 => (p.1,p.2,r)) := by fun_prop
  have h := (matchedSky_smoothAt hU hn hr).comp (0,n) hMap.contDiffAt
  exact mixedProductDerivative h

/-- The mixed amplitude-affine derivative is the affine derivative of
the positional displacement. -/
theorem matchedSky_affineDisplacement_hasDerivAt {c : Constants} {I : Band}
    {z : Amp} {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U) {n : Space3}
    (hn : 0 < ‖n‖) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun a => deriv (U a n) r)
      (deriv (fun t => deriv (fun a => U a n t) 0) r) 0 := by
  have hMap : ContDiff ℝ 2 (fun p : ℝ × ℝ => (p.1,n,p.2)) := by fun_prop
  have h := (matchedSky_smoothAt hU hn hr).comp (0,r) hMap.contDiffAt
  exact mixedProductDerivative (w := (1 : ℝ)) h

/-- The determinant normalization in the canonical shape contributes
only a multiple of the round screen. Its contraction with a tensor
orthogonal to that screen is therefore zero. -/
theorem normalizedScreen_firstVariation {P S : Mat3} {G : ℝ → Mat3} {B : Mat3}
    {r : ℝ} (hr : 0 < r) (hG0 : G 0 = r^2 • P)
    (hDet : (r^2 • P + 1 - P).det = r^4) (hPS : dot3 P S = 0)
    (hG : ∀ i j, HasDerivAt (fun a => G a i j) (B i j) 0) :
    dot3 (deriv (fun a => (Real.sqrt ((G a + 1 - P).det))⁻¹ • G a + 1 - P) 0) S =
      (r^2)⁻¹ * dot3 B S := by
  let p (a : ℝ) := (G a + 1 - P).det
  let d (a : ℝ) := (Real.sqrt (p a))⁻¹
  have hp : p 0 = r^4 := by dsimp [p]; rw [hG0,hDet]
  have hp₀ : 0 < p 0 := hp.symm ▸ pow_pos hr _
  have hDiff : DifferentiableAt ℝ p 0 := by
    simp only [p, Matrix.det_apply, Matrix.add_apply, Matrix.sub_apply]
    apply DifferentiableAt.fun_sum
    intro σ _
    apply DifferentiableAt.const_smul
    apply DifferentiableAt.fun_finsetProd
    intro i _
    exact (((hG (σ i) i).differentiableAt.add_const _).sub_const _)
  have hd : DifferentiableAt ℝ d 0 :=
    (hDiff.sqrt hp₀.ne').inv (Real.sqrt_ne_zero'.mpr hp₀)
  have hd0 : d 0 = (r^2)⁻¹ := by
    unfold d
    rw [hp, show r^4 = (r^2)^2 by ring, Real.sqrt_sq (sq_nonneg _)]
  have hEntry (i j : Axis) :
      HasDerivAt (fun a => (d a • G a + 1 - P) i j)
        (deriv d 0 * G 0 i j + d 0 * B i j) 0 := by
    change HasDerivAt (fun a => d a * G a i j + (1 : Mat3) i j - P i j) _ 0
    apply ((((hd.hasDerivAt.mul (hG i j)).add_const _).sub_const _)).congr_deriv
    ring
  let asMatrix : (Axis → Axis → ℝ) →L[ℝ] Mat3 :=
    ⟨(Matrix.ofLinearEquiv ℝ).toLinearMap, continuous_id.matrixOf⟩
  have hdEntries : HasDerivAt (fun a (i j : Axis) => (d a • G a + 1 - P) i j)
      (fun i j => (deriv d 0 • G 0 + d 0 • B) i j) 0 :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => hEntry i j
  have hdValue : deriv (fun a => d a • G a + 1 - P) 0 = deriv d 0 • G 0 + d 0 • B :=
    (asMatrix.hasFDerivAt.comp_hasDerivAt 0 hdEntries).deriv
  change dot3 (deriv (fun a => d a • G a + 1 - P) 0) S = _
  rw [hdValue, hG0, hd0]
  have he (C D : Mat3) (a b : ℝ) :
      dot3 (a • C + b • D) S = a * dot3 C S + b * dot3 D S := by
    simp only [dot3, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [smul_smul, he, hPS, mul_zero, zero_add]

private theorem flatDirection_affine {c : Constants} {I : Band} {z : Amp} {U : ℝ → Rays}
    (hU : Canonical.FlatCone.RaysAt c I z U) (n : Space3) (r : ℝ) :
    deriv (U 0 n) r = (-1,n) := by
  let tip : Four := (2 * I.center,0)
  have h : HasDerivAt (fun t : ℝ => tip + t • ((-1,n) : Four)) (-1,n) r := by
    simpa only [one_smul] using ((hasDerivAt_id' r).smul_const ((-1,n) : Four)).const_add tip
  rw [show U 0 n = (fun t : ℝ => tip + t • ((-1,n) : Four)) from funext (hU.1 n)]
  exact h.deriv

private theorem flatDirection_angular {c : Constants} {I : Band} {z : Amp} {U : ℝ → Rays}
    (hU : Canonical.FlatCone.RaysAt c I z U) (n X : Space3) (r : ℝ) :
    fderiv ℝ (fun m => U 0 m r) n X = r • ((0,X) : Four) := by
  let A : Space3 →L[ℝ] Four :=
    (0 : Space3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space3)
  let p : Four := (2 * I.center, 0) + r • ((-1,0) : Four)
  have he (m : Space3) : U 0 m r = p + (r • A) m := by
    rw [hU.1]
    change (2 * I.center, (0 : Space3)) + r • ((-1,m) : Four) =
      (2 * I.center, (0 : Space3)) + r • ((-1,0) : Four) + r • ((0,m) : Four)
    rw [add_assoc, ← smul_add]
    simp
  have h := congrArg (fun B : Space3 →L[ℝ] Four => B X)
    (((r • A).hasFDerivAt (x := n)).const_add p).fderiv
  change fderiv ℝ (fun m => p + (r • A) m) n X = r • ((0,X) : Four) at h
  simpa only [he] using h

private theorem flatBlock_pair (v w : Four) : metricPair (flatBlock 1) v w = minkowski v w := by
  unfold metricPair minkowski
  simp only [Fin.sum_univ_succ, flatBlock, of_apply, Fin.cases_zero, Fin.cases_succ,
    at4, zero_mul, neg_one_mul, Finset.sum_const_zero, add_zero, zero_add]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp [Matrix.one_apply, Fin.sum_univ_three, mul_comm, add_assoc]

/-- The pointwise mixed identity with both amplitude derivatives written
as derivatives of the same ray displacement. -/
theorem matchedSky_positionVariation_mixed {c : Constants} {I : Band}
    {z : Amp} (hz : Annular z) {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U)
    (n : Angle) {X : Space3} (hX : ⟪n.val,X⟫_ℝ = 0) {r : ℝ} (hr : 0 < r) :
    let J (m : Space3) (t : ℝ) := deriv (fun a => U a m t) 0
    metricPair (freeVariationTensor c z (2 * I.center - r, r • n.val)) (-1,n.val)
      (r • ((0,X) : Four)) +
      minkowski (deriv (J n.val) r) (r • ((0,X) : Four)) +
      minkowski (-1,n.val) (fderiv ℝ (fun m => J m r) n.val X) = 0 := by
  have hn : 0 < ‖n.val‖ := by rw [mem_sphere_zero_iff_norm.mp n.property]; norm_num
  have h := matchedSky_mixedVariation hz hU n hX hr
    (matchedSky_affineDisplacement_hasDerivAt hU hn hr)
    (matchedSky_angularDisplacement_hasDerivAt hU hn hr X)
  simpa only [flatDirection_affine hU, flatDirection_angular hU,flatBlock_pair] using h

private def screenAxis (n : Space3) (i : Axis) : Space3 := axis i - n i • n

private def screenVariation (c : Constants) (I : Band) (z : Amp) (U : ℝ → Rays)
    (n : Space3) (r : ℝ) : Mat3 :=
  let V (i : Axis) : Four := r • ((0,screenAxis n i) : Four)
  let J (i : Axis) : Four := fderiv ℝ (fun m => deriv (fun a => U a m r) 0) n (screenAxis n i)
  let G := freeVariationTensor c z (2 * I.center - r, r • n)
  Matrix.of fun i j => metricPair G (V i) (V j) + minkowski (J i) (V j) + minkowski (V i) (J j)

/-- The amplitude derivative of the normalized matched screen, contracted
with a fixed matrix orthogonal to the round screen. -/
theorem matchedSky_shapeVariation_dot {c : Constants} {I : Band} {z : Amp} (hz : Annular z)
    {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U)
    (n : Angle) {r : ℝ} (hr : 0 < r) {S : Mat3} (hS : dot3 (Project n.val) S = 0) :
    dot3 (deriv (fun a => shape (Canonical.FlatCone.metric c z a) (U a) n.val r) 0) S =
      (r^2)⁻¹ * dot3 (screenVariation c I z U n.val r) S := by
  let G (a : ℝ) := screenMetric (Canonical.FlatCone.metric c z a) (U a) r n.val
  have hn := mem_sphere_zero_iff_norm.mp n.property
  have hPos : 0 < ‖n.val‖ := by rw [hn]; norm_num
  have hEntry (i j : Axis) :
      HasDerivAt (fun a => G a i j) (screenVariation c I z U n.val r i j) 0 := by
    let V (i : Axis) (a : ℝ) := fderiv ℝ (fun m => U a m r) n.val (screenAxis n.val i)
    have h := hasDerivAt_metricPair (matchedMetric_firstVariation hz hU n hr)
      (matchedSky_angularDisplacement_hasDerivAt hU hPos hr (screenAxis n.val i))
      (matchedSky_angularDisplacement_hasDerivAt hU hPos hr (screenAxis n.val j))
    simpa only [G,screenMetric,screenVariation,Matrix.of_apply,screenAxis,flatDirection_angular hU,
      zeroAmplitude_metric,flatBlock_pair] using h
  have hRound : G 0 = r^2 • Project n.val := by
    ext i j
    change metricPair (Canonical.FlatCone.metric c z 0 (U 0 n.val r))
      (fderiv ℝ (fun m => U 0 m r) n.val (screenAxis n.val i))
      (fderiv ℝ (fun m => U 0 m r) n.val (screenAxis n.val j)) = _
    rw [flatDirection_angular hU, flatDirection_angular hU, zeroAmplitude_metric, flatBlock_pair]
    simp only [minkowski, Prod.smul_mk, smul_eq_mul, mul_zero, neg_zero, zero_add,
      real_inner_smul_left, real_inner_smul_right, Matrix.smul_apply, screenAxis,
      tangent_axis_inner n.val hn, pow_two]
    ring
  exact normalizedScreen_firstVariation hr hRound (round_screen_det hn hr) hS hEntry

private theorem oddQuadrupole_tangent (H : Harmonics) (j : Fin 5) (n : Space3) :
    ⟪n,oddCurl (H.atMode (oddQuadrupoleMode j)) n⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, oddQuadrupole_oddCurl_eq]
  simp only [star_trivial]
  rw [dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_neg, crossMatrix_transpose,
    neg_neg, crossMatrix_mul_normal, zero_dotProduct]

private theorem roundScreen_orthogonal_oddQuadrupole (H : Harmonics) (j : Fin 5)
    {n : Space3} (hn : ‖n‖ = 1) :
    dot3 (Project n) (tensorHarmonic H (oddQuadrupoleMode j) n) = 0 := by
  let A := cartesianHessian (H.atMode (oddQuadrupoleMode j)) n
  let T := TTproject n A
  let E := crossMatrix n * T
  have hA : Aᵀ = A := cartesianHessian_symm (H.smooth 2 j 2) n
  have hT : Tᵀ = T := ttproject_transpose n hn A hA
  have hE : Eᵀ = E := crossMatrix_ttproject_symm n hn A hA
  have hPE : Project n * E = E := by
    rw [show E = crossMatrix n * T from rfl, ← Matrix.mul_assoc, project_mul_crossMatrix n hn]
  have hTrace : E.trace = 0 := by
    change (crossMatrix n * T).trace = _
    rw [trace_mul_comm, trace_mul_crossMatrix_eq_zero n T hT]
  rw [dot3_eq_trace, project_transpose n hn]
  have hH :
      tensorHarmonic H (oddQuadrupoleMode j) n = Real.sqrt (1 / 12) • ((2:ℝ)⁻¹ • (E + Eᵀ)) := by
    have hType : (oddQuadrupoleMode j).type ≠ .polar := by simp [oddQuadrupoleMode]
    have hNorm : 2 / (angular (oddQuadrupoleMode j) * (angular (oddQuadrupoleMode j) - 2)) =
        (1 / 12 : ℝ) := by norm_num [oddQuadrupoleMode,angular]
    simp only [tensorHarmonic,hType,ite_false,hNorm]
    rfl
  rw [hH,hE,Matrix.mul_smul,Matrix.mul_smul,mul_add,hPE,trace_smul,trace_smul,trace_add,hTrace]
  simp

/-- The odd-sphere tangent in the actual matched-ray first variation. -/
theorem oddQuadrupole_positionVariation_mixed {c : Constants} {I : Band}
    {z : Amp} (hz : Annular z) {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U)
    (H : Harmonics) (j : Fin 5) (n : Angle) {r : ℝ} (hr : 0 < r) :
    let J (m : Space3) (t : ℝ) := deriv (fun a => U a m t) 0
    let X := oddCurl (H.atMode (oddQuadrupoleMode j)) n.val
    metricPair (freeVariationTensor c z (2 * I.center - r, r • n.val)) (-1,n.val)
      (r • ((0,X) : Four)) +
      minkowski (deriv (J n.val) r) (r • ((0,X) : Four)) +
      minkowski (-1,n.val) (fderiv ℝ (fun m => J m r) n.val X) = 0 :=
  matchedSky_positionVariation_mixed hz hU n (oddQuadrupole_tangent H j n.val) hr

/-- The normalized odd mode of the actual matched screen is the contraction
of its unnormalized first variation divided by the squared affine radius. -/
theorem oddQuadrupole_shapeVariation_dot {c : Constants} {I : Band} {z : Amp} (hz : Annular z)
    {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U)
    (H : Harmonics) (j : Fin 5) (n : Angle) {r : ℝ} (hr : 0 < r) :
    let S := tensorHarmonic H (oddQuadrupoleMode j) n.val
    dot3 (deriv (fun a => shape (Canonical.FlatCone.metric c z a) (U a) n.val r) 0) S =
      (r^2)⁻¹ * dot3 (screenVariation c I z U n.val r) S :=
  matchedSky_shapeVariation_dot hz hU n hr
    (roundScreen_orthogonal_oddQuadrupole H j (mem_sphere_zero_iff_norm.mp n.property))

/-- The displacement is continuously differentiable on the punctured
angular chart used by the matched rays. -/
theorem matchedSky_displacement_contDiffAt {c : Constants} {I : Band} {z : Amp} {U : ℝ → Rays}
    (hU : Canonical.FlatCone.RaysAt c I z U) {n : Space3} (hn : 0 < ‖n‖)
    {r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ 1 (fun m => deriv (fun a => U a m r) 0) n := by
  let Y (p : ℝ × Space3) := U p.1 p.2 r
  have hMap : ContDiff ℝ 2 (fun p : ℝ × Space3 => (p.1,p.2,r)) := by fun_prop
  have h : ContDiffAt ℝ 2 Y (0,n) := by
    have hCompose := (matchedSky_smoothAt hU hn hr).comp (0,n) hMap.contDiffAt
    exact hCompose
  have hLine : ContDiff ℝ 1 (fun m : Space3 => ((0 : ℝ),m)) := by fun_prop
  have hD := ((h.fderiv_right (m := 1) (by norm_num)).comp n hLine.contDiffAt).clm_apply
    (contDiffAt_const (c := ((1,0) : ℝ × Space3)))
  apply hD.congr_of_eventuallyEq
  have hNear : ∀ᶠ m in 𝓝 n, ContDiffAt ℝ 2 Y (0,m) :=
    hLine.continuous.continuousAt.tendsto.eventually (h.eventually (by norm_num))
  filter_upwards [hNear] with m hm
  exact ((hm.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) m))).deriv

/-- The mixed derivative consists of the gradient of a single scalar
and the tangential spatial displacement with its negative sign. -/
theorem matchedSky_angularDisplacement_gradient {c : Constants} {I : Band} {z : Amp}
    {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U) {n : Space3} (hn : 0 < ‖n‖)
    {r : ℝ} (hr : 0 < r) (X : Space3) :
    let J (m : Space3) := deriv (fun a => U a m r) 0
    minkowski (-1,n) (fderiv ℝ J n X) =
      fderiv ℝ (fun m => (J m).1 + ⟪m,(J m).2⟫_ℝ) n X - ⟪X,(J n).2⟫_ℝ := by
  let J (m : Space3) := deriv (fun a => U a m r) 0
  have hJ : DifferentiableAt ℝ J n :=
    (matchedSky_displacement_contDiffAt hU hn hr).differentiableAt one_ne_zero
  have hFst := (ContinuousLinearMap.fst ℝ ℝ Space3).hasFDerivAt.comp n hJ.hasFDerivAt
  have hSnd := (ContinuousLinearMap.snd ℝ ℝ Space3).hasFDerivAt.comp n hJ.hasFDerivAt
  have he := (hFst.add (HasFDerivAt.inner ℝ (hasFDerivAt_id n) hSnd)).fderiv
  change minkowski (-1,n) (fderiv ℝ J n X) =
    fderiv ℝ (fun m => (J m).1 + ⟪m,(J m).2⟫_ℝ) n X - ⟪X,(J n).2⟫_ℝ
  rw [show fderiv ℝ (fun m => (J m).1 + ⟪m,(J m).2⟫_ℝ) n = _ from he]
  change -( -1 : ℝ) * (fderiv ℝ J n X).1 + ⟪n,(fderiv ℝ J n X).2⟫_ℝ =
    (fderiv ℝ J n X).1 + (⟪n,(fderiv ℝ J n X).2⟫_ℝ + ⟪X,(J n).2⟫_ℝ) - ⟪X,(J n).2⟫_ℝ
  ring

/-- The actual odd variation trace as the solid-angle integral of the
explicit metric and displacement variations. -/
theorem oddQuadrupole_variationTrace_eq_screenVariation {c : Constants} {I : Band}
    {z : Amp} (hz : Annular z) {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U)
    (H : Harmonics) (j : Fin 5) {r : ℝ} (hr : 0 < r) :
    variationTrace c H (Canonical.FlatCone.metric c z)
        (fun a => scalarPath (Canonical.FlatCone.wave c z a)) U r (oddQuadrupoleMode j) =
      r / c.kappa * ∫ n : Angle, (r^2)⁻¹ *
        dot3 (screenVariation c I z U n.val r)
          (tensorHarmonic H (oddQuadrupoleMode j) n.val) ∂solid := by
  have hType : (oddQuadrupoleMode j).type ≠ .scalar := by simp [oddQuadrupoleMode]
  simp only [variationTrace, hType, ite_false, readTensor]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun n => oddQuadrupole_shapeVariation_dot hz hU H j n hr)


end QG.Scalar.Laboratory
