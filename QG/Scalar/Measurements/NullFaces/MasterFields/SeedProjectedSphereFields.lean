import QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciPhysicalClock
import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciChartFields
import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciCutSetup

/-! The physical normalized fields and their stereographic coordinate entries. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel
open QG.ScalarModel.Null (QuotientPoint polarFrame radialMap)
open QG.Canonical.Null (Diamond Bondi tangentBlock tangentMix)
open QG.Scalar.Geometry.Gauge (pullMetric pullMetric_eq)
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff)
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private metricPair_comm_of_symmetric from QG.Scalar.Measurements.Area.Focusing.AreaFocusingShapeVariation
open private base stereo stereoTangent from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_chart flatRicci_chart_point flatRicci_directions flatRicci_screen
  flatRicci_screen_apply flatRicci_tangent_zero from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private flatFaceAxisExpansion flatFaceMetricBilinear flatFaceMetricBilinear_apply
  from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiCancellation
open private flatRicci_metricPair_contDiffAt from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRowNormalization
open private flatRicci_TTlinear from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciCutSetup
open private project_as_rank_one project_transpose
  from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra

set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {b : ℝ}

def seedSphereShift (D : Diamond e b z) (v : Metric4) (i : Axis)
    (p : QuotientPoint × Space3) : ℝ :=
  -tangentMix D v p.1 p.2 (1,0) i

def seedSphereBlock (D : Diamond e b z) (v : Metric4) (p : QuotientPoint × Space3) : Mat3 :=
  (p.1.2^2)⁻¹ • tangentBlock D v p.1 p.2

theorem seedSphere_fields_contDiffAt (D : Diamond e b z) (v : Metric4)
    {p : QuotientPoint × Space3} (hp : p.1 ∈ D.patch) {k : ℕ}
    (hv : ContDiffAt ℝ k v (radialMap D.q p.1 p.2))
    (hV : ContDiffAt ℝ k D.V p.1) :
    ContDiffAt ℝ k (seedRicciLapse D v) p ∧ ContDiffAt ℝ k (seedRicciClock D v) p ∧
      (∀ i, ContDiffAt ℝ k (seedSphereShift D v i) p) := by
  let F (p : QuotientPoint × Space3) := radialMap D.q p.1 p.2
  have hq := ((D.chart.2.2.1 (k+1)).1.contDiffAt (D.chart.1.mem_nhds hp)).comp p contDiffAt_fst
  have hF : ContDiffAt ℝ ((k:ℕ∞ω)+1) F p := by
    exact hq.fst.prodMk (hq.snd.smul contDiffAt_snd)
  have hEntry (i j : Index) : ContDiffAt ℝ k (fun q => v (F q) i j) p :=
    (contDiffAt_metric_iff.mp hv i j).comp p (hF.of_le (by simp))
  have hFrame (w : QuotientPoint) :
      ContDiffAt ℝ k (fun q : QuotientPoint × Space3 => polarFrame D.q q.1 q.2 w 0) p := by
    have hLift (q : QuotientPoint × Space3) (hq' : q.1 ∈ D.patch) :
        fderiv ℝ F q (w,0) = polarFrame D.q q.1 q.2 w 0 := by
      have hRay : HasFDerivAt (fun a : QuotientPoint => ((a,q.2) : QuotientPoint × Space3))
          (ContinuousLinearMap.inl ℝ QuotientPoint Space3) q.1 :=
        (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
      have hq'' := ((D.chart.2.2.1 1).1.contDiffAt (D.chart.1.mem_nhds hq')).comp q contDiffAt_fst
      have hF' : ContDiffAt ℝ 1 F q := hq''.fst.prodMk (hq''.snd.smul contDiffAt_snd)
      have hComp := hF'.differentiableAt_one.hasFDerivAt.comp q.1 hRay
      have hEq := congrArg (fun D : QuotientPoint →L[ℝ] Four => D w) hComp.fderiv
      change fderiv ℝ (fun a => radialMap D.q a q.2) q.1 w = _ at hEq
      simpa only [polarFrame,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply,
        inner_zero_right,zero_smul,sub_zero,smul_zero,Prod.mk_zero_zero,add_zero] using hEq.symm
    apply ((hF.fderiv_right (m := k) le_rfl).clm_apply
      (contDiffAt_const (c := (w,(0 : Space3))))).congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (D.chart.1.mem_nhds hp)] with q hq'
    exact (hLift q hq').symm
  have hk : ContDiffAt ℝ k (fun q : QuotientPoint × Space3 => D.k q.1) p :=
    ((D.chart.2.2.1 k).2.1.contDiffAt (D.chart.1.mem_nhds hp)).comp p contDiffAt_fst
  have hVq : ContDiffAt ℝ k (fun q : QuotientPoint × Space3 => D.V q.1) p :=
    hV.comp p contDiffAt_fst
  have hL : ContDiffAt ℝ k (seedRicciLapse D v) p :=
    (flatRicci_metricPair_contDiffAt hEntry (hFrame (1,0)) (hFrame (0,1))).neg.div hk
      (D.chart.2.2.2 p.1 hp).1.ne'
  refine ⟨hL, ?_, fun i => ?_⟩
  · exact (((contDiffAt_snd.comp p contDiffAt_fst).neg.mul
      (flatRicci_metricPair_contDiffAt hEntry (hFrame (1,0)) (hFrame (1,0)))).div hk
      (D.chart.2.2.2 p.1 hp).1.ne').sub (hVq.mul hL)
  · have hS : ContDiffAt ℝ k (fun q : QuotientPoint × Space3 =>
        axis i - ⟪q.2,axis i⟫_ℝ • q.2) p :=
      contDiffAt_const.sub ((contDiffAt_snd.inner ℝ contDiffAt_const).smul contDiffAt_snd)
    have hqR := hq.snd.of_le (show (k:ℕ∞ω) ≤ (k:ℕ∞ω)+1 by simp)
    have hAng : ContDiffAt ℝ k (fun q : QuotientPoint × Space3 =>
        polarFrame D.q q.1 q.2 0 (axis i)) p := by
      simp only [polarFrame,map_zero,zero_add]
      exact (contDiffAt_const (c := (0 : ℝ))).prodMk (hqR.smul hS)
    exact (flatRicci_metricPair_contDiffAt hEntry (hFrame (1,0)) hAng).neg

theorem seedSphere_chart_fields
    (D : Diamond e b z) (v : Metric4) (O : Space3 ≃ₗᵢ[ℝ] Space3) {p : Four}
    (hp : base p ∈ D.patch) :
    let K := pullMetric (flatRicci_chart D.q O) v p
    let m := seedSphereShift D v
    let B := seedSphereBlock D v
    K 0 1 = -D.k (base p) * seedRicciLapse D v (flatRicciChartCut O p) ∧
    (∀ j, j = 2 ∨ j = 3 → K 0 j = -flatRicciCovectorChart O m j p) ∧
    (∀ i j, i = 2 ∨ i = 3 → j = 2 ∨ j = 3 →
      K i j = (base p).2^2 * flatRicciBlockChart O B i j p) := by
  intro K m B
  let a := base p
  let n := O (stereo p)
  let t (i : Index) := O (stereoTangent i p)
  let F := flatRicci_screen (D.q a).2 n
  let M := v (radialMap D.q a n)
  let w := polarFrame D.q a n (1,0) 0
  have hr : a.2 ≠ 0 := (D.chart.2.2.2 a hp).2.1.ne'
  have hFrame := seedRicci_chart_derivative O
    ((D.chart.2.2.1 3).1.contDiffAt (D.chart.1.mem_nhds hp))
  have hPair (i j : Index) : K i j = metricPair M
      (polarFrame D.q a n (flatRicci_directions i) (t i))
      (polarFrame D.q a n (flatRicci_directions j) (t j)) := by
    simp only [K,M,a,n,t,pullMetric_eq,Matrix.of_apply,hFrame,flatRicci_chart_point]
  have hScreen (y : Space3) : polarFrame D.q a n 0 y = F y := by
    simp [F,polarFrame,flatRicci_screen_apply]
  have hZero (i : Index) (hi : i = 0 ∨ i = 1) : t i = 0 := by
    simp only [t,flatRicci_tangent_zero _ _ hi,map_zero]
  have hPure (i : Index) (hi : i = 2 ∨ i = 3) : flatRicci_directions i = 0 := by
    rcases hi with rfl | rfl <;> rfl
  have hRead (i : Axis) : m i (a,n) = -metricPair M w (F (axis i)) := by
    simp only [m,seedSphereShift,tangentMix,hScreen,M,w]
  have hBlock (i j : Axis) :
      B (a,n) i j = (a.2^2)⁻¹ * metricPair M (F (axis i)) (F (axis j)) := by
    simp only [B,seedSphereBlock,Matrix.smul_apply,smul_eq_mul,tangentBlock,Matrix.of_apply,hScreen,M]
  refine ⟨?_, ?_, ?_⟩
  · rw [hPair,hZero 0 (Or.inl rfl),hZero 1 (Or.inr rfl)]
    simp only [flatRicciChartCut,seedRicciLapse,show base p = a from rfl,show O (stereo p) = n from rfl,
      show flatRicci_directions 0 = (1,0) from rfl,show flatRicci_directions 1 = (0,1) from rfl]
    unfold M
    field_simp [(D.chart.2.2.2 a hp).1.ne']
  · intro j hj
    rw [hPair,hZero 0 (Or.inl rfl),hPure j hj,hScreen]
    change metricPair M w (F (t j)) = -(∑ i : Axis, t j i * m i (a,n))
    let f := (flatFaceMetricBilinear M w).comp F
    rw [← flatFaceMetricBilinear_apply]
    change f (t j) = _
    conv_lhs => rw [← flatFaceAxisExpansion (t j)]
    simp only [map_sum,map_smul,smul_eq_mul,f,ContinuousLinearMap.comp_apply,
      flatFaceMetricBilinear_apply,hRead,mul_neg,Finset.sum_neg_distrib,neg_neg]
  · intro i j hi hj
    rw [hPair,hPure i hi,hPure j hj,hScreen,hScreen]
    change metricPair M (F (t i)) (F (t j)) = a.2^2 *
      ∑ k : Axis, ∑ l : Axis, t i k * B (a,n) k l * t j l
    have hAng : metricPair M (F (t i)) (F (t j)) =
        ∑ k : Axis, ∑ l : Axis, t i k * metricPair M (F (axis k)) (F (axis l)) * t j l := by
      rw [← flatFaceMetricBilinear_apply]
      conv_lhs => rw [← flatFaceAxisExpansion (t i), ← flatFaceAxisExpansion (t j)]
      simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum,
        flatFaceMetricBilinear_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hAng,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [hBlock]; field_simp [hr]

theorem seedSphere_block_contDiffAt (D : Diamond e b z)
    (v : Metric4) {p : QuotientPoint × Space3} (hp : p.1 ∈ D.patch)
    {k : ℕ} (hv : ContDiffAt ℝ k v (radialMap D.q p.1 p.2)) (i j : Axis) :
    ContDiffAt ℝ k (fun z => seedSphereBlock D v z i j) p := by
  have hr : p.1.2 ≠ 0 := (D.chart.2.2.2 p.1 hp).2.1.ne'
  have hq := ((D.chart.2.2.1 k).1.contDiffAt (D.chart.1.mem_nhds hp)).comp p contDiffAt_fst
  have hmap : ContDiffAt ℝ k (fun z : QuotientPoint × Space3 => radialMap D.q z.1 z.2) p :=
    hq.fst.prodMk (hq.snd.smul contDiffAt_snd)
  have hEntry (a l : Index) :
      ContDiffAt ℝ k (fun z : QuotientPoint × Space3 => v (radialMap D.q z.1 z.2) a l) p := by
    have he : ContDiffAt ℝ k (fun z : Four => v z a l) (radialMap D.q p.1 p.2) :=
      QG.Scalar.Geometry.ADM.contDiffAt_metric_iff.mp hv a l
    exact he.comp p hmap
  have hFrame (a : Axis) : ContDiffAt ℝ k (fun z : QuotientPoint × Space3 =>
      polarFrame D.q z.1 z.2 0 (axis a)) p := by
    have hS : ContDiffAt ℝ k (fun z : QuotientPoint × Space3 =>
        axis a - ⟪z.2,axis a⟫_ℝ • z.2) p :=
      contDiffAt_const.sub ((contDiffAt_snd.inner ℝ contDiffAt_const).smul contDiffAt_snd)
    let F (z : QuotientPoint × Space3) : Space3 := (D.q z.1).2 • (axis a - ⟪z.2,axis a⟫_ℝ • z.2)
    have hF : ContDiffAt ℝ k F p := hq.snd.smul hS
    simp only [polarFrame,map_zero,zero_add]
    exact (contDiffAt_const (c := (0 : ℝ))).prodMk hF
  have hR : ContDiffAt ℝ k (fun z : QuotientPoint × Space3 => (z.1.2^2)⁻¹) p :=
    ((contDiffAt_snd.comp p contDiffAt_fst).pow 2).inv (pow_ne_zero 2 hr)
  simp only [seedSphereBlock,Matrix.smul_apply,smul_eq_mul,QG.Canonical.Null.tangentBlock,Matrix.of_apply]
  exact hR.mul (flatRicci_metricPair_contDiffAt hEntry (hFrame i) (hFrame j))

theorem seedSphere_tangentBlock_tt (D : Diamond e b z) (v : Metric4)
    {a : QuotientPoint} (ha : a ∈ D.patch) {n : Space3} (hn : ‖n‖ = 1)
    (hSym : (v (radialMap D.q a n)).IsSymm) (hBondi : Bondi D v) :
    TTproject n (tangentBlock D v a n) = tangentBlock D v a n := by
  let B := tangentBlock D v a n
  let M := v (radialMap D.q a n)
  let w := fun i : Axis => n i
  let F := flatRicci_screen (D.q a).2 n
  have hF (i : Axis) : polarFrame D.q a n 0 (axis i) = F (axis i) := by
    simp [F,flatRicci_screen_apply,polarFrame]
  have hB (i j : Axis) : B i j = metricPair M (F (axis i)) (F (axis j)) := by
    simp only [B,tangentBlock,Matrix.of_apply,hF,M]
  have hBv : B *ᵥ w = 0 := by
    ext i
    let l := (flatFaceMetricBilinear M (F (axis i))).comp F
    have hTerm (j : Axis) : B i j * w j = l (w j • axis j) := by
      rw [hB,map_smul]
      simp only [l, ContinuousLinearMap.comp_apply, flatFaceMetricBilinear_apply,smul_eq_mul,mul_comm]
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    simp only [hTerm, ← map_sum]
    change l (∑ j : Axis, n j • axis j) = 0
    rw [flatFaceAxisExpansion]
    have hFn : F n = 0 := by
      rw [flatRicci_screen_apply,real_inner_self_eq_norm_sq,hn]
      norm_num
    simp [l,hFn]
  have hBB : Bᵀ = B := by
    ext i j
    rw [transpose_apply,hB,hB,metricPair_comm_of_symmetric hSym]
  have hvB : w ᵥ* B = 0 := by rw [← Matrix.mulVec_transpose,hBB,hBv]
  have hPB : Project n * B = B := by
    rw [project_as_rank_one n hn, sub_mul, one_mul, vecMulVec_mul]
    change B - vecMulVec w (w ᵥ* B) = B
    rw [hvB]
    simp
  have hBP : B * Project n = B := by
    rw [← project_transpose n hn, ← hBB, ← transpose_mul]
    exact congrArg Matrix.transpose hPB
  have hTrace : B.trace = 0 := (hBondi a ha n hn).2.2
  change TTproject n B = B
  simp [TTproject,hPB,hBP,hTrace]

theorem seedSphere_block_screen (D : Diamond e b z) (v : Metric4)
    {a : QuotientPoint} (ha : a ∈ D.patch) {n : Space3} (hn : ‖n‖ = 1)
    (hSym : (v (radialMap D.q a n)).IsSymm) (hBondi : Bondi D v) :
    (seedSphereBlock D v (a,n))ᵀ = seedSphereBlock D v (a,n) ∧
      TTproject n (seedSphereBlock D v (a,n)) = seedSphereBlock D v (a,n) := by
  constructor
  · ext i j
    simp only [seedSphereBlock,Matrix.transpose_apply,Matrix.smul_apply,
      tangentBlock,Matrix.of_apply]
    rw [metricPair_comm_of_symmetric hSym]
  · change flatRicci_TTlinear n (_ • _) = _
    rw [map_smul]
    change (a.2^2)⁻¹ • TTproject n (tangentBlock D v a n) = _
    rw [seedSphere_tangentBlock_tt D v ha hn hSym hBondi]
    rfl

theorem seedSphere_shift_normal (D : Diamond e b z) (v : Metric4)
    (a : QuotientPoint) {n : Space3} (hn : ‖n‖ = 1) :
    (∑ i : Axis, n i * seedSphereShift D v i (a,n)) = 0 := by
  let F := flatRicci_screen (D.q a).2 n
  let f := (flatFaceMetricBilinear (v (radialMap D.q a n)) (polarFrame D.q a n (1,0) 0)).comp F
  have hScreen (i : Axis) : polarFrame D.q a n 0 (axis i) = F (axis i) := by
    simp [F,flatRicci_screen_apply,polarFrame]
  have he (i : Axis) : n i * seedSphereShift D v i (a,n) = -f (n i • axis i) := by
    simp only [seedSphereShift,tangentMix,hScreen,map_smul,f,ContinuousLinearMap.comp_apply,
      flatFaceMetricBilinear_apply,smul_eq_mul,mul_neg]
  simp only [he,Finset.sum_neg_distrib,← map_sum,flatFaceAxisExpansion]
  have hnF : F n = 0 := by
    rw [flatRicci_screen_apply,real_inner_self_eq_norm_sq,hn]
    norm_num
  simp [f,hnF]

end QG.Scalar.Laboratory
