import QG.Scalar.Fields.Peierls.WaitGaugeSpatialJet
import QG.Scalar.Fields.Peierls.WaitGaugePullbackTangent
import QG.Scalar.Fields.Peierls.WaitBoundaryParameter
import QG.Scalar.Integration.Charts.GaugeMomentumAlignment
import QG.Scalar.Integration.Charts.ProperFrozenTransverse

/-! Realize an infinitesimal gauge slice as a positively oriented local ADM evolution. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

set_option maxHeartbeats 1000000

open ScalarModel QG.Canonical.ProperChange QG.Scalar.Geometry.Gauge QG.Scalar.Integration

open private posDef_of_eventually_symmetric from QG.Scalar.Fields.Peierls.WaitBoundaryParameter

private def gaugeChartDevelopment (B : Development) (f : Four → Four) : Development :=
  (pullMetric f B.1, B.2 ∘ f)

private theorem continuousAt_jacobian_of_smooth {f : Four → Four} {x : Four}
    (hf : ContDiffAt ℝ 2 f x) : ContinuousAt (jacobian f) x := by
  have h := hf.fderiv_right (m := 1) (by norm_num)
  refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
  have he := (coordinate i).continuous.continuousAt.comp
    ((h.clm_apply (contDiffAt_const (c := unit4 j))).continuousAt)
  simpa only [Function.comp_def, jacobian, matrixOf_apply, coordinate_apply] using he

private theorem regularGaugeChart {B : Development} {S T : Set Four}
    (hS : IsOpen S) (hT : IsOpen T) (hB : RegularOn B S)
    {f : Four → Four} (hf : ∀ n : ℕ, ContDiffOn ℝ n f T) (hMap : MapsTo f T S)
    {x : Four} (hx : x ∈ T) (hJ : 0 < (jacobian f x).det)
    (hPos : (spatialBlock (pullMetric f B.1 x)).PosDef) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ T ∧
      (∀ q ∈ U, 0 < (jacobian f q).det) ∧
      RegularOn (gaugeChartDevelopment B f) U := by
  let A := gaugeChartDevelopment B f
  have hMetric (n : ℕ) (p : Four) (hp : p ∈ T) : ContDiffAt ℝ n A.1 p :=
    QG.Scalar.Geometry.pullMetric_smoothAt ((hf (n+1)).contDiffAt (hT.mem_nhds hp))
      (QG.Scalar.Geometry.ADM.contDiffAt_metric_iff.mpr fun i j =>
        (hB.metric i j n).contDiffAt (hS.mem_nhds (hMap hp)))
  have hSym (p : Four) (hp : p ∈ T) : (A.1 p).IsSymm := by
    change (pullMetric f B.1 p)ᵀ = pullMetric f B.1 p
    simp only [pullMetric, Matrix.transpose_mul, Matrix.transpose_transpose,
      (hB.signature _ (hMap hp)).1.eq, Matrix.mul_assoc]
  have hCont : ContinuousAt (fun p => spatialBlock (A.1 p)) x :=
    continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
      ((QG.Scalar.Geometry.ADM.contDiffAt_metric_iff.mp (hMetric 1 x hx)) i.succ j.succ).continuousAt
  have hNear : ∀ᶠ p in 𝓝 x, p ∈ T := hT.mem_nhds hx
  have hP := ProperGauge.posDef_eventually hCont hPos
    (hNear.mono fun p hp => (hSym p hp).submatrix Fin.succ)
  have hD := (continuous_id.matrix_det.continuousAt.comp
    (continuousAt_jacobian_of_smooth ((hf 2).contDiffAt (hT.mem_nhds hx)))).eventually
      (Ioi_mem_nhds hJ)
  obtain ⟨U,hU,hUopen,hxU⟩ := mem_nhds_iff.mp (hP.and (hD.and (hT.mem_nhds hx)))
  have hUT : U ⊆ T := fun _ hq => (hU hq).2.2
  have hUJ (p : Four) (hp : p ∈ U) : 0 < (jacobian f p).det := (hU hp).2.1
  refine ⟨U,hUopen,hxU,hUT,hUJ,⟨?_,?_,?_⟩⟩
  · intro i j n p hp
    exact ((QG.Scalar.Geometry.ADM.contDiffAt_metric_iff.mp (hMetric n p (hUT hp))) i j).contDiffWithinAt
  · intro n
    exact (hB.scalar n).comp ((hf n).mono hUT) (fun _ hp => hMap (hUT hp))
  · intro p hp
    refine ⟨hSym p (hUT hp),(hU hp).1,?_⟩
    change (pullMetric f B.1 p).det < 0
    rw [pullMetric, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (hUJ p hp)
      (hB.signature _ (hMap (hUT hp))).2.2) (hUJ p hp)

private def gaugeOffsetPoint (t b : ℝ) (q : Four) : Four :=
  (t + b*q.1, q.2)

private def gaugeOffsetChart (X : Four → Four) (t b : ℝ) (q : Four) : Four :=
  affineGaugeMap X q.1 (gaugeOffsetPoint t b q)

private theorem gaugeOffsetChart_smoothOn {X : Four → Four} {S : Set Four}
    (hX : ContDiffOn ℝ ∞ X S) (t b : ℝ) :
    ContDiffOn ℝ ∞ (gaugeOffsetChart X t b) (gaugeOffsetPoint t b ⁻¹' S) := by
  have hP : ContDiff ℝ ∞ (gaugeOffsetPoint t b) :=
    (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd
  exact hP.contDiffOn.add (contDiff_fst.contDiffOn.smul (hX.comp hP.contDiffOn (fun _ h => h)))

private theorem gaugeOffsetChart_slice_zero (X : Four → Four) (t b : ℝ) (y : Space3) :
    gaugeOffsetChart X t b (0,y) = (t,y) := by
  simp [gaugeOffsetChart, affineGaugeMap, gaugeOffsetPoint]

private theorem gaugeOffset_time_col {X : Four → Four} {t b : ℝ} {y : Space3}
    (hX : DifferentiableAt ℝ X (t,y)) (a : Index) :
    jacobian (gaugeOffsetChart X t b) (0,y) a 0 = at4 ((b,0) + X (t,y)) a := by
  let L : Four →L[ℝ] Four :=
    (b • ContinuousLinearMap.fst ℝ ℝ Space3).prod (ContinuousLinearMap.snd ℝ ℝ Space3)
  have hP : HasFDerivAt (gaugeOffsetPoint t b) L (0,y) :=
    ((hasFDerivAt_fst (p := (0,y))).const_mul b |>.const_add t).prodMk (hasFDerivAt_snd (p := (0,y)))
  have hComp : DifferentiableAt ℝ (X ∘ gaugeOffsetPoint t b) (0,y) :=
    hX |> fun h => (by
      apply DifferentiableAt.comp _ _ hP.differentiableAt
      simpa [gaugeOffsetPoint] using h)
  have hF := hP.add (hasFDerivAt_fst (p := (0,y)) |>.smul hComp.hasFDerivAt)
  change HasFDerivAt (gaugeOffsetChart X t b) _ (0,y) at hF
  rw [jacobian, matrixOf_apply, hF.fderiv]
  congr 1
  simp [L, unit4, gaugeOffsetPoint]


private theorem affineGaugeChart_joint {B : Development} {S : Set Four}
    (hS : IsOpen S) (hB : RegularOn B S) {X : Four → Four}
    (hX : ContDiffOn ℝ ∞ X S) {z : ℝ × Four} (hz : z.2 ∈ S)
    (hImg : affineGaugeMap X z.1 z.2 ∈ S) :
    (∀ (n : ℕ) i j, ContDiffAt ℝ n
      (fun p : ℝ × Four => (gaugeChartDevelopment B (affineGaugeMap X p.1)).1 p.2 i j) z) ∧
    (∀ n : ℕ, ContDiffAt ℝ n
      (fun p : ℝ × Four => (gaugeChartDevelopment B (affineGaugeMap X p.1)).2 p.2) z) ∧
    ContinuousAt (fun p : ℝ × Four => jacobian (affineGaugeMap X p.1) p.2) z := by
  let U (p : ℝ × Four) := affineGaugeMap X p.1 p.2
  let J (p : ℝ × Four) := jacobian (affineGaugeMap X p.1) p.2
  have hX' : ContDiffAt ℝ ∞ X z.2 := hX.contDiffAt (hS.mem_nhds hz)
  have hU : ContDiffAt ℝ ∞ U z :=
    contDiffAt_snd.add (contDiffAt_fst.smul (hX'.comp z contDiffAt_snd))
  have hJ (i j : Index) : ContDiffAt ℝ ∞ (fun p => J p i j) z := by
    have hD := (coordinate i).contDiff.contDiffAt.comp z
      (((hX'.fderiv_right (m := ∞) (by simp)).clm_apply
        (contDiffAt_const (c := unit4 j))).comp z contDiffAt_snd)
    have he := (contDiffAt_const (c := (1 : Tensor) i j)).add (contDiffAt_fst.mul hD)
    refine he.congr_of_eventuallyEq ?_
    have hNear : ∀ᶠ p : ℝ × Four in 𝓝 z, p.2 ∈ S :=
      continuousAt_snd.eventually (hS.mem_nhds hz)
    filter_upwards [hNear] with p hp
    have hx := (hX.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)
    simpa only [J, Function.comp_apply, coordinate_apply, jacobian, matrixOf_apply] using
      (jacobian_affineGaugeMap hx p.1 i j)
  refine ⟨?_,?_,continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (hJ i j).continuousAt⟩
  · intro n i j
    change ContDiffAt ℝ n (fun p => ((J p)ᵀ * B.1 (U p) * J p) i j) z
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiffAt.sum fun a _ => (ContDiffAt.sum fun b _ =>
      ((hJ b i).of_le (by simp)).mul
        (((hB.metric b a n).contDiffAt (hS.mem_nhds hImg)).comp z (hU.of_le (by simp)))).mul
        ((hJ a j).of_le (by simp))
  · intro n
    exact ((hB.scalar n).contDiffAt (hS.mem_nhds hImg)).comp z (hU.of_le (by simp))


/-- Normal and tangential components of a spacetime displacement on the ADM slice. -/
def gaugeSmearingAt (B : Development) (X : Four → Four) (t : ℝ) : Potentials :=
  ⟨fun y => (X (t,y)).1 * lapseOf (B.1 (t,y)),
    fun i y => (X (t,y)).2 i + (X (t,y)).1 * shiftOf (B.1 (t,y)) i⟩

private theorem gaugeOffsetInitialData {B : Development} {S : Set Four}
    (hS : IsOpen S) (hB : RegularOn B S) {X : Four → Four}
    (hX : ContDiffOn ℝ ∞ X S) {t b : ℝ} {y : Space3} (hy : (t,y) ∈ S)
    (hb : 0 < b + (X (t,y)).1) :
    let A := gaugeChartDevelopment B (gaugeOffsetChart X t b)
    let m := gaugeSmearingAt B X t
    let m₀ := sliceCoordinateMultipliers B t
    (spatialBlock (A.1 (0,y)) = spatialBlock (B.1 (t,y))) ∧
    ((sliceCoordinateMultipliers A 0).u y = (m.u + b • m₀.u) y) ∧
    (∀ i, (sliceCoordinateMultipliers A 0).Y i y = (m.Y + b • m₀.Y) i y) ∧
    scalarPi A (0,y) = scalarPi B (t,y) := by
  let f := gaugeOffsetChart X t b
  let A := gaugeChartDevelopment B f
  let J := jacobian f (0,y)
  have hP : gaugeOffsetPoint t b (0,y) ∈ S := by simpa [gaugeOffsetPoint] using hy
  have hO : IsOpen (gaugeOffsetPoint t b ⁻¹' S) :=
    hS.preimage ((continuous_const.add (continuous_const.mul continuous_fst)).prodMk continuous_snd)
  have hFS := ((gaugeOffsetChart_smoothOn hX t b).contDiffAt (hO.mem_nhds hP)).of_le
    (by simp : (2 : ℕ∞ω) ≤ ∞)
  have hX₀ := (hX.contDiffAt (hS.mem_nhds hy)).differentiableAt (by simp)
  have hCol := (admJacobian_sameSlice (f := f) (t := 0) (t' := t) hFS
    (Filter.Eventually.of_forall (gaugeOffsetChart_slice_zero X t b))).1
  have hTime : 0 < J 0 0 := by
    change 0 < jacobian f (0,y) 0 0
    rw [gaugeOffset_time_col hX₀]
    exact hb
  have hQ : f (0,y) = (t,y) := gaugeOffsetChart_slice_zero X t b y
  have hM : A.1 (0,y) = Jᵀ * B.1 (t,y) * J := by
    change Jᵀ * B.1 (f (0,y)) * J = _
    rw [hQ]
  have hSig := hB.signature _ hy
  have hData := gaugeOffset_pullMetric_adm hCol hTime hSig.2.1
  have hScalar : (fun i => d4 A.2 i (0,y)) = Jᵀ *ᵥ (fun i => d4 B.2 i (t,y)) := by
    have hD := ((hB.scalar 1).contDiffAt (hS.mem_nhds hy)).differentiableAt_one
    have hD' : DifferentiableAt ℝ B.2 (f (0,y)) := hQ.symm ▸ hD
    funext i
    change d4 (B.2 ∘ f) i (0,y) = _
    rw [d4_chain hD' (hFS.differentiableAt two_ne_zero) i, hQ]
    rfl
  have hPi := gaugeOffset_pullback_scalarPi hCol hTime hSig.1 hSig.2.1 hSig.2.2 hM hScalar
  refine ⟨?_,?_,?_,hPi⟩
  · rw [hM]
    exact hData.1
  · change lapseOf (A.1 (0,y)) = _
    rw [hM, hData.2.1]
    rw [gaugeOffset_time_col hX₀]
    simp only [at4, Fin.cases_zero, Prod.fst_add, gaugeSmearingAt, sliceCoordinateMultipliers,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · intro i
    change shiftOf (A.1 (0,y)) i = _
    rw [hM, hData.2.2 i]
    rw [gaugeOffset_time_col hX₀, gaugeOffset_time_col hX₀]
    simp only [at4, Fin.cases_zero, Fin.cases_succ, Prod.fst_add, Prod.snd_add,
      zero_add, gaugeSmearingAt, sliceCoordinateMultipliers,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring


private theorem gaugeChart_momentum_smooth {B : Development} {S : Set Four}
    (hS : IsOpen S) (hB : RegularOn B S) {p : Four} (hp : p ∈ S)
    (c : Constants) (i j : Axis) :
    DifferentiableAt ℝ (fun q => densitized c B.1 q i j) p := by
  let D : ℝ → Development := fun _ => B
  have hg (n : ℕ) (a b : Index) : ContDiffAt ℝ n (fun z : ℝ × Four => (D z.1).1 z.2 a b) (0,p) :=
    ((hB.metric a b n).contDiffAt (hS.mem_nhds hp)).comp (0,p) contDiffAt_snd
  have hφ (n : ℕ) : ContDiffAt ℝ n (fun z : ℝ × Four => (D z.1).2 z.2) (0,p) :=
    ((hB.scalar n).contDiffAt (hS.mem_nhds hp)).comp (0,p) contDiffAt_snd
  have hSig := hB.signature p hp
  have h := ((admMomentum_smoothAt (c := c) (n := 1) hg hφ hSig.2.1.det_pos hSig.2.2).1 i j).comp p
    (show ContDiffAt ℝ 1 (fun q : Four => ((0 : ℝ),q)) p from contDiffAt_const.prodMk contDiffAt_id)
  exact h.differentiableAt_one

private theorem gaugeOffsetMomentum_evolution {B : Development} {S : Set Four}
    (hS : IsOpen S) (hB : RegularOn B S) {X : Four → Four}
    (hX : ContDiffOn ℝ ∞ X S) {t b : ℝ} {r : Space3} (hr : (t,r) ∈ S)
    (hb : 0 < b + (X (t,r)).1) (c : Constants)
    (hEin : ∀ q ∈ S, fieldEq c B.1 B.2 q = 0)
    (hC : QG.Geometry.SpatialSimilarity.scalarResidual c
      (sliceFields c (sliceData c B t)) slicePotentials r = 0)
    (i j : Axis) :
    let A := gaugeChartDevelopment B (gaugeOffsetChart X t b)
    let m := gaugeSmearingAt B X t
    let m₀ := sliceCoordinateMultipliers B t
    ∃ U, IsOpen U ∧ (0,r) ∈ U ∧ MapsTo (gaugeOffsetChart X t b) U S ∧
      ContDiffOn ℝ 2 (gaugeOffsetChart X t b) U ∧
      (∀ q ∈ U, 0 < (jacobian (gaugeOffsetChart X t b) q).det) ∧
      RegularOn A U ∧ HasDerivAt (fun a => densitized c A.1 (a,r) i j)
      ((sliceGenerator c (sliceData c B t) m).2.1 r i j +
        b * (sliceGenerator c (sliceData c B t) m₀).2.1 r i j) 0 := by
  intro A m m₀
  let f := gaugeOffsetChart X t b
  let T := gaugeOffsetPoint t b ⁻¹' S
  let x : Four := (0,r)
  let p : Four := (t,r)
  have hMapPoint : f x = p := gaugeOffsetChart_slice_zero X t b r
  let D := sliceData c B t
  have hT : IsOpen T :=
    hS.preimage ((continuous_const.add (continuous_const.mul continuous_fst)).prodMk continuous_snd)
  have hxT : x ∈ T := by simpa [x,T,gaugeOffsetPoint] using hr
  have hf (n : ℕ) : ContDiffOn ℝ n f T := (gaugeOffsetChart_smoothOn hX t b).of_le (by simp)
  let T' := T ∩ f ⁻¹' S
  have hT' : IsOpen T' := (hf 1).continuousOn.isOpen_inter_preimage hT hS
  have hxT' : x ∈ T' := ⟨hxT,show f x ∈ S by rw [hMapPoint]; exact hr⟩
  have hX₀ := (hX.contDiffAt (hS.mem_nhds hr)).differentiableAt (by simp)
  have hCols := (admJacobian_sameSlice ((hf 2).contDiffAt (hT.mem_nhds hxT))
    (Filter.Eventually.of_forall (gaugeOffsetChart_slice_zero X t b))).1
  have hTime : 0 < (jacobian f x).det := by
    rw [gaugeOffsetJacobian_det hCols, gaugeOffset_time_col hX₀]
    exact hb
  have hInit := gaugeOffsetInitialData hS hB hX hr hb
  have hPos : (spatialBlock (A.1 x)).PosDef := hInit.1.symm ▸ (hB.signature _ hr).2.1
  obtain ⟨U,hU,hxU,hUT',hUdet,hUA⟩ := regularGaugeChart hS hT' hB
    (fun n => (hf n).mono inter_subset_left) (fun _ hq => hq.2) hxT' hTime hPos
  have hSolve : fieldEq c A.1 A.2 x = 0 := by
    change fieldEq c (pullMetric f B.1) (B.2 ∘ f) x = 0
    exact QG.Scalar.Geometry.fieldEq_pullback_on hU hS hxU (hUT' hxU).2
      ((hf 3).mono (hUT'.trans inter_subset_left))
      (QG.Scalar.Geometry.contDiffOn_metric_of_entries hS (fun a b => hB.metric a b 2))
      (hB.scalar 2) (fun q hq => (hB.signature q hq).1.eq)
      (isUnit_iff_ne_zero.mpr hTime.ne') (isUnit_iff_ne_zero.mpr
        (hB.signature _ (hUT' hxU).2).2.2.ne) (hEin _ (hUT' hxU).2)
  have hBnear : ∀ᶠ y in 𝓝 r, (t,y) ∈ S :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually (hS.mem_nhds hr)
  have hbnear : ∀ᶠ y in 𝓝 r, 0 < b + (X (t,y)).1 :=
    (continuousAt_const.add ((hX₀.continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt).fst)).eventually (Ioi_mem_nhds hb)
  have hNear : ∀ᶠ y in 𝓝 r,
      (spatialBlock (A.1 (0,y)) = spatialBlock (B.1 (t,y))) ∧
      ((sliceCoordinateMultipliers A 0).u y = (m.u + b • m₀.u) y) ∧
      (∀ i, (sliceCoordinateMultipliers A 0).Y i y = (m.Y + b • m₀.Y) i y) ∧
      scalarPi A (0,y) = scalarPi B (t,y) := by
    filter_upwards [hBnear,hbnear] with y hy hs
    exact gaugeOffsetInitialData hS hB hX hy hs
  have hP : (sliceData c A 0).2.1 =ᶠ[𝓝 r] D.2.1 := by
    have hUnear : ∀ᶠ y in 𝓝 r, (0,y) ∈ U :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually (hU.mem_nhds hxU)
    filter_upwards [hBnear,hUnear] with y hy hyU
    exact admDensitized_sameSlice_on c hU hS hUA hB hyU
      (show f (0,y) ∈ S by
        rw [show f (0,y) = (t,y) from gaugeOffsetChart_slice_zero X t b y]
        exact hy)
      ((hf 2).mono (hUT'.trans inter_subset_left)) Filter.EventuallyEq.rfl
      (Filter.Eventually.of_forall (gaugeOffsetChart_slice_zero X t b))
      (gaugeOffsetJacobian_det
        (admJacobian_sameSlice (((hf 2).contDiffAt (hT.mem_nhds ((hUT' hyU).1))))
          (Filter.Eventually.of_forall (gaugeOffsetChart_slice_zero X t b))).1 ▸ hUdet _ hyU)
  have hh : (sliceData c A 0).1 =ᶠ[𝓝 r] D.1 := hNear.mono fun _ h => h.1
  have hφ : (sliceData c A 0).2.2.1 =ᶠ[𝓝 r] D.2.2.1 :=
    Filter.Eventually.of_forall fun y => congrArg B.2 (gaugeOffsetChart_slice_zero X t b y)
  have hπ : (sliceData c A 0).2.2.2 =ᶠ[𝓝 r] D.2.2.2 := hNear.mono fun _ h => h.2.2.2
  have hAc := (sliceScalarResidual_congr_at c hh hP hφ hπ).trans hC
  have hd := admDevelopment_momentum_evolution c hU hUA hxU hSolve
    (gaugeChart_momentum_smooth hU hUA hxU c) hAc i j
  have hM := sliceGenerator_momentum_congr_at (n := ⟨m.u + b • m₀.u,m.Y + b • m₀.Y⟩)
    c hh hP hφ hπ (hNear.mono fun _ h => h.2.1) (fun k => hNear.mono fun _ h => h.2.2.1 k)
  change HasDerivAt _ ((sliceGenerator c (sliceData c A 0) (sliceCoordinateMultipliers A 0)).2.1 r i j) 0 at hd
  rw [hM] at hd
  have hR := admDevelopment_regular hS hB hr
  have hI : ContDiffAt ℝ 2 (fun y : Space3 => (t,y)) r := contDiffAt_const.prodMk contDiffAt_id
  have hN : ContDiffAt ℝ 2 m₀.u r := hR.lapse.comp r hI
  have hV (k : Axis) : DifferentiableAt ℝ (m₀.Y k) r :=
    ((hR.shift k).comp r hI).differentiableAt two_ne_zero
  have hXt : ContDiffAt ℝ 2 (fun y => X (t,y)) r :=
    (((hX.contDiffAt (hS.mem_nhds hr)).of_le (by simp)).comp r hI)
  have hm : ContDiffAt ℝ 2 m.u r := hXt.fst.mul hN
  have hmY (k : Axis) : DifferentiableAt ℝ (m.Y k) r := by
    have hcoord := ((coordinate k.succ).contDiff.contDiffAt.comp r hXt).differentiableAt two_ne_zero
    exact hcoord.add ((hXt.fst.differentiableAt two_ne_zero).mul (hV k))
  rw [sliceGenerator_momentum_add_at c D m ⟨b • m₀.u,b • m₀.Y⟩ r
    hm (hN.const_smul b) hmY (fun k => (hV k).const_smul b),
    sliceGenerator_momentum_scale_at] at hd
  exact ⟨U,hU,hxU,fun _ hq => (hUT' hq).2,
    (hf 2).mono (hUT'.trans inter_subset_left),hUdet,hUA,hd⟩


end QG.Scalar.Fields
