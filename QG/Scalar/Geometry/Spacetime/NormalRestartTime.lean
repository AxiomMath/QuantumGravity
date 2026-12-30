import QG.Scalar.Geometry.Spacetime.NormalIntervalReach
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The signed restart time constructed from a supplied smooth normal chart.
The input family must solve the actual connection spray. -/

noncomputable section
open Filter Set Matrix
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment QG.Scalar.Fields Gauge

set_option maxHeartbeats 1400000

/-- The negative squared interval in the initial-velocity variables of a
normal chart at the tip. -/
def normalSquaredInterval (A : Wait) (tip : Four) (L : Four → Four) (p : Four) : ℝ :=
  -metricPair (A.metric tip) (L p) (L p)

private theorem metricPair_neg_left (g : Tensor) (u w : Four) :
    metricPair g (-u) w = -metricPair g u w := by
  simp only [metricPair,← coordinate_apply,map_neg,mul_neg,neg_mul,Finset.sum_neg_distrib]

private theorem metricPair_neg_both (g : Tensor) (u : Four) : metricPair g (-u) (-u) = metricPair g u u := by
  simp only [metricPair,← coordinate_apply,map_neg,mul_neg,neg_mul,neg_neg]

private theorem normalSquaredInterval_contDiffOn {A : Wait} {tip : Four} {L : Four → Four}
    {W : Set Four} (hL : ContDiffOn ℝ ∞ L W) : ContDiffOn ℝ ∞ (normalSquaredInterval A tip L) W := by
  apply ContDiffOn.neg
  unfold metricPair
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro j _
  simp only [← coordinate_apply]
  exact (contDiffOn_const.mul ((coordinate i).contDiff.comp_contDiffOn hL)).mul
    ((coordinate j).contDiff.comp_contDiffOn hL)

/-- In a smooth normal chart the squared interval has the required signed
cone derivative and its positive points connect radially to the tip.
Consequently the signed smooth restart profile meets every time-separation
premise of the paired spacelike restart theorem. -/
theorem restartTimeSeparation_of_normal_chart {c : Constants} {A : Wait}
    (hA : MarkedCausalControl (c := c) A)
    (hADM : ∀ p : Four, p.1 ∈ A.times → ∃ (h : Mat3) (N : ℝ) (V : Space3),
      h.PosDef ∧ A.metric p = assemble h N (fun j => V j))
    {W : Set Four} (hW : IsOpen W) (hConv : CausallyConvexIn A W) (hWT : ∀ p ∈ W, p.1 ∈ A.times)
    {tip : Four} (hTip : tip.1 ∈ A.times) {sgn D : ℝ} (hD : 0 < D) (hSgn : sgn = 1 ∨ sgn = -1)
    (hSide : ∀ p ∈ W, (sgn = 1 ∧ p.1 < A.time) ∨ (sgn = -1 ∧ A.time < p.1))
    (hDate : ∀ p ∈ W, sgn*(p.1-tip.1) ≤ D)
    {V : Set Four} {J : Set ℝ} (hV : IsOpen V) (hJ : IsOpen J) (hConn : IsPreconnected J)
    {T : ℝ} (hT : 0 < T) (hTJ : Icc 0 T ⊆ J)
    {Z : Four × ℝ → Four × Four} (hZ : ContDiffOn ℝ ∞ Z (V ×ˢ J))
    (hIn : ∀ v ∈ V, ∀ t ∈ J, (Z (v,t)).1.1 ∈ A.times)
    (hGeod : ∀ v ∈ V, ∀ t ∈ J,
      HasDerivAt (fun t' => Z (v,t')) (geodesicSpray A.metric (Z (v,t))) t)
    (hInit : ∀ v ∈ V, Z (v,0) = (tip,v))
    {L : Four → Four} (hL : ContDiffOn ℝ ∞ L W) (hLV : MapsTo L W V)
    (hInv : ∀ p ∈ W, (Z (L p,T)).1 = p) :
    RestartTimeSeparation A W tip (signedRestartProfile tip sgn (normalSquaredInterval A tip L)) := by
  let U := A.times ×ˢ (univ : Set Space3)
  let ρ := normalSquaredInterval A tip L
  let E (v : Four) := (Z (v,T)).1
  have hU : IsOpen U := hA.solved.times_open.prod isOpen_univ
  have hUG (p : Four) (hp : p ∈ U) (i j : Index) : DifferentiableAt ℝ (fun q => A.metric q i j) p :=
    ((hA.solved.metric_smooth i j).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have hUS (p : Four) (hp : p ∈ U) : (A.metric p)ᵀ = A.metric p := by
    obtain ⟨h,N,V,hh,he⟩ := hADM p hp.1
    rw [he]
    exact ADM.assemble_symm h N _ (Matrix.isHermitian_iff_isSymm.mp hh.1)
  have hUD (p : Four) (hp : p ∈ U) : IsUnit (A.metric p).det :=
    isUnit_iff_ne_zero.mpr (hA.solved.margins p hp.1).2.2.ne
  have hZ2 : ContDiffOn ℝ 2 Z (V ×ˢ J) := hZ.of_le (by simp)
  have hJ0 := hTJ (left_mem_Icc.mpr hT.le)
  have hJT := hTJ (right_mem_Icc.mpr hT.le)
  have hGauss (v : Four) (hv : v ∈ V) (t : ℝ) (ht : t ∈ J) :=
    geodesic_endpoint_gauss hU hUS hUD hUG hV hJ hConn hJ0 hZ2
      (fun v hv t ht => ⟨hIn v hv t ht,mem_univ _⟩) hGeod hInit hv ht
  have hρ : ContDiffOn ℝ ∞ ρ W := normalSquaredInterval_contDiffOn hL
  have hTerminal (p : Four) (hp : p ∈ W) (hρp : 0 < ρ p) :
      let u := (Z (L p,T)).2
      metricPair (A.metric p) u u < 0 ∧
        ((0 < u.1 ∧ Reaches A.metric A.times tip p) ∨
          (u.1 < 0 ∧ Reaches A.metric A.times p tip)) := by
    intro u
    let f (t : ℝ) := (Z (L p,t)).1
    let v (t : ℝ) := (Z (L p,t)).2
    have hf : ContDiffOn ℝ 1 f J := hZ.fst.of_le (by simp) |>.comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ ht => ⟨hLV hp,ht⟩)
    have hv : ContinuousOn v (Icc 0 T) := hZ.snd.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hLV hp,hTJ ht⟩)
    have hNorm (t : ℝ) (ht : t ∈ J) : metricPair (A.metric (f t)) (v t) (v t) < 0 :=
      (hGauss (L p) (hLV hp) t ht).1.trans_lt (neg_pos.mp hρp)
    have h := timelike_curve_reaches hA.speed_bound hJ hf hT.le hTJ hv
      (fun t ht => ⟨hIn _ (hLV hp) t (hTJ ht),(hGeod _ (hLV hp) t (hTJ ht)).fst,hNorm t (hTJ ht)⟩)
    have h0 : f 0 = tip := congrArg Prod.fst (hInit _ (hLV hp))
    have h1 : f T = p := hInv p hp
    exact ⟨by simpa only [h1] using hNorm T hJT,by simpa only [h0,h1] using h⟩
  have hRadialD (p : Four) (hp : p ∈ W) (w : Four) :
      fderiv ℝ ρ p w = -(2/T) * metricPair (A.metric p) (Z (L p,T)).2 w := by
    have hEO : ContDiffOn ℝ 2 E V := hZ2.fst.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun q hq => ⟨hq,hJT⟩)
    have hED := ((hEO.contDiffAt (hV.mem_nhds (hLV hp))).differentiableAt (by norm_num)).hasFDerivAt
    have hLD := ((hL.contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have hInvEv : E ∘ L =ᶠ[𝓝 p] id := Filter.mem_of_superset (hW.mem_nhds hp) hInv
    have hEq := ((hED.comp p hLD).congr_of_eventuallyEq hInvEv.symm).unique (hasFDerivAt_id p)
    have hInvD : fderiv ℝ E (L p) (fderiv ℝ L p w) = w := DFunLike.congr_fun hEq w
    have hPair := (hGauss (L p) (hLV hp) T hJT).2 (fderiv ℝ L p w)
    change metricPair (A.metric (E (L p))) (Z (L p,T)).2 (fderiv ℝ E (L p) (fderiv ℝ L p w)) = _ at hPair
    rw [hInvD,show E (L p) = p from hInv p hp] at hPair
    have hLine : HasDerivAt (fun a : ℝ => p+a • w) w 0 := by
      simpa only [id_eq,one_smul,zero_add] using
        (hasDerivAt_const (0 : ℝ) p).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const w)
    have hLine0 : p + (0 : ℝ) • w = p := by simp
    have hQ (i : Index) : HasDerivAt (fun a : ℝ => coordinate i (L (p+a • w)))
        (coordinate i (fderiv ℝ L p w)) 0 := by
      have h := ((coordinate i).hasFDerivAt (x := L p)).comp p hLD
      have h' : HasFDerivAt (coordinate i ∘ L) ((coordinate i).comp (fderiv ℝ L p))
          (p + (0 : ℝ) • w) := by rwa [hLine0]
      simpa only [Function.comp_def,ContinuousLinearMap.comp_apply] using h'.comp_hasDerivAt 0 hLine
    have hQ' (i : Index) : HasDerivAt (fun a : ℝ => at4 (L (p+a • w)) i)
        (at4 (fderiv ℝ L p w) i) 0 := by simpa only [coordinate_apply] using hQ i
    have hMetric (i j : Index) : HasDerivAt (fun a : ℝ => A.metric tip i j * at4 (L (p+a • w)) i *
        at4 (L (p+a • w)) j)
        (A.metric tip i j * at4 (fderiv ℝ L p w) i * at4 (L p) j +
          A.metric tip i j * at4 (L p) i * at4 (fderiv ℝ L p w) j) 0 := by
      simpa only [hLine0] using ((hQ' i).const_mul (A.metric tip i j)).fun_mul (hQ' j)
    have hSum := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hMetric i j).neg
    have hSum' : HasDerivAt (fun a : ℝ => ρ (p+a • w))
        (-(metricPair (A.metric tip) (fderiv ℝ L p w) (L p) +
          metricPair (A.metric tip) (L p) (fderiv ℝ L p w))) 0 := by
      simpa only [ρ,normalSquaredInterval,metricPair,Finset.sum_add_distrib,Pi.neg_def] using hSum
    have hSym : metricPair (A.metric tip) (fderiv ℝ L p w) (L p) =
        metricPair (A.metric tip) (L p) (fderiv ℝ L p w) := by
      unfold metricPair
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [(show (A.metric tip).IsSymm from hUS tip ⟨hTip,mem_univ _⟩).apply j i]
        ring
    have hρD := ((hρ.contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have hρD' : HasFDerivAt ρ (fderiv ℝ ρ p) (p+(0 : ℝ) • w) := by rwa [hLine0]
    rw [hSym] at hSum'
    have hComp : HasDerivAt (fun a : ℝ => ρ (p+a • w)) (fderiv ℝ ρ p w) 0 := by
      simpa only [Function.comp_def] using hρD'.comp_hasDerivAt 0 hLine
    rw [hComp.unique hSum',hPair]
    field_simp [hT.ne']
    ring
  refine restartTimeSeparation_of_signed_normal_interval hA hW hConv hWT hD hSgn hSide hDate hρ ?_ ?_
  · intro p hp hρp hdp w hw hc
    obtain ⟨hTim,hR⟩ := hTerminal p hp hρp
    let u := (Z (L p,T)).2
    obtain ⟨h,N,V,hh,he⟩ := hADM p (hWT p hp)
    rcases hSgn with hs | hs
    · have hDatePos : tip.1 < p.1 := sub_pos.mp (by simpa only [hs,one_mul] using hdp)
      have hu : 0 < u.1 := hR.elim And.left fun h =>
        (hDatePos.not_ge (reaches_of_speed_bound hA.speed_bound h.2).1).elim
      have hCross : metricPair (A.metric p) u w ≤ 0 := by
        rw [he] at hTim hc ⊢
        exact adm_metricPair_nonpos_of_future hh hu.le hw hTim.le hc
      rw [hRadialD p hp w,hs,one_mul]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (div_nonneg (by norm_num) hT.le)) hCross
    · have hDateNeg : p.1 < tip.1 := sub_pos.mp (by simpa only [hs,neg_one_mul,neg_sub] using hdp)
      have hu : u.1 < 0 := hR.elim (fun h =>
        (hDateNeg.not_ge (reaches_of_speed_bound hA.speed_bound h.2).1).elim) And.left
      have hCross : 0 ≤ metricPair (A.metric p) u w := by
        have hTim' : metricPair (A.metric p) (-u) (-u) ≤ 0 := by
          rw [metricPair_neg_both]
          exact hTim.le
        have hPair := adm_metricPair_nonpos_of_future hh (u := -u) (v := w)
          ((neg_nonneg.mpr hu.le : 0 ≤ -u.1)) hw (he ▸ hTim') (he ▸ hc)
        rw [← he,metricPair_neg_left,neg_nonpos] at hPair
        exact hPair
      rw [hRadialD p hp w,hs,neg_one_mul,← neg_mul,neg_neg]
      exact mul_nonneg (div_nonneg (by norm_num) hT.le) hCross
  · intro p hp hρp hdp
    have hR := (hTerminal p hp hρp).2
    rcases hSide p hp with ⟨hs,hpBelow⟩ | ⟨hs,hpAbove⟩
    · have hDatePos : tip.1 < p.1 := sub_pos.mp (by simpa only [hs,one_mul] using hdp)
      have hDirect : Reaches A.metric A.times tip p := hR.elim And.right fun h =>
        (hDatePos.not_ge (reaches_of_speed_bound hA.speed_bound h.2).1).elim
      exact subset_closure ⟨hWT p hp,Or.inr ⟨hpBelow.le,hDirect⟩⟩
    · have hDateNeg : p.1 < tip.1 := sub_pos.mp (by simpa only [hs,neg_one_mul,neg_sub] using hdp)
      have hDirect : Reaches A.metric A.times p tip := hR.elim (fun h =>
        (hDateNeg.not_ge (reaches_of_speed_bound hA.speed_bound h.2).1).elim) And.right
      exact subset_closure ⟨hWT p hp,Or.inl ⟨hpAbove.le,hDirect⟩⟩

/-- A jointly differentiable inverse normal endpoint map has a positive
normal squared interval back to the fixed point for sufficiently small
nonzero vertical tip displacements. The endpoint derivative at the diagonal
is a positive multiple of the identity in the vertical direction. -/
theorem eventually_vertical_normal_interval_pos {A : Wait} {p : Four}
    (hMetric : ∀ i j, ContinuousAt (fun q => A.metric q i j) p)
    (hVert : metricPair (A.metric p) (1,0) (1,0) < 0)
    {L : Four × Four → Four} (hL : DifferentiableAt ℝ L (p,p))
    (hDiag : ∀ᶠ q in 𝓝 p, L (q,q) = 0) {a : ℝ} (ha : 0 < a)
    (hEnd : fderiv ℝ L (p,p) (0,(1,0)) = a • ((1,0) : Four)) :
    ∀ᶠ ε : ℝ in 𝓝[≠] 0,
      0 < normalSquaredInterval A (p + ε • ((1,0) : Four))
        (fun q => L (p + ε • ((1,0) : Four),q)) p := by
  let e : Four := (1,0)
  let x (t : ℝ) := p+t • e
  let D := fderiv ℝ L (p,p)
  let v (t : ℝ) := L (x t,p)
  have hx0 : x 0 = p := by simp [x]
  have hxD : HasDerivAt x e 0 := by
    simpa only [x,id_eq,one_smul,zero_add] using
      (hasDerivAt_const (0 : ℝ) p).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const e)
  have hDiagD : HasDerivAt (fun t : ℝ => L (x t,x t)) (D (e,e)) 0 := by
    have hL' : HasFDerivAt L D (x 0,x 0) := by simpa only [hx0] using hL.hasFDerivAt
    exact hL'.comp_hasDerivAt 0 (hxD.prodMk hxD)
  have hXT : Tendsto x (𝓝 0) (𝓝 p) := hx0 ▸ hxD.continuousAt.tendsto
  have hDiagEv : (fun t : ℝ => L (x t,x t)) =ᶠ[𝓝 0] fun _ => (0 : Four) :=
    hXT.eventually hDiag
  have hD0 : D (e,e) = 0 := hDiagD.unique ((hasDerivAt_const (0 : ℝ) (0 : Four)).congr_of_eventuallyEq hDiagEv)
  have hDpos : D (0,e) = a • e := hEnd
  have hDneg : D (e,0) = (-a) • e := by
    have he : ((e,0) : Four × Four) + (0,e) = (e,e) := by simp
    have h := (D.map_add (e,0) (0,e)).symm.trans (congrArg D he)
    rw [hD0,hDpos] at h
    exact (eq_neg_of_add_eq_zero_left h).trans (by simp)
  have hV0 : v 0 = 0 := by simpa only [v,hx0] using hDiag.self_of_nhds
  have hVD : HasDerivAt v ((-a) • e) 0 := by
    have hL' : HasFDerivAt L D (x 0,p) := by simpa only [hx0] using hL.hasFDerivAt
    have h := hL'.comp_hasDerivAt 0 (hxD.prodMk (hasDerivAt_const (0 : ℝ) p))
    exact hDneg ▸ h
  have hNorm : Tendsto (fun t : ℝ => t⁻¹ • v t) (𝓝[≠] 0) (𝓝 ((-a) • e)) := by
    simpa only [zero_add,hV0,sub_zero] using hVD.tendsto_slope_zero
  have hScale (b : ℝ) (q u : Four) :
      metricPair (A.metric q) (b • u) (b • u) = b^2 * metricPair (A.metric q) u u := by
    simp only [metricPair,← coordinate_apply,map_smul,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hNegative : metricPair (A.metric p) ((-a) • e) ((-a) • e) < 0 :=
    (hScale (-a) p e).symm ▸ mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (neg_ne_zero.mpr ha.ne')) hVert
  have hLim : Tendsto x (𝓝[≠] 0) (𝓝 p) := hx0 ▸ hxD.continuousAt.continuousWithinAt
  have hProd := hLim.prodMk_nhds hNorm
  have hValue := (metricPair_continuousAt_with_tangent hMetric ((-a) • e)).tendsto.comp hProd
  filter_upwards [hValue.eventually (isOpen_Iio.mem_nhds hNegative)] with ε hε
  change metricPair (A.metric (x ε)) (ε⁻¹ • v ε) (ε⁻¹ • v ε) < 0 at hε
  rw [hScale] at hε
  exact neg_pos.mpr (neg_of_mul_neg_right hε (sq_nonneg _))

end QG.Scalar.Geometry
