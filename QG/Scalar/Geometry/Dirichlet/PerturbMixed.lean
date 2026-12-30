import QG.Scalar.Geometry.Dirichlet.PerturbAction
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The exact mixed form for the nearby canonical action. -/

noncomputable section
open Matrix MeasureTheory Filter Set
open scoped Topology

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Canonical

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000

private def tDirection : ParamPlane := ((1,0),0)
private def sDirection : ParamPlane := ((0,1),0)

private theorem plane_hasDerivAt_s (t s : ℝ) (X : PlaneInputs) :
    HasDerivAt (fun u : ℝ => (((t,u),X) : ParamPlane)) sDirection s :=
  ((hasDerivAt_const s t).prodMk (hasDerivAt_id' s)).prodMk (hasDerivAt_const s X)

private theorem plane_hasDerivAt_t (t s : ℝ) (X : PlaneInputs) :
    HasDerivAt (fun u : ℝ => (((u,s),X) : ParamPlane)) tDirection t :=
  ((hasDerivAt_id' t).prodMk (hasDerivAt_const t s)).prodMk (hasDerivAt_const t X)

private def paramS (c : Constants) (p : ParamPlane) : ℝ :=
  fderiv ℝ (paramPlaneDensity c) p sDirection

private def paramTS (c : Constants) (p : ParamPlane) : ℝ :=
  fderiv ℝ (fderiv ℝ (paramPlaneDensity c)) p tDirection sDirection

private theorem paramS_hasDerivAt (c : Constants) {p : ParamPlane} (hp : 0 < paramPlaneDet p) :
    HasDerivAt (fun s => paramPlaneDensity c ((p.1.1,s),p.2)) (paramS c p) p.1.2 := by
  have hf := (paramPlaneDensity_smooth c p hp (n := 1)).differentiableAt_one.hasFDerivAt
  exact hf.comp_hasDerivAt_of_eq _ (plane_hasDerivAt_s _ _ _) rfl

private theorem paramTS_hasDerivAt (c : Constants) {p : ParamPlane} (hp : 0 < paramPlaneDet p) :
    HasDerivAt (fun t => paramS c ((t,p.1.2),p.2)) (paramTS c p) p.1.1 := by
  have hf := (paramPlaneDensity_smooth c p hp (n := 2)).fderiv_right (m := 1) (by norm_num)
  simpa only [paramS, paramTS, Function.comp_apply, map_zero, add_zero] using
    (hf.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq _
      (plane_hasDerivAt_t _ _ _) rfl).clm_apply (hasDerivAt_const _ sDirection)

private theorem paramS_continuousAt (c : Constants) {p : ParamPlane} (hp : 0 < paramPlaneDet p) :
    ContinuousAt (paramS c) p := by
  have hf := (paramPlaneDensity_smooth c p hp (n := 2)).fderiv_right (m := 1) (by norm_num)
  exact hf.continuousAt.clm_apply continuousAt_const

private theorem paramTS_continuousAt (c : Constants) {p : ParamPlane} (hp : 0 < paramPlaneDet p) :
    ContinuousAt (paramTS c) p := by
  have hf := (paramPlaneDensity_smooth c p hp (n := 2)).fderiv_right (m := 1) (by norm_num)
  have hf' := hf.fderiv_right (m := 0) (by norm_num)
  exact (hf'.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const

private theorem mixed_line_derivatives {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiffAt ℝ 2 f 0) (u d : E) :
    deriv (fun t : ℝ => deriv (fun s : ℝ => f (t • u + s • d)) 0) 0 =
      fderiv ℝ (fderiv ℝ f) 0 u d := by
  have hu : HasDerivAt (fun t : ℝ => t • u) u 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const u
  have hlim : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 (0 : E)) := by
    simpa only [zero_smul] using hu.continuousAt.tendsto
  have hInner : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (fun s : ℝ => f (t • u + s • d))
      (fderiv ℝ f (t • u) d) 0 := by
    filter_upwards [hlim.eventually (hf.eventually (by simp))] with t ht
    have hs : HasDerivAt (fun s : ℝ => t • u + s • d) d 0 := by
      simpa only [one_smul] using
        ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add (t • u)
    exact (ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hs (by simp)
  have hF : DifferentiableAt ℝ (fderiv ℝ f) 0 :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hOuter : HasDerivAt (fun t : ℝ => fderiv ℝ f (t • u) d)
      (fderiv ℝ (fderiv ℝ f) 0 u d) 0 := by
    simpa only [Function.comp_apply, map_zero, add_zero] using
      (hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hu (by simp)).clm_apply (hasDerivAt_const 0 d)
  exact (hOuter.congr_of_eventuallyEq (hInner.mono fun _ ht => ht.deriv)).deriv

private theorem paramTS_eq_coefficients (c : Constants) (X : PlaneInputs)
    (hX : ∀ᶠ t : ℝ in 𝓝 0, 0 < paramPlaneDet ((t,0),X))
    (h0 : 0 < paramPlaneDet ((0,0),X)) :
    paramTS c ((0,0),X) = ∑ i, ∑ j,
      densityJetCoefficient c (DensityValues.ofCoords X.1) (DensityRates.ofCoords X.2.1) i j *
        X.2.2.1 i * X.2.2.2 j := by
  have hinner :
      (fun t : ℝ => deriv (fun s : ℝ => paramPlaneDensity c ((t,s),X)) 0) =ᶠ[𝓝 0]
      (fun t : ℝ => paramS c ((t,0),X)) :=
    hX.mono fun t ht => (paramS_hasDerivAt c ht).deriv
  rw [← (paramTS_hasDerivAt c h0).deriv, ← hinner.deriv_eq]
  have h := densityAtJet_smooth c (DensityValues.ofCoords X.1) (DensityRates.ofCoords X.2.1)
    0 (n := 2) (by simpa only [paramPlaneDet, paramPlaneJet, zero_smul, add_zero] using h0)
  exact (mixed_line_derivatives h X.2.2.1 X.2.2.2).trans
    (densityJet_hessian_expand c _ _ _ _)

def canonicalHessianKernel (c : Constants) (y : Amp) (a : Aux) : AuxiliaryKernel :=
  fun i j x => densityJetCoefficient c (baseDensityValues c y a x) (baseDensityRates c y a x) i j

private theorem auxJet_eq_zero_off_support {v : Aux} {x : Space3}
    (hx : x ∉ auxiliarySupport v) (i : AuxiliaryJet) : auxiliaryJet v i x = 0 := by
  have hSlot (i : AuxiliarySlot) : auxiliarySlot v i =ᶠ[𝓝 x] 0 := by
    have h : x ∉ tsupport (auxiliarySlot v i) := fun hi => hx (mem_iUnion.mpr ⟨i,hi⟩)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rcases i with i | ⟨i,k⟩
  · exact (hSlot i).eq_of_nhds
  · change partialD (auxiliarySlot v i) k x = 0
    rw [partialD, ((hSlot i).fderiv (𝕜 := ℝ)).eq_of_nhds]
    exact congrFun (partialD_zero k) x


/-- The actual mixed directional Hessian at a stationary canonical chart point,
with compact directions and spatial Lebesgue measure. -/
theorem canonical_mixed_hessian_eq_kernel {c : Constants} {y : Amp} {a v w : Aux}
    (h : Energy.Stationary c y 0 a) (hy : SmoothEnergy y)
    (hv : QG.ScalarModel.variation v) (hw : QG.ScalarModel.variation w) :
    auxiliaryHessian (Energy.action c y 0) a v w =
      ∫ x, auxiliaryKernelDensity (canonicalHessianKernel c y a) v w x := by
  let K := auxiliarySupport v ∪ auxiliarySupport w
  have hK : IsCompact K := (auxiliarySupport_compact hv).union (auxiliarySupport_compact hw)
  let B := planeInputs c y a v w
  have hr := Energy.regularPoint_of_stationary h hy
  have hB : Continuous B := planeInputs_continuous hr hy (fun f hf => (h.regular f hf).1 2) hv hw
  have hpos : ∀ᶠ p : ℝ × ℝ in 𝓝 0, ∀ x, 0 < paramPlaneDet (p,B x) := by
    filter_upwards [Energy.plane_margins hr hv hw] with p hp x
    change 0 < (((baseDensityValues c y a x).shiftBy (valuesOfJet (planeJet v w (p,x))) 1).metric).det
    rw [densityPlane_metric (c := c) (y := y) (a := a) (v := v) (w := w) (p,x)]
    exact (hp x).1.det_pos
  have h0 (x : Space3) : 0 < paramPlaneDet ((0,0), B x) := hpos.self_of_nhds x
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp hpos
  let r := r₀ / 2
  have hr' : 0 < r := half_pos hr₀
  have hrect {t s : ℝ} (ht : t ∈ Icc (-r) r) (hs : s ∈ Icc (-r) r) (x : Space3) :
      0 < paramPlaneDet ((t,s), B x) := by
    apply hball _ x
    rw [Metric.mem_ball, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq, Real.dist_eq,
      sub_zero, sub_zero, max_lt_iff]
    exact ⟨(abs_le.mpr ht).trans_lt (half_lt_self hr₀), (abs_le.mpr hs).trans_lt (half_lt_self hr₀)⟩
  let F (t s : ℝ) (x : Space3) := paramPlaneDensity c ((t,s),B x) - paramPlaneDensity c ((0,0),B x)
  let D (t s : ℝ) (x : Space3) := paramS c ((t,s),B x)
  let M (t : ℝ) (x : Space3) := paramTS c ((t,0),B x)
  let S := Icc (-r) r
  have hz : (0 : ℝ) ∈ Ioo (-r) r := by simp [hr']
  have hz' : (0 : ℝ) ∈ S := Ioo_subset_Icc_self hz
  have hproj : Continuous (fun p : TestPlane => ((p.1, B p.2) : ParamPlane)) :=
    continuous_fst.prodMk (hB.comp continuous_snd)
  have hproj₀ : Continuous (fun p : TestPlane => (((0,0), B p.2) : ParamPlane)) :=
    continuous_const.prodMk (hB.comp continuous_snd)
  have hprojT : Continuous (fun p : ℝ × Space3 => (((p.1,0), B p.2) : ParamPlane)) :=
    (continuous_fst.prodMk continuous_const).prodMk (hB.comp continuous_snd)
  have hF : ContinuousOn (fun p : TestPlane => F p.1.1 p.1.2 p.2) ((S ×ˢ S) ×ˢ K) := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    change ContinuousAt (fun q : TestPlane =>
      paramPlaneDensity c (q.1,B q.2) - paramPlaneDensity c ((0,0),B q.2)) p
    have hf := (paramPlaneDensity_smooth c (p.1,B p.2) (hrect hp.1.1 hp.1.2 p.2) (n := 0)).continuousAt
    have hf₀ := (paramPlaneDensity_smooth c ((0,0),B p.2) (h0 p.2) (n := 0)).continuousAt
    exact (hf.comp_of_eq (hproj.continuousAt (x := p)) rfl).sub (hf₀.comp_of_eq (hproj₀.continuousAt (x := p)) rfl)
  have hD : ContinuousOn (fun p : TestPlane => D p.1.1 p.1.2 p.2) ((S ×ˢ S) ×ˢ K) :=
    fun p hp => ((paramS_continuousAt c (p := (p.1,B p.2)) (hrect hp.1.1 hp.1.2 p.2)).comp_of_eq
      (hproj.continuousAt (x := p)) rfl).continuousWithinAt
  have hM : ContinuousOn (fun p : ℝ × Space3 => M p.1 p.2) (S ×ˢ K) :=
    fun p hp => ((paramTS_continuousAt c (p := ((p.1,0),B p.2)) (hrect hp.1 hz' p.2)).comp_of_eq
      (hprojT.continuousAt (x := p)) rfl).continuousWithinAt
  have hFs (x : Space3) (_ : x ∈ K) (t : ℝ) (ht : t ∈ S) (s : ℝ) (hs : s ∈ S) :
      HasDerivAt (fun u => F t u x) (D t s x) s :=
    (paramS_hasDerivAt c (hrect ht hs x)).sub_const _
  have hDt (x : Space3) (_ : x ∈ K) (t : ℝ) (ht : t ∈ S) :
      HasDerivAt (fun u => D u 0 x) (M t x) t :=
    paramTS_hasDerivAt c (hrect ht hz' x)
  have hA : ∀ᶠ p : ℝ × ℝ in 𝓝 0,
      Energy.action c y 0 (a + p.1 • v + p.2 • w) - Energy.action c y 0 a =
        ∫ x in K, F p.1 p.2 x := by
    filter_upwards [compact_firstAuxDensity_action h hy hv hw] with p hp
    rw [hp]
    apply integral_congr_ae (.of_forall fun x => ?_)
    rw [densityPlane_rep h hr hv hw (p,x)]
    have hb := densityPlane_rep h hr hv hw (((0,0) : ℝ × ℝ),x)
    simp only [zero_smul, add_zero] at hb
    rw [hb]
    rfl
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hA
  have he : (fun t : ℝ => deriv (fun s : ℝ => Energy.action c y 0 (a + t • v + s • w)) 0) =ᶠ[𝓝 0]
      (fun t : ℝ => deriv (fun s : ℝ => ∫ x in K, F t s x) 0) := by
    filter_upwards [hU] with t ht
    rw [← deriv_sub_const (Energy.action c y 0 a)]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hV] with s hs
    exact @hUV (t,s) ⟨ht,hs⟩
  have hcoeff (x : Space3) : M 0 x = auxiliaryKernelDensity (canonicalHessianKernel c y a) v w x := by
    have hx : ∀ᶠ t : ℝ in 𝓝 0, 0 < paramPlaneDet ((t,0),B x) :=
      (show ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ioo (-r) r from isOpen_Ioo.mem_nhds hz).mono
        fun _ ht => hrect (Ioo_subset_Icc_self ht) hz' x
    exact paramTS_eq_coefficients c (B x) hx (h0 x)
  calc
    auxiliaryHessian (Energy.action c y 0) a v w =
        deriv (fun t : ℝ => deriv (fun s : ℝ => ∫ x in K, F t s x) 0) 0 := he.deriv_eq
    _ = ∫ x in K, M 0 x := compact_mixed_deriv_integral hK hr' hF hD hM hFs hDt
    _ = ∫ x, auxiliaryKernelDensity (canonicalHessianKernel c y a) v w x := by
      simp only [hcoeff]
      rw [← integral_indicator hK.measurableSet]
      apply integral_congr_ae (.of_forall fun x => ?_)
      by_cases hx : x ∈ K
      · exact indicator_of_mem hx _
      · rw [indicator_of_notMem hx]
        have hvx : x ∉ auxiliarySupport v := fun e => hx (Or.inl e)
        simp only [auxiliaryKernelDensity, auxJet_eq_zero_off_support hvx, mul_zero, zero_mul,
          Finset.sum_const_zero]

end QG.Scalar.Geometry
