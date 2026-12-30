import QG.Scalar.Fields.Reconstruction.SourcedInverseKernel
import QG.Scalar.Geometry.Dirichlet.FirstVariationAction

/-! The source coefficient is the exact difference of the original mixed
Dirichlet forms, before any extension to a function space. -/

noncomputable section
open Matrix Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields
open QG.Scalar.Geometry
open ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Canonical

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000

def sourceAuxiliaryKernel (c : Constants) (y : Amp) (a : Aux) (m : Space3 → Tensor) : AuxiliaryKernel :=
  fun i j x => sourceJetCoefficient (sourceFieldCoordinates c y a x, fun k l => m x k l) i j

private theorem sourceFieldCoordinates_continuous {c : Constants} {y : Amp} {a : Aux}
    (hr : Energy.RegularPoint c y a) (hy : SmoothEnergy y) : Continuous (sourceFieldCoordinates c y a) := by
  have hV : Continuous (fun x => (baseDensityValues c y a x).coords) :=
    (continuous_pi fun i => continuous_pi fun j => (hr.metric i j).continuous).prodMk
      (hr.n.continuous.prodMk (continuous_pi fun i => (hr.v i).continuous))
  exact hV.prodMk ((Energy.velocity_smooth hy sc).continuous.prodMk
    (continuous_pi fun j => (partialD_smooth (m := 1) (Energy.position_smooth hy sc) j).continuous))

private theorem sourceAuxiliaryJetAt_continuous {a : Aux} (ha : QG.ScalarModel.variation a) :
    Continuous (auxiliaryJetAt a) := by
  apply continuous_pi
  intro i
  rcases i with i | ⟨i,k⟩
  · exact ((ha _ (auxiliarySlot_mem a i)).2 1).continuous
  · exact (partialD_smooth (m := 1) ((ha _ (auxiliarySlot_mem a i)).2 2) k).continuous

theorem sourceAuxiliaryKernel_continuous {c : Constants} {y : Amp} {a : Aux}
    (hr : Energy.RegularPoint c y a) (hy : SmoothEnergy y) {m : Space3 → Tensor} (hm : Continuous m)
    (hmargins : ∀ x, ((sourceFieldCoordinates c y a x, fun k l => m x k l),0) ∈ sourceMarginDomain)
    (i j : AuxiliaryJet) : Continuous (sourceAuxiliaryKernel c y a m i j) := by
  let Z (x : Space3) : SourceCoordinates := (sourceFieldCoordinates c y a x, fun k l => m x k l)
  have hZ : Continuous Z := (sourceFieldCoordinates_continuous hr hy).prodMk
    (continuous_pi fun k => continuous_pi fun l => (continuous_apply l).comp ((continuous_apply k).comp hm))
  exact continuous_iff_continuousAt.mpr fun x =>
    (sourceJetCoefficient_continuousAt (Z x) (hmargins x) i j).comp (hZ.continuousAt (x := x))

theorem sourceAuxiliaryKernel_off {c : Constants} {y : Amp} {a : Aux} {m : Space3 → Tensor}
    {x : Space3} (hx : m x = 0)
    (hmargins : ((sourceFieldCoordinates c y a x, fun k l => m x k l),0) ∈ sourceMarginDomain)
    (i j : AuxiliaryJet) : sourceAuxiliaryKernel c y a m i j x = 0 := by
  have hzero : (fun (k l : Index) => m x k l) = 0 := by
    funext k l
    rw [hx]
    rfl
  simpa only [sourceAuxiliaryKernel, hzero] using
    sourceJetCoefficient_zero (sourceFieldCoordinates c y a x) (by simpa only [hzero] using hmargins) i j

private theorem differentiable_inner_deriv_of_plane_C2 {f : (ℝ × ℝ) → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) : DifferentiableAt ℝ (fun t : ℝ => deriv (fun s : ℝ => f (t,s)) 0) 0 := by
  have h0 : ContinuousAt (fun t : ℝ => (t,(0 : ℝ))) 0 := continuous_id.continuousAt.prodMk continuousAt_const
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ContDiffAt ℝ 2 f (t,0) :=
    h0.eventually (hf.eventually (by norm_num))
  have he : (fun t : ℝ => deriv (fun s : ℝ => f (t,s)) 0) =ᶠ[𝓝 0]
      (fun t : ℝ => fderiv ℝ f (t,0) (0,1)) := by
    filter_upwards [hnear] with t ht
    exact (((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_const 0 t).prodMk (hasDerivAt_id' (0 : ℝ))) rfl).deriv)
  have hh := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  have ha := (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const 0 (0 : ℝ))
  have hl := ((hh.comp_hasDerivAt_of_eq 0 ha rfl).clm_apply (hasDerivAt_const 0 (0,1))).congr_of_eventuallyEq he
  exact hl.differentiableAt

private theorem mixed_deriv_sub_of_plane_C2 {f g : (ℝ × ℝ) → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) :
    deriv (fun t : ℝ => deriv (fun s : ℝ => f (t,s) - g (t,s)) 0) 0 =
      deriv (fun t : ℝ => deriv (fun s : ℝ => f (t,s)) 0) 0 -
      deriv (fun t : ℝ => deriv (fun s : ℝ => g (t,s)) 0) 0 := by
  rw [← deriv_sub (differentiable_inner_deriv_of_plane_C2 hf) (differentiable_inner_deriv_of_plane_C2 hg)]
  apply Filter.EventuallyEq.deriv_eq
  have h0 : ContinuousAt (fun t : ℝ => (t,(0 : ℝ))) 0 := continuous_id.continuousAt.prodMk continuousAt_const
  have hnearF : ∀ᶠ t : ℝ in 𝓝 0, ContDiffAt ℝ 2 f (t,0) := h0.eventually (hf.eventually (by norm_num))
  have hnearG : ∀ᶠ t : ℝ in 𝓝 0, ContDiffAt ℝ 2 g (t,0) := h0.eventually (hg.eventually (by norm_num))
  filter_upwards [hnearF,hnearG] with t hF hG
  have hstep := (hasDerivAt_const 0 t).prodMk (hasDerivAt_id' (0 : ℝ))
  exact deriv_sub
    ((hF.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hstep rfl).differentiableAt
    ((hG.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hstep rfl).differentiableAt

theorem source_mixedHessian_eq_kernel {c : Constants} {y : Amp} {a v w : Aux} {m : Space3 → Tensor}
    (h : Energy.Stationary c y m a) (hy : SmoothEnergy y) (hm : Continuous m)
    {K : Set Space3} (hK : IsCompact K) (hoff : ∀ x ∉ K, m x = 0)
    (hmargins : ∀ x, ((sourceFieldCoordinates c y a x, fun k l => m x k l),0) ∈ sourceMarginDomain)
    (hv : QG.ScalarModel.variation v) (hw : QG.ScalarModel.variation w) :
    auxiliaryHessian (Energy.action c y m) a v w - auxiliaryHessian (Energy.action c y 0) a v w =
    ∫ x, auxiliaryKernelDensity (sourceAuxiliaryKernel c y a m) v w x := by
  let Z (x : Space3) : SourceCoordinates := (sourceFieldCoordinates c y a x, fun k l => m x k l)
  let U := auxiliaryJetAt v
  let V := auxiliaryJetAt w
  let P (q : TestPlane) := sourceTestPoint (Z q.2) (U q.2) (V q.2) q.1.1 q.1.2
  have hr := Energy.regularPoint_of_stationary h hy
  have hZ : Continuous Z := (sourceFieldCoordinates_continuous hr hy).prodMk
    (continuous_pi fun k => continuous_pi fun l => (continuous_apply l).comp ((continuous_apply k).comp hm))
  have hU : Continuous U := sourceAuxiliaryJetAt_continuous hv
  have hV : Continuous V := sourceAuxiliaryJetAt_continuous hw
  have hP : Continuous P := (hZ.comp continuous_snd).prodMk
    ((continuous_fst.fst.smul (hU.comp continuous_snd)).add (continuous_fst.snd.smul (hV.comp continuous_snd)))
  have hnear : ∀ᶠ p : ℝ × ℝ in 𝓝 0, ∀ x ∈ K, P (p,x) ∈ sourceMarginDomain := by
    apply hK.eventually_forall_of_forall_eventually
    intro x _
    have hx : P (0,x) ∈ sourceMarginDomain := by
      simpa only [P, sourceTestPoint, Prod.fst_zero, Prod.snd_zero, zero_smul, add_zero, Z] using hmargins x
    exact (hP.continuousAt (x := (0,x))).eventually (sourceMarginDomain_open.eventually_mem hx)
  obtain ⟨r₀,hr₀,hball⟩ := Metric.mem_nhds_iff.mp hnear
  let r := r₀ / 2
  let S := Icc (-r) r
  have hr' : 0 < r := half_pos hr₀
  have hz : (0 : ℝ) ∈ S := ⟨(neg_nonpos.mpr hr'.le),hr'.le⟩
  have hrect {t s : ℝ} (ht : t ∈ S) (hs : s ∈ S) {x : Space3} (hx : x ∈ K) :
      P ((t,s),x) ∈ sourceMarginDomain := by
    apply hball _ x hx
    rw [Metric.mem_ball, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero,
      Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    exact max_lt ((abs_le.mpr ht).trans_lt (half_lt_self hr₀))
      ((abs_le.mpr hs).trans_lt (half_lt_self hr₀))
  let F (t s : ℝ) (x : Space3) := sourceJetDensity (P ((t,s),x))
  let D (t s : ℝ) (x : Space3) := sourceTestD (Z x) (U x) (V x) t s
  let M (t : ℝ) (x : Space3) := sourceTestDD (Z x) (U x) (V x) t 0
  have hF : ContinuousOn (fun q : TestPlane => F q.1.1 q.1.2 q.2) ((S ×ˢ S) ×ˢ K) := by
    intro q hq
    have hm' := hrect hq.1.1 hq.1.2 hq.2
    exact ((sourceJetDensity_smooth (P q) hm'.1 hm'.2 (n := 0)).continuousAt.comp
      (hP.continuousAt (x := q))).continuousWithinAt
  have hD : ContinuousOn (fun q : TestPlane => D q.1.1 q.1.2 q.2) ((S ×ˢ S) ×ˢ K) := by
    intro q hq
    have hm' := hrect hq.1.1 hq.1.2 hq.2
    have hdf := (sourceJetDensity_smooth (P q) hm'.1 hm'.2 (n := 2)).fderiv_right (m := 1) (by norm_num)
    have hv' : Continuous (fun p : TestPlane => ((0,V p.2) : SourceJetCoordinates)) :=
      continuous_const.prodMk (hV.comp continuous_snd)
    exact ((hdf.continuousAt.comp (hP.continuousAt (x := q))).clm_apply hv'.continuousAt).continuousWithinAt
  have hM : ContinuousOn (fun q : ℝ × Space3 => M q.1 q.2) (S ×ˢ K) := by
    intro q hq
    let j (p : ℝ × Space3) : TestPlane := ((p.1,0),p.2)
    have hj : Continuous j := (continuous_fst.prodMk continuous_const).prodMk continuous_snd
    have hm' := hrect hq.1 hz hq.2
    have hdd := ((sourceJetDensity_smooth (P (j q)) hm'.1 hm'.2 (n := 2)).fderiv_right
      (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)
    have hu' : Continuous (fun p : ℝ × Space3 => ((0,U p.2) : SourceJetCoordinates)) :=
      continuous_const.prodMk (hU.comp continuous_snd)
    have hv' : Continuous (fun p : ℝ × Space3 => ((0,V p.2) : SourceJetCoordinates)) :=
      continuous_const.prodMk (hV.comp continuous_snd)
    have hc : ContinuousAt (fun z : ℝ × Space3 => fderiv ℝ (fderiv ℝ sourceJetDensity) (P (j z))) q :=
      hdd.continuousAt.comp_of_eq ((hP.comp hj).continuousAt (x := q)) rfl
    exact ((hc.clm_apply hu'.continuousAt).clm_apply hv'.continuousAt).continuousWithinAt
  have hFs (x : Space3) (hx : x ∈ K) (t : ℝ) (ht : t ∈ S) (s : ℝ) (hs : s ∈ S) :
      HasDerivAt (fun u => F t u x) (D t s x) s :=
    sourceTestD_hasDerivAt (Z x) (U x) (V x) t s (hrect ht hs hx)
  have hDt (x : Space3) (hx : x ∈ K) (t : ℝ) (ht : t ∈ S) :
      HasDerivAt (fun u => D u 0 x) (M t x) t :=
    sourceTestDD_hasDerivAt (Z x) (U x) (V x) t 0 (hrect ht hz hx)
  let b (p : ℝ × ℝ) := a + p.1 • v + p.2 • w
  let E (p : ℝ × ℝ) := Energy.action c y m (b p)
  let E₀ (p : ℝ × ℝ) := Energy.action c y 0 (b p)
  have hfinite : Energy.finite c y 0 a := by
    refine ⟨h.defined.1,h.defined.2.1,h.defined.2.2.1,?_⟩
    rw [show Energy.source c y 0 a = 0 from funext fun x => Energy.source_off c y 0 a x rfl]
    exact integrable_zero _ _ _
  have hE : ContDiffAt ℝ 2 E 0 := (h.planes v w hv hw).2
  have hE₀ : ContDiffAt ℝ 2 E₀ 0 :=
    (zeroSource_planes_of_regular hr hy (fun f hf => (h.regular f hf).1) hfinite hv hw).2
  have hInt (t s : ℝ) : E (t,s) - E₀ (t,s) = ∫ x in K, F t s x := by
    have hrep (x : Space3) : F t s x = Energy.source c y m (b (t,s)) x :=
      sourceJetDensity_eq_source c y a v w m x t s
    simp only [hrep, E, E₀, Energy.action]
    have hzero : ∫ x, Energy.source c y 0 (b (t,s)) x = 0 := by
      simp [Energy.source]
    rw [hzero, add_zero, add_sub_cancel_left]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      Energy.source_off c y m _ x (hoff x hx)).symm
  have hdifference :
      (fun t : ℝ => deriv (fun s : ℝ => E (t,s) - E₀ (t,s)) 0) =
      (fun t : ℝ => deriv (fun s : ℝ => ∫ x in K, F t s x) 0) := by
    funext t
    simp only [hInt]
  have hMcoef (x : Space3) : M 0 x = auxiliaryKernelDensity (sourceAuxiliaryKernel c y a m) v w x :=
    sourceTestDD_eq_coefficients (Z x) (U x) (V x)
  have hMoff (x : Space3) (hx : x ∉ K) : M 0 x = 0 := by
    rw [hMcoef]
    simp only [auxiliaryKernelDensity, sourceAuxiliaryKernel_off (hoff x hx) (hmargins x), zero_mul,
      Finset.sum_const_zero]
  calc
    _ = deriv (fun t : ℝ => deriv (fun s : ℝ => E (t,s) - E₀ (t,s)) 0) 0 :=
      (mixed_deriv_sub_of_plane_C2 hE hE₀).symm
    _ = ∫ x in K, M 0 x := by
      rw [hdifference]
      exact compact_mixed_deriv_integral hK hr' hF hD hM hFs hDt
    _ = _ := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hMoff]
      simp only [hMcoef]

end QG.Scalar.Fields
