import QG.Scalar.Measurements.NullFaces.Curvature.SeedKomarBounds
import QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiVertexChart
import QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciGreen

/-! Uniform first-jet bounds in the signed chart and its Cartesian read. -/

noncomputable section

open Filter Metric Set QG.ScalarModel QG.ScalarModel.Null
open QG.Geometry (UnitSphere)
open QG.Canonical.Null (polarLimit)
open scoped ContDiff InnerProductSpace Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedKomar_norm_on_sphere from QG.Scalar.Measurements.NullFaces.Curvature.SeedKomarGraphCuts
open private SeedDiamondRawInputs.seedRicciPhysicalPatch_open
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciGreen

set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem seedKomar_cut_eventually {T : ℝ → ℝ} (hT : ContinuousAt T 0)
    {P : Four → Prop} (hP : ∀ᶠ p in 𝓝 (T 0,0), P p) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ n : UnitSphere, P (T r,r • n.val) := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hP
  have ht := hT.eventually (Metric.ball_mem_nhds (T 0) hε)
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  filter_upwards [nhdsWithin_le_nhds ht, nhdsWithin_le_nhds (Iio_mem_nhds hε), hpos]
    with r ht hr hr₀ n
  apply hball
  rw [mem_ball, Prod.dist_eq, max_lt_iff]
  exact ⟨ht, by simpa only [dist_zero_right, seedKomar_norm_on_sphere r hr₀] using (show r < ε from hr)⟩

private theorem seedKomar_flat_read_derivative {p : Four} {r : ℝ}
    (hr : 0 < r) (hr₁ : r ≤ 1) (hp : ‖p.2‖ = r) (w : Four) :
    ‖fderiv ℝ flatFaceCartesianToRay p w‖ ≤ (2/r) * ‖w‖ := by
  have hpn : p.2 ≠ 0 := norm_ne_zero_iff.mp (hp.trans_ne hr.ne')
  let n := r⁻¹ • p.2
  let d := ⟪n,w.2⟫_ℝ
  have hn : ‖n‖ = 1 := by simp [n, norm_smul, hp, abs_of_pos hr, hr.ne']
  have hd : ‖d‖ ≤ ‖w‖ := by
    have h := abs_real_inner_le_norm n w.2
    rw [hn, one_mul] at h
    exact (by simpa only [d,Real.norm_eq_abs] using h : ‖d‖ ≤ ‖w.2‖).trans (norm_snd_le w)
  have hR : ‖w‖ ≤ (2/r)*‖w‖ := by
    have h : 1 ≤ 2/r := (le_div_iff₀ hr).2 (by linarith)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h (norm_nonneg w)
  rw [flatFaceCartesianToRay_fderiv hpn, hp]
  change ‖((w.1+d,d),r⁻¹ • (w.2-d • n))‖ ≤ _
  rw [Prod.norm_def, max_le_iff, Prod.norm_def, max_le_iff]
  refine ⟨⟨?_, hd.trans hR⟩,?_⟩
  · have h : 2 ≤ 2/r := (le_div_iff₀ hr).2 (by linarith)
    calc
      _ ≤ ‖w.1‖ + ‖d‖ := norm_add_le _ _
      _ ≤ ‖w‖ + ‖w‖ := add_le_add (norm_fst_le w) hd
      _ = 2 * ‖w‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h (norm_nonneg w)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le)]
    calc
      _ ≤ r⁻¹ * (‖w.2‖ + ‖d • n‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hr.le)
      _ ≤ r⁻¹ * (‖w‖ + ‖w‖) := by
        rw [norm_smul, hn, mul_one]
        exact mul_le_mul_of_nonneg_left (add_le_add (norm_snd_le w) hd) (inv_nonneg.mpr hr.le)
      _ = _ := by ring

private theorem seedKomar_polar_uniform_jet
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : FlatFaceRayPoint → E} {a : QuotientPoint}
    (hF : ∀ n : Space3, ‖n‖ = 1 → ContDiffAt ℝ 1 F (a,n)) :
    ∃ B ≥ (1 : ℝ), ∀ᶠ v in 𝓝 a, ∀ n : Space3, ‖n‖ = 1 →
      ‖F (v,n)‖ ≤ B ∧ ‖fderiv ℝ F (v,n)‖ ≤ B ∧ ContDiffAt ℝ 1 F (v,n) := by
  let N : Set Space3 := sphere 0 1
  let K : Set FlatFaceRayPoint := {a} ×ˢ N
  let g (p : FlatFaceRayPoint) := max ‖F p‖ ‖fderiv ℝ F p‖
  have hK : IsCompact K := isCompact_singleton.prod (isCompact_sphere _ _)
  have hSmooth : ∀ p ∈ K, ContDiffAt ℝ 1 F p := by
    rintro ⟨v,n⟩ ⟨hv,hn⟩
    have hv' : v = a := hv
    subst v
    exact hF n (mem_sphere_zero_iff_norm.mp hn)
  have hCont (p : FlatFaceRayPoint) (hp : ContDiffAt ℝ 1 F p) : ContinuousAt g p :=
    hp.continuousAt.norm.max (hp.continuousAt_fderiv one_ne_zero).norm
  obtain ⟨M,hM⟩ := hK.bddAbove_image (f := g)
    (fun p hp => (hCont p (hSmooth p hp)).continuousWithinAt)
  let B := max 1 (M+1)
  refine ⟨B,le_max_left _ _,?_⟩
  have hEv := (isCompact_sphere (0 : Space3) 1).eventually_forall_of_forall_eventually
    (x₀ := a) (P := fun v n => g (v,n) ≤ B ∧ ContDiffAt ℝ 1 F (v,n)) (fun n hn => by
      have hn' := hF n (mem_sphere_zero_iff_norm.mp hn)
      have hle := hM (mem_image_of_mem g (show (a,n) ∈ K from ⟨rfl,hn⟩))
      have hlt : g (a,n) < B := (show g (a,n) < M+1 by linarith).trans_le (le_max_right _ _)
      exact (((hCont (a,n) hn').eventually_lt_const hlt).mono fun _ hy => hy.le).and
        (hn'.eventually (by simp)))
  filter_upwards [hEv] with v hv n hn
  obtain ⟨h,s⟩ := hv n (mem_sphere_zero_iff_norm.mpr hn)
  exact ⟨(le_max_left _ _).trans h,(le_max_right _ _).trans h,s⟩

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem seedKomar_inverse_vertex
    (P : SeedDiamondRawInputs e z τ b) :
    Function.invFunOn P.q (P.U ×ˢ P.S) (P.future,0) = (0,0) := by
  rw [← P.tip]
  exact P.injective.leftInvOn_invFunOn ⟨P.zero_u,P.arc ⟨le_rfl,P.rim_pos.le⟩⟩

private theorem seedKomar_ray_eventually (P : SeedDiamondRawInputs e z τ b)
    {T : ℝ → ℝ} (hT : ContinuousAt T 0) (hT₀ : T 0 = P.future)
    (hGraph : ∀ r ∈ Icc 0 b, ∃ s ∈ Icc 0 P.rim, P.q (0,s) = (T r,r))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ s ∈ Ioc 0 P.rim, s < η ∧ P.q (0,s) = (T r,r) ∧
      Function.invFunOn P.q (P.U ×ˢ P.S) (T r,r) = (0,s) := by
  let inv := Function.invFunOn P.q (P.U ×ˢ P.S)
  have hInv : ContDiffAt ℝ 1 inv (T 0,0) := by
    rw [hT₀,← P.tip]
    exact P.bondiVertex_inverse_smooth P.zero_u 1
  have hlim : Tendsto (fun r => inv (T r,r)) (𝓝 0) (𝓝 ((0,0) : QuotientPoint)) := by
    have hv : inv (T 0,0) = (0,0) := hT₀ ▸ seedKomar_inverse_vertex P
    exact hv ▸ hInv.continuousAt.tendsto.comp (hT.tendsto.prodMk_nhds tendsto_id)
  have hsmall := (continuous_snd.continuousAt.tendsto.comp hlim).eventually (Iio_mem_nhds hη)
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  filter_upwards [nhdsWithin_le_nhds hsmall,hpos,
    nhdsWithin_le_nhds (Iio_mem_nhds P.radius_pos)] with r hs hr hb
  obtain ⟨s,hsb,hq⟩ := hGraph r ⟨le_of_lt hr,le_of_lt hb⟩
  have hI : inv (T r,r) = (0,s) := by
    rw [← hq]
    exact P.injective.leftInvOn_invFunOn ⟨P.zero_u,P.arc hsb⟩
  have hsr : 0 < s := lt_of_le_of_ne hsb.1 fun h => by
    subst s
    have hzero : r = 0 := congrArg Prod.snd (hq.symm.trans P.tip)
    exact (ne_of_gt hr) hzero
  exact ⟨s,⟨hsr,hsb.2⟩,by change (inv (T r,r)).2 < η at hs; simpa only [hI] using hs,hq,hI⟩

private theorem seedKomar_polar_germ
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : Four → E} {F : FlatFaceRayPoint → E} {η : ℝ} {p : Four}
    (hp : p ∈ seedRicciPhysicalPatch (P.realize hχ hz))
    (hInv : ContinuousAt (Function.invFunOn P.q (P.U ×ˢ P.S)) (p.1,‖p.2‖))
    (hRect : Function.invFunOn P.q (P.U ×ˢ P.S) (p.1,‖p.2‖) ∈ Ioo (-η) η ×ˢ Ioo 0 η)
    (hF : ∀ a ∈ Ioo (-η) η ×ˢ Ioo 0 η, ∀ n : Space3, ‖n‖ = 1 →
      F (a,n) = w (radialMap P.q a n)) :
    (fun y : Four => F (Function.invFunOn P.q (P.U ×ˢ P.S) (y.1,‖y.2‖), ‖y.2‖⁻¹ • y.2))
      =ᶠ[𝓝 p] w := by
  let D := P.realize hχ hz
  let A (y : Four) := Function.invFunOn P.q (P.U ×ˢ P.S) (y.1,‖y.2‖)
  have hRad : ContinuousAt (fun y : Four => (y.1,‖y.2‖)) p :=
    (continuous_fst.prodMk continuous_snd.norm).continuousAt
  have hA : ContinuousAt A p := hInv.tendsto.comp hRad.tendsto
  have hNear := hA.preimage_mem_nhds ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hRect)
  filter_upwards [hNear,(SeedDiamondRawInputs.seedRicciPhysicalPatch_open P hχ hz).mem_nhds hp] with y hy hS
  obtain ⟨a,ha,hq⟩ := (show (y.1,‖y.2‖) ∈ D.q '' D.patch from hS)
  have ha' := (show a ∈ P.U ×ˢ (P.S ∩ Ioi 0) from ha)
  have hI : A y = a := by
    change Function.invFunOn P.q (P.U ×ˢ P.S) (y.1,‖y.2‖) = a
    rw [← show P.q a = (y.1,‖y.2‖) from hq]
    exact P.injective.leftInvOn_invFunOn ⟨ha'.1,ha'.2.1⟩
  have hRadEq : (P.q a).2 = ‖y.2‖ := congrArg Prod.snd hq
  have hPos : 0 < ‖y.2‖ :=
    hRadEq ▸ (P.fields.orientation a ⟨ha'.1,ha'.2.1⟩ ha'.2.2).1
  have hn : ‖‖y.2‖⁻¹ • y.2‖ = 1 := by simp [norm_smul,hPos.ne']
  have hRead : radialMap P.q (A y) (‖y.2‖⁻¹ • y.2) = y := by
    rw [hI]
    simp [radialMap,show P.q a = (y.1,‖y.2‖) from hq,smul_smul,hPos.ne']
  rw [hF (A y) hy _ hn,hRead]

private theorem seedKomar_polar_jet
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {T : ℝ → ℝ} (hT : ContinuousAt T 0) (hT₀ : T 0 = P.future)
    (hGraph : ∀ r ∈ Icc 0 b, ∃ s ∈ Icc 0 P.rim, P.q (0,s) = (T r,r))
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : Four → E} {η : ℝ} (hη : 0 < η)
    (hw : polarLimit η (fun a n => w (radialMap P.q a n))) :
    ∃ B ≥ (1 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ n : UnitSphere,
      let p : Four := (T r,r • n.val)
      ‖w p‖ ≤ B ∧ ‖fderiv ℝ w p‖ ≤ 2*B/r ∧ DifferentiableAt ℝ w p := by
  obtain ⟨F,hF,hRead⟩ := hw
  let inv := Function.invFunOn P.q (P.U ×ˢ P.S)
  let base (q : QuotientPoint) : QuotientPoint := (q.1-q.2,q.2)
  let G (p : FlatFaceRayPoint) := F (inv (base p.1),p.2)
  have hInv : ContDiffAt ℝ 1 inv (P.future,0) := by
    rw [← P.tip]
    exact P.bondiVertex_inverse_smooth P.zero_u 1
  have hInv₀ : inv (P.future,0) = (0,0) := seedKomar_inverse_vertex P
  have hG (n : Space3) (hn : ‖n‖ = 1) : ContDiffAt ℝ 1 G ((P.future,0),n) := by
    have hBase : ContDiffAt ℝ 1 (fun p : FlatFaceRayPoint => base p.1) ((P.future,0),n) :=
      (contDiffAt_fst.fst.sub contDiffAt_fst.snd).prodMk contDiffAt_fst.snd
    have he : base (P.future,0) = (P.future,0) := by simp [base]
    have hInvB : ContDiffAt ℝ 1 inv (base (P.future,0)) := he.symm ▸ hInv
    have hLift := (hInvB.comp (((P.future,0),n) : FlatFaceRayPoint) hBase).prodMk
      (contDiffAt_snd (p := (((P.future,0),n) : FlatFaceRayPoint)))
    have hFt : ContDiffAt ℝ 1 F (inv (base (P.future,0)),n) := by
      rw [he,hInv₀]
      exact hF n hn 0 ⟨neg_lt_zero.mpr hη,hη⟩ 1
    exact hFt.comp (((P.future,0),n) : FlatFaceRayPoint) hLift
  obtain ⟨B,hB,hGjet⟩ := seedKomar_polar_uniform_jet hG
  refine ⟨B,hB,?_⟩
  have hDates : Tendsto (fun r : ℝ => (T r+r,r)) (𝓝 0) (𝓝 ((P.future,0) : QuotientPoint)) := by
    simpa only [hT₀,add_zero,id_eq] using (hT.tendsto.add tendsto_id).prodMk_nhds tendsto_id
  have hQ : Tendsto (fun r : ℝ => (T r,r)) (𝓝 0) (𝓝 ((P.future,0) : QuotientPoint)) := by
    simpa only [hT₀,id_eq] using hT.tendsto.prodMk_nhds tendsto_id
  have hIDiff := hQ.eventually (hInv.eventually (by simp))
  filter_upwards [nhdsWithin_le_nhds (hDates.eventually hGjet), nhdsWithin_le_nhds hIDiff,
    seedKomar_ray_eventually P hT hT₀ hGraph hη,
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))]
    with r hAt hI ⟨s,hs,hsη,hq,hEq⟩ hr₁ n
  let p : Four := (T r,r • n.val)
  have hrEq : (P.q (0,s)).2 = r := congrArg Prod.snd hq
  have hr : 0 < r := hrEq ▸ (P.fields.orientation (0,s)
    ⟨P.zero_u,P.arc ⟨hs.1.le,hs.2⟩⟩ hs.1).1
  have hpN : ‖p.2‖ = r := seedKomar_norm_on_sphere r hr n
  have hp : p ∈ seedRicciPhysicalPatch (P.realize hχ hz) := by
    change (p.1,‖p.2‖) ∈ P.q '' (P.U ×ˢ (P.S ∩ Ioi 0))
    rw [hpN]
    exact ⟨(0,s),⟨P.zero_u,P.arc ⟨hs.1.le,hs.2⟩,hs.1⟩,hq⟩
  have hpne : p.2 ≠ 0 := norm_ne_zero_iff.mp (hpN.trans_ne hr.ne')
  have hRect : inv (p.1,‖p.2‖) ∈ Ioo (-η) η ×ˢ Ioo 0 η := by
    rw [hpN,show p.1 = T r from rfl,show inv (T r,r) = (0,s) from hEq]
    exact ⟨⟨neg_lt_zero.mpr hη,hη⟩,hs.1,hsη⟩
  have hGerm : G ∘ flatFaceCartesianToRay =ᶠ[𝓝 p] w := by
    have hgc := seedKomar_polar_germ P hχ hz hp
      (show ContinuousAt inv (p.1,‖p.2‖) by rw [hpN]; exact hI.continuousAt)
      hRect hRead
    apply hgc.mono
    intro y hy
    simpa only [Function.comp_apply,G,flatFaceCartesianToRay,base,add_sub_cancel_right] using hy
  have hn := mem_sphere_zero_iff_norm.mp n.property
  have hP : flatFaceCartesianToRay p = ((T r+r,r),n.val) := by
    simpa only [add_sub_cancel_right] using flatFaceCartesianToRay_rayPoint (T r+r) r hr hn
  obtain ⟨hVal,hDer,hSmooth⟩ := hAt n.val hn
  have hSm : ContDiffAt ℝ 1 G (flatFaceCartesianToRay p) := hP.symm ▸ hSmooth
  have hD := hSm.differentiableAt_one.hasFDerivAt.comp p
    (flatFaceCartesianToRay_smooth (m := 1) hpne).differentiableAt_one.hasFDerivAt
  have hDW := hD.congr_of_eventuallyEq hGerm.symm
  refine ⟨?_,?_,hDW.differentiableAt⟩
  · rw [← hGerm.self_of_nhds,Function.comp_apply,hP]
    exact hVal
  · rw [hDW.fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [ContinuousLinearMap.comp_apply]
    have hv := seedKomar_flat_read_derivative hr (le_of_lt hr₁) hpN v
    have hBound : ‖fderiv ℝ G (flatFaceCartesianToRay p)‖ ≤ B := hP.symm ▸ hDer
    calc
      _ ≤ ‖fderiv ℝ G (flatFaceCartesianToRay p)‖ * ‖fderiv ℝ flatFaceCartesianToRay p v‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ B * ((2/r) * ‖v‖) := mul_le_mul hBound hv (norm_nonneg _) (by linarith)
      _ = _ := by ring

end QG.Scalar.Laboratory
