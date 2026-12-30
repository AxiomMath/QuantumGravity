import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimShift

/-! Ordinary quotient derivatives of the residual shift at the marked rim. -/

noncomputable section

open Filter Matrix MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint Harmonics ModeIndex angular sphereGradient)
open QG.Canonical.Null (Bondi completeIn polarGauge)
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedTrace_integral_smoothAt from QG.Scalar.Measurements.NullFaces.MasterFields.SeedTraceAngular
open private sphereGradient_component_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem seedPolarLie_sectionR {f : QuotientPoint → ℝ} {r : ℝ}
    (h : DifferentiableAt ℝ f (0,r)) :
    HasDerivAt (fun s => f (0,s)) (fderiv ℝ f (0,r) (0,1)) r :=
  h.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_const r (0:ℝ)).prodMk (hasDerivAt_id' r))

private theorem seedPolarLie_sectionU {f : QuotientPoint → ℝ} {r : ℝ}
    (h : DifferentiableAt ℝ f (0,r)) :
    HasDerivAt (fun u => f (u,r)) (fderiv ℝ f (0,r) (1,0)) 0 :=
  h.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const _ _))

private theorem seedPolarLie_mixed {f : QuotientPoint → ℝ} {a : QuotientPoint}
    (h : ContDiffAt ℝ 2 f a) :
    fderiv ℝ (fun u => fderiv ℝ f u (1,0)) a (0,1) =
      fderiv ℝ (fun u => fderiv ℝ f u (0,1)) a (1,0) := by
  have hF := (h.fderiv_right (m := 1) (by decide)).differentiableAt_one
  rw [fderiv_clm_apply hF (differentiableAt_const ((1,0) : QuotientPoint)),
    fderiv_clm_apply hF (differentiableAt_const ((0,1) : QuotientPoint))]
  simpa only [_root_.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    fderiv_const_apply,_root_.zero_apply,map_zero,zero_add] using
    (h.isSymmSndFDerivAt (by simp)).eq (0,1) (1,0)

private theorem seedPolarLie_coefficientsContDiff (H : Harmonics) (j : ModeIndex)
    {X : FlatFaceRayPoint → FlatFaceRayPoint} {a : QuotientPoint}
    (hX : ∀ n : Angle, ContDiffAt ℝ 2 X (a,n.val)) :
    ContDiffAt ℝ 2 (seedPolarLieAlpha H j X) a ∧
    ContDiffAt ℝ 2 (seedPolarLieBeta H j X) a ∧
    ContDiffAt ℝ 2 (seedPolarLieY H j X) a := by
  let Y (p : FlatFaceRayPoint) := H.atMode j p.2
  have hY (n : Angle) : ContDiffAt ℝ 2 Y (a,n.val) :=
    (H.smooth j.degree j.component 2).contDiffAt.comp (a,n.val) contDiffAt_snd
  refine ⟨seedTrace_integral_smoothAt 2 (fun n => (hX n).fst.fst.mul (hY n)),
    seedTrace_integral_smoothAt 2 (fun n => (hX n).fst.snd.mul (hY n)),?_⟩
  let F := seedPolarLieAngularRead H j (fun p => (X p).2)
  have hF (n : Angle) : ContDiffAt ℝ 2 F (a,n.val) := by
    have hn := norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp n.property).trans_ne one_ne_zero)
    exact ContDiffAt.sum fun i _ =>
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp (a,n.val) (hX n).snd).mul
        (((sphereGradient_component_smooth (H.smooth j.degree j.component 4) i hn).of_le
          (by decide : (2 : ℕ∞ω) ≤ 3)).comp (a,n.val) contDiffAt_snd)
  exact (seedTrace_integral_smoothAt 2 hF).div_const (angular j)

theorem SeedDiamondRawInputs.signedGreen_rimShiftJets
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, completeIn D J → Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := ScalarModel.Null.movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ (H : Harmonics) (j : ModeIndex), 2 < angular j →
      let r := D.rim
      let a : QuotientPoint := (0,r)
      let X := P.polarLieCoordinate ξ
      let α := seedPolarLieAlpha H j X
      let β := seedPolarLieBeta H j X
      let y := seedPolarLieY H j X
      let m (q : QuotientPoint) := P.fields.k q/q.2^2
      let d (q : QuotientPoint) := P.fields.V q/q.2
      let βr := angular j/2*(y a+r*m a*α a)
      let βu := angular j*r*(fderiv ℝ y a (1,0))/2
      fderiv ℝ β a (0,1) = βr ∧ fderiv ℝ β a (1,0) = βu ∧
      HasDerivAt (seedProjectedShift D H j v.1)
        (-(fderiv ℝ m a (1,0)*α a+m a*fderiv ℝ α a (1,0)) +
          fderiv ℝ m a (0,1)*(d a*α a+β a) + m a*(fderiv ℝ d a (0,1)*α a+βr)) r := by
  intro D J R A hJ hR hA ξ v hGauge hBondi H j hj r a X α β y m d βr βu
  have hProjected := P.signedGreen_rimProjectedGauge hχ hz hJ hR hA hGauge hBondi H j hj
  have hPoint := hProjected.self_of_nhds
  have ha : a ∈ D.patch := hPoint.1
  have hU : a ∈ P.U ×ˢ P.S := ⟨ha.1,ha.2.1⟩
  have hr : 0 < r := ha.2.2
  have hX (n : Angle) := P.polarLieCoordinate_smooth_cut hχ hz ha 2
    (fun n => hGauge.1 a ha n.val (mem_sphere_zero_iff_norm.mp n.property) 2) n
  obtain ⟨hα,hβ,hy⟩ := seedPolarLie_coefficientsContDiff H j hX
  have hY : ContDiffAt ℝ 2 y a := hy
  have hαd : DifferentiableAt ℝ α a := hα.differentiableAt two_ne_zero
  have hβd : DifferentiableAt ℝ β a := hβ.differentiableAt two_ne_zero
  have hyd : DifferentiableAt ℝ y a := hY.differentiableAt two_ne_zero
  have hNear := (P.open_u.prod P.open_s).mem_nhds hU
  have hk := ((contDiffOn_infty.mp P.fields.smooth.1 1).contDiffAt hNear).differentiableAt_one
  have hV := ((contDiffOn_infty.mp P.fields.smooth.2.1 1).contDiffAt hNear).differentiableAt_one
  have hRadius : DifferentiableAt ℝ (fun q : QuotientPoint => q.2) a := differentiableAt_snd
  have hm : DifferentiableAt ℝ m a := by
    change DifferentiableAt ℝ (fun q : QuotientPoint => P.fields.k q/q.2^2) a
    simp_rw [div_eq_mul_inv]
    exact hk.fun_mul ((hRadius.fun_pow 2).inv (pow_ne_zero 2 hr.ne'))
  have hd : DifferentiableAt ℝ d a := by
    change DifferentiableAt ℝ (fun q : QuotientPoint => P.fields.V q/q.2) a
    simp_rw [div_eq_mul_inv]
    exact hV.fun_mul (hRadius.inv (show (fun q : QuotientPoint => q.2) a ≠ 0 from hr.ne'))
  have hαr : fderiv ℝ α a (0,1) = 0 := hPoint.2.1
  have hyr : fderiv ℝ y a (0,1) = m a*α a := hPoint.2.2.1
  have hβEq : β =ᶠ[𝓝 a] fun q => angular j*q.2*y q/2 := hProjected.mono fun q hq => hq.2.2.2
  have hyEq : (fun q => fderiv ℝ y q (0,1)) =ᶠ[𝓝 a] fun q => m q*α q :=
    hProjected.mono fun q hq => hq.2.2.1
  have hRad : ContinuousAt (fun s : ℝ => ((0:ℝ),s)) r := continuousAt_const.prodMk continuousAt_id
  have hTime : ContinuousAt (fun u : ℝ => (u,r)) 0 := continuousAt_id.prodMk continuousAt_const
  have hβr : fderiv ℝ β a (0,1) = βr := by
    have h := ((((hasDerivAt_id' r).const_mul (angular j)).fun_mul
      ((seedPolarLie_sectionR hyd).congr_deriv hyr)).div_const 2).congr_of_eventuallyEq (hβEq.comp_tendsto hRad)
    refine ((seedPolarLie_sectionR hβd).unique h).trans ?_
    change _ = angular j/2*(y a+r*m a*α a)
    ring
  have hβu : fderiv ℝ β a (1,0) = βu := by
    have h := (((seedPolarLie_sectionU hyd).const_mul (angular j*r)).div_const 2).congr_of_eventuallyEq
      (hβEq.comp_tendsto hTime)
    exact (seedPolarLie_sectionU hβd).unique h
  have hYU : HasDerivAt (fun s => fderiv ℝ y (0,s) (1,0))
      (fderiv ℝ m a (1,0)*α a+m a*fderiv ℝ α a (1,0)) r := by
    have h := ((hY.fderiv_right (m := 1) (by decide)).clm_apply
      (contDiffAt_const (c := ((1,0) : QuotientPoint)))).differentiableAt_one
    refine (seedPolarLie_sectionR h).congr_deriv ?_
    rw [seedPolarLie_mixed hY,hyEq.fderiv_eq,fderiv_fun_mul hm hαd,
      _root_.add_apply,_root_.smul_apply,_root_.smul_apply]
    simp only [smul_eq_mul, mul_comm, add_comm]
  refine ⟨hβr,hβu,?_⟩
  have hEq := P.signedGreen_rimShift hχ hz hJ hR hA hGauge H j hj
  have hα' := (seedPolarLie_sectionR hαd).congr_deriv hαr
  have hβ' := (seedPolarLie_sectionR hβd).congr_deriv hβr
  have hProd := (seedPolarLie_sectionR hm).mul (((seedPolarLie_sectionR hd).mul hα').add hβ')
  apply (hYU.neg.add hProd).congr_of_eventuallyEq hEq |>.congr_deriv
  change -(fderiv ℝ m a (1,0)*α a+m a*fderiv ℝ α a (1,0)) +
    (fderiv ℝ m a (0,1)*(d a*α a+β a) +
      m a*(fderiv ℝ d a (0,1)*α a+d a*0+βr)) = _
  ring

end QG.Scalar.Laboratory
