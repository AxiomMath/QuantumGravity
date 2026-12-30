import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterLocalGaugeProjected
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterLocalGaugeShift
import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimShiftJets
import QG.Scalar.Measurements.NullFaces.Flux.SeedLowRimGauge
import QG.Scalar.Measurements.NullFaces.Flux.SeedLowRimShift

/-! Ordinary quotient derivatives of the residual shift at a positive areal cut. -/

noncomputable section

open Filter Matrix MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint Harmonics ModeIndex angular sphereGradient)
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedPolarLie_mixed
  seedPolarLie_coefficientsContDiff from QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimShiftJets

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem seedMaster_localGaugeSectionR {f : QuotientPoint → ℝ} {a : QuotientPoint}
    (h : DifferentiableAt ℝ f a) :
    HasDerivAt (fun s => f (a.1,s)) (fderiv ℝ f a (0,1)) a.2 :=
  h.hasFDerivAt.comp_hasDerivAt a.2 ((hasDerivAt_const a.2 a.1).prodMk (hasDerivAt_id' a.2))

private theorem seedMaster_localGaugeSectionU {f : QuotientPoint → ℝ} {a : QuotientPoint}
    (h : DifferentiableAt ℝ f a) :
    HasDerivAt (fun u => f (u,a.2)) (fderiv ℝ f a (1,0)) a.1 :=
  h.hasFDerivAt.comp_hasDerivAt a.1 ((hasDerivAt_id' a.1).prodMk (hasDerivAt_const _ _))

theorem SeedDiamondRawInputs.seedMaster_localGaugeShiftJets
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {a : QuotientPoint} {ξ : Four → Four} {v : Source}
    (hNear : seedMasterLocalLie (P.realize hχ hz) v ξ a) (H : Harmonics) (j : ModeIndex) :
    let D := P.realize hχ hz
    let r := a.2
    let X := P.polarLieCoordinate ξ
    let α := seedPolarLieAlpha H j X
    let β := seedPolarLieBeta H j X
    let y := seedPolarLieY H j X
    let m (q : QuotientPoint) := P.fields.k q/q.2^2
    let d (q : QuotientPoint) := P.fields.V q/q.2
    let βr := angular j/2*(y a+r*m a*α a)
    let βu := angular j*r*(fderiv ℝ y a (1,0))/2
    fderiv ℝ β a (0,1) = βr ∧ fderiv ℝ β a (1,0) = βu ∧
    (angular j ≠ 0 → HasDerivAt (fun s => seedMasterReadShift D H j v.1 (a.1,s))
      (-(fderiv ℝ m a (1,0)*α a+m a*fderiv ℝ α a (1,0)) +
        fderiv ℝ m a (0,1)*(d a*α a+β a) + m a*(fderiv ℝ d a (0,1)*α a+βr)) r) := by
  intro D r X α β y m d βr βu
  have hProjected := P.seedMaster_localGaugeProjected hχ hz hNear H j
  have hPoint := hProjected.self_of_nhds
  have ha : a ∈ D.patch := hPoint.1
  have hU : a ∈ P.U ×ˢ P.S := ⟨ha.1,ha.2.1⟩
  have hr : 0 < r := ha.2.2
  have hX (n : Angle) := P.polarLieCoordinate_smooth_cut hχ hz ha 2
    (fun n => (hNear.self_of_nhds.2 n).1) n
  obtain ⟨hα,hβ,hy⟩ := seedPolarLie_coefficientsContDiff H j hX
  have hY : ContDiffAt ℝ 2 y a := hy
  have hαd : DifferentiableAt ℝ α a := hα.differentiableAt two_ne_zero
  have hβd : DifferentiableAt ℝ β a := hβ.differentiableAt two_ne_zero
  have hyd : DifferentiableAt ℝ y a := hY.differentiableAt two_ne_zero
  have hDomain := (P.open_u.prod P.open_s).mem_nhds hU
  have hk := ((contDiffOn_infty.mp P.fields.smooth.1 1).contDiffAt hDomain).differentiableAt_one
  have hV := ((contDiffOn_infty.mp P.fields.smooth.2.1 1).contDiffAt hDomain).differentiableAt_one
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
  have hβEq : β =ᶠ[𝓝 a] fun q => angular j*q.2*y q/2 := hProjected.mono fun q hq => hq.2.2.2
  have hRad : ContinuousAt (fun s : ℝ => (a.1,s)) r := continuousAt_const.prodMk continuousAt_id
  have hTime : ContinuousAt (fun u : ℝ => (u,r)) a.1 := continuousAt_id.prodMk continuousAt_const
  have hβr : fderiv ℝ β a (0,1) = βr := by
    by_cases hj : angular j = 0
    · have hZero : β =ᶠ[𝓝 a] (fun _ : QuotientPoint => (0 : ℝ)) := by simpa [hj] using hβEq
      simp [hZero.fderiv_eq,βr,hj]
    have hyr : fderiv ℝ y a (0,1) = m a*α a := hPoint.2.2.1 hj
    have h := ((((hasDerivAt_id' r).const_mul (angular j)).fun_mul
      ((seedMaster_localGaugeSectionR hyd).congr_deriv hyr)).div_const 2).congr_of_eventuallyEq (hβEq.comp_tendsto hRad)
    refine ((seedMaster_localGaugeSectionR hβd).unique h).trans ?_
    change _ = angular j/2*(y a+r*m a*α a)
    ring
  have hβu : fderiv ℝ β a (1,0) = βu := by
    have h := (((seedMaster_localGaugeSectionU hyd).const_mul (angular j*r)).div_const 2).congr_of_eventuallyEq
      (hβEq.comp_tendsto hTime)
    exact (seedMaster_localGaugeSectionU hβd).unique h
  refine ⟨hβr,hβu,fun hj => ?_⟩
  have hyEq : (fun q => fderiv ℝ y q (0,1)) =ᶠ[𝓝 a] fun q => m q*α q :=
    hProjected.mono fun q hq => hq.2.2.1 hj
  have hYU : HasDerivAt (fun s => fderiv ℝ y (a.1,s) (1,0))
      (fderiv ℝ m a (1,0)*α a+m a*fderiv ℝ α a (1,0)) r := by
    have h := ((hY.fderiv_right (m := 1) (by decide)).clm_apply
      (contDiffAt_const (c := ((1,0) : QuotientPoint)))).differentiableAt_one
    refine (seedMaster_localGaugeSectionR h).congr_deriv ?_
    rw [seedPolarLie_mixed hY,hyEq.fderiv_eq,fderiv_fun_mul hm hαd,
      _root_.add_apply,_root_.smul_apply,_root_.smul_apply]
    simp only [smul_eq_mul, mul_comm, add_comm]
  have hShiftEq : seedMasterReadShift D H j v.1 =ᶠ[𝓝 a] fun q =>
      -fderiv ℝ y q (1,0) + m q*(d q*α q+β q) :=
    P.seedMaster_localGaugeShift hχ hz hNear H j hj
  have hEq := hShiftEq.comp_tendsto hRad
  have hα' := (seedMaster_localGaugeSectionR hαd).congr_deriv hαr
  have hβ' := (seedMaster_localGaugeSectionR hβd).congr_deriv hβr
  have hProd := (seedMaster_localGaugeSectionR hm).mul (((seedMaster_localGaugeSectionR hd).mul hα').add hβ')
  apply (hYU.neg.add hProd).congr_of_eventuallyEq hEq |>.congr_deriv
  change -(fderiv ℝ m a (1,0)*α a+m a*fderiv ℝ α a (1,0)) +
    (fderiv ℝ m a (0,1)*(d a*α a+β a) +
      m a*(fderiv ℝ d a (0,1)*α a+d a*0+βr)) = _
  ring

end QG.Scalar.Laboratory
