import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterLocalGaugeShiftJets

/-! Quotient derivatives with the forced trace and mixed rows retained. -/

noncomputable section

open Filter
open QG.ScalarModel.Null (QuotientPoint)
open scoped ContDiff Topology

namespace QG.Scalar.Fields

set_option autoImplicit false
set_option maxHeartbeats 2200000

open private seedMaster_localGaugeSectionR seedMaster_localGaugeSectionU
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterLocalGaugeShiftJets
open private seedPolarLie_mixed from QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimShiftJets

theorem flight_frame_ward_lie_jets
    {a : QuotientPoint} {«λ₀» : ℝ}
    {α β y m d A T B U : QuotientPoint → ℝ}
    (hα : ContDiffAt ℝ 2 α a) (hβ : ContDiffAt ℝ 2 β a)
    (hy : ContDiffAt ℝ 2 y a) (hm : DifferentiableAt ℝ m a)
    (hd : DifferentiableAt ℝ d a)
    (hr : fderiv ℝ α a (0,1) = -A a)
    (ht : ∀ᶠ p in 𝓝 a, β p = «λ₀»*p.2*y p/2 - T p)
    (hb : «λ₀» ≠ 0 → ∀ᶠ p in 𝓝 a, fderiv ℝ y p (0,1) = m p * α p - B p)
    (hu : «λ₀» ≠ 0 → ∀ᶠ p in 𝓝 a, U p =
      -fderiv ℝ y p (1,0) + m p * (d p * α p + β p)) :
    let r := a.2
    let β₀ := «λ₀»*r*y a/2
    let βr := «λ₀»/2*(y a+r*m a*α a)
    let βu := «λ₀»*r*fderiv ℝ y a (1,0)/2
    let t := fderiv ℝ T a (0,1)+«λ₀»*r*B a/2
    fderiv ℝ β a (0,1) = βr - t ∧
    fderiv ℝ β a (1,0) = βu - fderiv ℝ T a (1,0) ∧
    («λ₀» ≠ 0 → HasDerivAt (fun s => U (a.1,s))
      (-(fderiv ℝ m a (1,0)*α a+m a*fderiv ℝ α a (1,0)) +
        fderiv ℝ m a (0,1)*(d a*α a+β₀) + m a*(fderiv ℝ d a (0,1)*α a+βr) -
        (-fderiv ℝ B a (1,0) + fderiv ℝ m a (0,1)*T a + m a*(d a*A a+t))) r) := by
  intro r β₀ βr βu t
  have hαd := hα.differentiableAt two_ne_zero
  have hβd := hβ.differentiableAt two_ne_zero
  have hyd := hy.differentiableAt two_ne_zero
  have hRad : ContinuousAt (fun s : ℝ => (a.1,s)) r := continuousAt_const.prodMk continuousAt_id
  have hTime : ContinuousAt (fun s : ℝ => (s,r)) a.1 := continuousAt_id.prodMk continuousAt_const
  let traceTerm (p : QuotientPoint) := «λ₀»*p.2*y p/2
  have hConst : DifferentiableAt ℝ (fun _ : QuotientPoint => «λ₀») a := differentiableAt_const «λ₀»
  have hTraceTerm : DifferentiableAt ℝ traceTerm a := by
    simpa only [traceTerm, div_eq_mul_inv] using
      ((hConst.fun_mul differentiableAt_snd).fun_mul hyd).mul_const (2:ℝ)⁻¹
  have hTraceEq : T =ᶠ[𝓝 a] fun p => traceTerm p - β p := ht.mono fun p hp => by
    dsimp only [traceTerm]
    rw [hp]
    ring
  have hTrace := (hTraceTerm.sub hβd).congr_of_eventuallyEq hTraceEq
  have hBetaEq : β =ᶠ[𝓝 a] fun p => traceTerm p - T p := ht
  have hβrRaw : fderiv ℝ β a (0,1) =
      «λ₀»/2*(y a+r*fderiv ℝ y a (0,1)) - fderiv ℝ T a (0,1) := by
    have hTerm := (((hasDerivAt_id' r).const_mul «λ₀»).fun_mul (seedMaster_localGaugeSectionR hyd)).div_const 2
    have hDeriv := (hTerm.sub (seedMaster_localGaugeSectionR hTrace)).congr_of_eventuallyEq
      (hBetaEq.comp_tendsto hRad)
    exact ((seedMaster_localGaugeSectionR hβd).unique hDeriv).trans (by ring)
  have hWeighted : «λ₀»*fderiv ℝ y a (0,1) = «λ₀»*(m a*α a-B a) := by
    by_cases hAngular : «λ₀» = 0
    · simp only [hAngular, zero_mul]
    · rw [(hb hAngular).self_of_nhds]
  have hβr : fderiv ℝ β a (0,1) = βr - t := by
    rw [hβrRaw]
    dsimp only [βr,t]
    linear_combination (r/2)*hWeighted
  have hβu : fderiv ℝ β a (1,0) = βu - fderiv ℝ T a (1,0) := by
    have hTerm := ((seedMaster_localGaugeSectionU hyd).const_mul («λ₀»*r)).div_const 2
    have hDeriv := (hTerm.sub (seedMaster_localGaugeSectionU hTrace)).congr_of_eventuallyEq
      (hBetaEq.comp_tendsto hTime)
    exact (seedMaster_localGaugeSectionU hβd).unique hDeriv
  refine ⟨hβr, hβu, fun hAngular => ?_⟩
  let yr (p : QuotientPoint) := fderiv ℝ y p (0,1)
  let yu (p : QuotientPoint) := fderiv ℝ y p (1,0)
  have hyr : DifferentiableAt ℝ yr a :=
    ((hy.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const).differentiableAt_one
  have hyu : DifferentiableAt ℝ yu a :=
    ((hy.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const).differentiableAt_one
  have hYrEq : yr =ᶠ[𝓝 a] fun p => m p*α p - B p := hb hAngular
  have hBEq : B =ᶠ[𝓝 a] fun p => m p*α p - yr p := hYrEq.mono fun p hp => by
    change B p = m p*α p - yr p
    rw [hp]
    ring
  have hBd := ((hm.fun_mul hαd).sub hyr).congr_of_eventuallyEq hBEq
  have hMixed : HasDerivAt (fun s => yu (a.1,s))
      (fderiv ℝ m a (1,0)*α a + m a*fderiv ℝ α a (1,0) - fderiv ℝ B a (1,0)) r := by
    refine (seedMaster_localGaugeSectionR hyu).congr_deriv ?_
    change fderiv ℝ (fun p => fderiv ℝ y p (1,0)) a (0,1) = _
    rw [seedPolarLie_mixed hy]
    change fderiv ℝ yr a (1,0) = _
    rw [hYrEq.fderiv_eq, fderiv_fun_sub (hm.fun_mul hαd) hBd, fderiv_fun_mul hm hαd,
      _root_.sub_apply, _root_.add_apply, _root_.smul_apply, _root_.smul_apply]
    simp only [smul_eq_mul, mul_comm, add_comm]
  have hShiftEq : U =ᶠ[𝓝 a] fun p => -yu p + m p*(d p*α p+β p) := hu hAngular
  have hα' := (seedMaster_localGaugeSectionR hαd).congr_deriv hr
  have hβ' := (seedMaster_localGaugeSectionR hβd).congr_deriv hβr
  have hProd := (seedMaster_localGaugeSectionR hm).mul
    (((seedMaster_localGaugeSectionR hd).mul hα').add hβ')
  refine ((hMixed.neg.add hProd).congr_of_eventuallyEq (hShiftEq.comp_tendsto hRad)).congr_deriv ?_
  have hβ₀ : β a = β₀ - T a := ht.self_of_nhds
  change -(fderiv ℝ m a (1,0)*α a + m a*fderiv ℝ α a (1,0) - fderiv ℝ B a (1,0)) +
    (fderiv ℝ m a (0,1)*(d a*α a+β a) +
      m a*(fderiv ℝ d a (0,1)*α a+d a*(-A a)+(βr-t))) = _
  rw [hβ₀]
  ring

end QG.Scalar.Fields
