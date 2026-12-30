import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedClockSphere
import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimGauge

/-! The scalar whose gradient gives the weighted radial Komar shift. -/

noncomputable section

open Filter Set QG.ScalarModel
open QG.ScalarModel.Null (QuotientPoint)
open QG.Canonical.Null (Diamond)
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1400000

private theorem seedFluxKomarShift_onLine
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {γ : ℝ → E} {p u : E}
    (hγ : HasDerivAt γ u 0) (hp : γ 0 = p) (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun s => f (γ s)) (fderiv ℝ f p u) 0 := by
  have h : HasFDerivAt f (fderiv ℝ f p) (γ 0) := hp.symm ▸ hf.hasFDerivAt
  exact h.comp_hasDerivAt 0 hγ

private theorem seedFluxKomarShift_partial
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {p : E} (hf : ContDiffAt ℝ 2 f p) (v : E) :
    ContDiffAt ℝ 1 (fun q => fderiv ℝ f q v) p :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

private theorem seedFluxKomarShift_swap
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {p : E} (hf : ContDiffAt ℝ 2 f p) (u v : E) :
    fderiv ℝ (fun q => fderiv ℝ f q u) p v = fderiv ℝ (fun q => fderiv ℝ f q v) p u := by
  have he (w : E) : fderiv ℝ (fun q => fderiv ℝ f q w) p =
      (ContinuousLinearMap.apply ℝ F w).comp (fderiv ℝ (fderiv ℝ f) p) :=
    ((ContinuousLinearMap.apply ℝ F w).hasFDerivAt.comp p
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt)).fderiv
  rw [he, he, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  exact hf.isSymmSndFDerivAt (by norm_num) v u

private theorem seedFluxKomarShift_calculus
    {r : ℝ} (hr : r ≠ 0) {n w : Space3} {m d : QuotientPoint → ℝ}
    {α β W S : FlatFaceRayPoint → ℝ} :
    let a : QuotientPoint := (0,r)
    let p : FlatFaceRayPoint := (a,n)
    let R : FlatFaceRayPoint := ((0,1),0)
    let U : FlatFaceRayPoint := ((1,0),0)
    let A : FlatFaceRayPoint := (0,w)
    let partialAt (F : FlatFaceRayPoint → ℝ) (v q : FlatFaceRayPoint) := fderiv ℝ F q v
    DifferentiableAt ℝ m a → DifferentiableAt ℝ d a →
    ContDiffAt ℝ 2 α p → ContDiffAt ℝ 2 β p → ContDiffAt ℝ 2 W p →
    DifferentiableAt ℝ S p →
    fderiv ℝ (partialAt α R) p A = 0 →
    (∀ᶠ q in 𝓝 a, partialAt W R (q,n) = m q * partialAt α A (q,n)) →
    (∀ᶠ q in 𝓝 a, S (q,n) = q.2^2 * (m q * (d q * partialAt α A (q,n) + partialAt β A (q,n)) -
      partialAt W U (q,n))) →
    partialAt S R p - 2*S p/r =
      r^2 * fderiv ℝ (fun y : Space3 =>
        fderiv ℝ m a (0,1) * (d a * α (a,y) + β (a,y)) +
        m a * (fderiv ℝ d a (0,1) * α (a,y) + partialAt β R (a,y)) -
        fderiv ℝ m a (1,0) * α (a,y) - m a * partialAt α U (a,y)) n w := by
  intro a p R U A partialAt hm hd hα hβ hW hS hαRA hGauge hShift
  let qr (s : ℝ) : QuotientPoint := (0,r+s)
  let qu (s : ℝ) : QuotientPoint := (s,r)
  let pr (s : ℝ) : FlatFaceRayPoint := (qr s,n)
  let pu (s : ℝ) : FlatFaceRayPoint := (qu s,n)
  let pa (s : ℝ) : Space3 := n+s • w
  let qa (s : ℝ) : FlatFaceRayPoint := (a,pa s)
  have hqr : HasDerivAt qr (0,1) 0 :=
    (hasDerivAt_const 0 (0 : ℝ)).prodMk ((hasDerivAt_id' 0).const_add r)
  have hqu : HasDerivAt qu (1,0) 0 := (hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 r)
  have hqr₀ : qr 0 = a := by simp [qr,a]
  have hqu₀ : qu 0 = a := rfl
  have hpr₀ : pr 0 = p := congrArg (fun q => (q,n)) hqr₀
  have hpr : HasDerivAt pr R 0 := hqr.prodMk (hasDerivAt_const 0 n)
  have hpu : HasDerivAt pu U 0 := hqu.prodMk (hasDerivAt_const 0 n)
  have hpa : HasDerivAt pa w 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add n
  have hpa₀ : pa 0 = n := by simp [pa]
  have hqa : HasDerivAt qa A 0 := (hasDerivAt_const 0 a).prodMk hpa
  have hqa₀ : qa 0 = p := congrArg (fun y => (a,y)) hpa₀
  have hquT : Tendsto qu (𝓝 0) (𝓝 a) := by simpa only [hqu₀] using hqu.continuousAt.tendsto
  have hWR := seedFluxKomarShift_onLine hpu rfl (seedFluxKomarShift_partial hW R).differentiableAt_one
  have hmU := seedFluxKomarShift_onLine hqu hqu₀ hm
  have hαAU := seedFluxKomarShift_onLine hpu rfl (seedFluxKomarShift_partial hα A).differentiableAt_one
  have hWRU : fderiv ℝ (partialAt W U) p R =
      fderiv ℝ m a (1,0) * partialAt α A p + m a * fderiv ℝ (partialAt α U) p A := by
    have hGaugeEq : (fun s => partialAt W R (pu s)) =ᶠ[𝓝 0]
        (fun s => m (qu s) * partialAt α A (pu s)) := hquT.eventually hGauge
    have hEq := hWR.unique ((hmU.fun_mul hαAU).congr_of_eventuallyEq hGaugeEq)
    change fderiv ℝ (partialAt W R) p U =
      fderiv ℝ m a (1,0) * partialAt α A p + m a * fderiv ℝ (partialAt α A) p U at hEq
    rwa [seedFluxKomarShift_swap hW R U, seedFluxKomarShift_swap hα A U] at hEq
  have hαAR : fderiv ℝ (partialAt α A) p R = 0 :=
    (seedFluxKomarShift_swap hα A R).trans hαRA
  have hmR := seedFluxKomarShift_onLine hqr hqr₀ hm
  have hdR := seedFluxKomarShift_onLine hqr hqr₀ hd
  have hαAG := seedFluxKomarShift_onLine hpr hpr₀ (seedFluxKomarShift_partial hα A).differentiableAt_one
  have hβAG := seedFluxKomarShift_onLine hpr hpr₀ (seedFluxKomarShift_partial hβ A).differentiableAt_one
  have hWU := seedFluxKomarShift_onLine hpr hpr₀ (seedFluxKomarShift_partial hW U).differentiableAt_one
  let F (s : ℝ) := m (qr s) * (d (qr s) * partialAt α A (pr s) + partialAt β A (pr s)) - partialAt W U (pr s)
  let L (y : Space3) :=
    fderiv ℝ m a (0,1) * (d a * α (a,y) + β (a,y)) +
      m a * (fderiv ℝ d a (0,1) * α (a,y) + partialAt β R (a,y)) -
      fderiv ℝ m a (1,0) * α (a,y) - m a * partialAt α U (a,y)
  have hFA := ((hmR.fun_mul ((hdR.fun_mul hαAG).add hβAG)).sub hWU)
  have hαA := seedFluxKomarShift_onLine hqa hqa₀ (hα.differentiableAt (by norm_num))
  have hβA := seedFluxKomarShift_onLine hqa hqa₀ (hβ.differentiableAt (by norm_num))
  have hβRA := seedFluxKomarShift_onLine hqa hqa₀ (seedFluxKomarShift_partial hβ R).differentiableAt_one
  have hαUA := seedFluxKomarShift_onLine hqa hqa₀ (seedFluxKomarShift_partial hα U).differentiableAt_one
  have hLA := (((((hαA.const_mul (d a)).add hβA).const_mul (fderiv ℝ m a (0,1))).add
    (((hαA.const_mul (fderiv ℝ d a (0,1))).add hβRA).const_mul (m a))).sub
      (hαA.const_mul (fderiv ℝ m a (1,0)))).sub (hαUA.const_mul (m a))
  have hL : DifferentiableAt ℝ L n := by
    have hLine : ContDiffAt ℝ 2 (fun y : Space3 => (a,y)) n :=
      contDiffAt_const.prodMk contDiffAt_id
    have hαy := (hα.comp n hLine).differentiableAt (by norm_num)
    have hβy := (hβ.comp n hLine).differentiableAt (by norm_num)
    have hβry := ((seedFluxKomarShift_partial hβ R).comp n (hLine.of_le (by norm_num))).differentiableAt_one
    have hαuy := ((seedFluxKomarShift_partial hα U).comp n (hLine.of_le (by norm_num))).differentiableAt_one
    exact (((((hαy.const_mul (d a)).add hβy).const_mul (fderiv ℝ m a (0,1))).add
      (((hαy.const_mul (fderiv ℝ d a (0,1))).add hβry).const_mul (m a))).sub
        (hαy.const_mul (fderiv ℝ m a (1,0)))).sub (hαuy.const_mul (m a))
  have hLF := (seedFluxKomarShift_onLine hpa hpa₀ hL).unique hLA
  have hF : HasDerivAt F (fderiv ℝ L n w) 0 := by
    apply hFA.congr_deriv
    rw [hLF, hqr₀, hpr₀, hαAR, hWRU, seedFluxKomarShift_swap hβ A R]
    simp only [Pi.add_apply, hqr₀, hpr₀, partialAt]
    ring
  have hPow : HasDerivAt (fun s : ℝ => (r+s)^2) (2*r) 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).const_add r).pow 2 using 1
    norm_num
  have hSS : HasDerivAt (fun s => (r+s)^2 * F s) (2*r*F 0 + r^2*fderiv ℝ L n w) 0 := by
    simpa only [add_zero] using hPow.fun_mul hF
  have hqrT : Tendsto qr (𝓝 0) (𝓝 a) := by simpa only [hqr₀] using hqr.continuousAt.tendsto
  have hShiftEq : (fun s => S (pr s)) =ᶠ[𝓝 0] (fun s => (r+s)^2 * F s) := hqrT.eventually hShift
  have hInit := hShiftEq.eq_of_nhds
  rw [hpr₀, add_zero] at hInit
  have hDeriv := (seedFluxKomarShift_onLine hpr hpr₀ hS).unique
    (hSS.congr_of_eventuallyEq hShiftEq)
  change partialAt S R p - 2*S p/r = r^2 * fderiv ℝ L n w
  rw [show partialAt S R p = _ from hDeriv, hInit]
  field_simp [hr]
  ring

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {b : ℝ}

/-- The scalar primitive of the weighted shift at the marked rim. -/
def seedFluxKomarQ (D : Diamond e b z) (X : FlatFaceRayPoint → FlatFaceRayPoint)
    (n : Space3) : ℝ :=
  let r := D.rim
  let a : QuotientPoint := (0,r)
  let p : FlatFaceRayPoint := (a,n)
  let m (q : QuotientPoint) := D.k q / q.2^2
  let d (q : QuotientPoint) := D.V q / q.2
  let α := (X p).1.1
  let β := (X p).1.2
  let βr := (fderiv ℝ X p ((0,1),0)).1.2
  let αu := (fderiv ℝ X p ((1,0),0)).1.1
  r^4 / D.k a *
    (fderiv ℝ m a (0,1) * (d a * α + β) + m a * (fderiv ℝ d a (0,1) * α + βr) -
      fderiv ℝ m a (1,0) * α - m a * αu)

end QG.Scalar.Laboratory
