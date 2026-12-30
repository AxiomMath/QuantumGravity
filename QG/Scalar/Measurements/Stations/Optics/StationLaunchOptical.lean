import QG.Scalar.Measurements.Stations.Optics.StationOpticalSlice

/-! The two signed optical clocks separate points and tangent vectors. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open ScalarModel.Null

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {τ ε : ℝ} {ψ α v : QuotientPoint → ℝ} {F : QuotientPoint → QuotientPoint}
    (A : StationOpticalSlice τ ε ψ α v F)

private def launchReflect : QuotientPoint →L[ℝ] QuotientPoint :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))

private theorem launchReflect_mem {p : QuotientPoint} (hp : p ∈ stationOpticalSquare ε) :
    launchReflect p ∈ stationOpticalSquare ε :=
  ⟨hp.1,neg_lt_neg hp.2.2,by change -p.2 < ε; simpa using neg_lt_neg hp.2.1⟩

include A in
theorem StationOpticalSlice.launchInj : InjOn F (stationOpticalSquare ε) := by
  let J := Ioo (-2*ε) (2*ε)
  have hK (s : ℝ) (hs : s ∈ J) : ContDiffAt ℝ ∞ A.K s ∧ deriv A.K s < 0 := by
    have hs' : s/2 ∈ stationOpticalInterval ε :=
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simpa only [add_halves] using A.speed (s/2,s/2) ⟨hs',hs'⟩
  have hAnti : StrictAntiOn A.K J := strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (fun s hs => (hK s hs).1.continuousAt.continuousWithinAt)
    (fun s hs => (hK s (interior_subset hs)).2)
  have hJ (p : QuotientPoint) (hp : p ∈ stationOpticalSquare ε) : p.1+p.2 ∈ J :=
    ⟨by linarith [hp.1.1,hp.2.1],by linarith [hp.1.2,hp.2.2]⟩
  have hPlus {p q : QuotientPoint} (hp : p ∈ stationOpticalSquare ε)
      (hq : q ∈ stationOpticalSquare ε) (he : F p = F q) : p.1+p.2 = q.1+q.2 :=
    hAnti.injOn (hJ p hp) (hJ q hq) (by rw [← A.clock p hp,he,A.clock q hq])
  intro p hp q hq he
  have h := hPlus hp hq he
  have h' : p.1 + -p.2 = q.1 + -q.2 :=
    hPlus (launchReflect_mem hp) (launchReflect_mem hq) (by
      change F (p.1,-p.2) = F (q.1,-q.2)
      rw [A.reflect p hp,A.reflect q hq,he])
  exact Prod.ext (by linarith) (by linarith)

include A in
theorem StationOpticalSlice.launchDerivative {p : QuotientPoint} (hp : p ∈ stationOpticalSquare ε) :
    Function.Bijective (fderiv ℝ F p) := by
  have hOpen : IsOpen (stationOpticalSquare ε) := isOpen_Ioo.prod isOpen_Ioo
  have hF (q : QuotientPoint) (hq : q ∈ stationOpticalSquare ε) : DifferentiableAt ℝ F q :=
    (A.smooth.contDiffAt (hOpen.mem_nhds hq)).differentiableAt (by simp)
  have hPlus (q : QuotientPoint) (hq : q ∈ stationOpticalSquare ε)
      (w : QuotientPoint) (hw : fderiv ℝ F q w = 0) : w.1+w.2 = 0 := by
    have hEq : A.C ∘ F =ᶠ[𝓝 q] fun r => A.K (r.1+r.2) :=
      (hOpen.eventually_mem hq).mono fun r hr => A.clock r hr
    have hd := (A.slope _ (A.image q hq)).1.hasFDerivAt.comp q (hF q hq).hasFDerivAt
    have hSum : HasFDerivAt (fun r : QuotientPoint => r.1+r.2)
        (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
      (hasFDerivAt_fst (p := q)).add (hasFDerivAt_snd (p := q))
    have hk := ((A.speed q hq).1.differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt q hSum
    have h := congrArg (fun L : QuotientPoint →L[ℝ] ℝ => L w)
      (hd.fderiv.symm.trans (hEq.fderiv_eq.trans hk.fderiv))
    simp only [ContinuousLinearMap.comp_apply,hw,map_zero] at h
    change 0 = deriv A.K (q.1+q.2) * (w.1+w.2) at h
    exact (mul_eq_zero.mp h.symm).resolve_left (A.speed q hq).2.ne
  have hi : Function.Injective (fderiv ℝ F p) := by
    apply (injective_iff_map_eq_zero (fderiv ℝ F p).toLinearMap).mpr
    intro w hw
    change fderiv ℝ F p w = 0 at hw
    have h := hPlus p hp w hw
    have he : F ∘ launchReflect =ᶠ[𝓝 p] launchReflect ∘ F :=
      (hOpen.eventually_mem hp).mono fun q hq => A.reflect q hq
    have hL := (hF _ (launchReflect_mem hp)).hasFDerivAt.comp p launchReflect.hasFDerivAt
    have hR := launchReflect.hasFDerivAt.comp p (hF p hp).hasFDerivAt
    have h' : w.1 + -w.2 = 0 := by
      apply hPlus _ (launchReflect_mem hp) (launchReflect w)
      change ((fderiv ℝ F (launchReflect p)).comp launchReflect) w = 0
      rw [← hL.fderiv,he.fderiv_eq,hR.fderiv,ContinuousLinearMap.comp_apply,hw,map_zero]
    exact Prod.ext (show w.1 = 0 by linarith) (show w.2 = 0 by linarith)
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

end QG.Scalar.Measurements.Stations
