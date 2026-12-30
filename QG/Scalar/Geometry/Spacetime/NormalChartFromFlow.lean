import QG.Scalar.Geometry.Spacetime.NormalEndpointDerivative
import QG.Scalar.Geometry.Spacetime.UniformNormalRestart

/-! Inverting one smooth geodesic endpoint map gives normal charts for
all ordered pairs of points in a common neighborhood. -/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment QG.Scalar.Fields

set_option maxHeartbeats 1000000

private def endpointLinear (T : ℝ) (hT : T ≠ 0) :
    (Four × Four) ≃L[ℝ] (Four × Four) where
  toFun z := (z.1,z.1+T • z.2)
  invFun z := (z.1,T⁻¹ • (z.2-z.1))
  left_inv z := by simp [smul_smul,hT]
  right_inv z := by simp [smul_smul,hT]
  map_add' x y := by simp [smul_add,add_add_add_comm]
  map_smul' c z := by simp [smul_add,smul_smul,mul_comm]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A smooth local flow on an initial-state neighborhood of `(p, 0)`
provides a single smooth normal inverse for all pairs of nearby points. -/
theorem localNormalCharts_of_smooth_spray_flow {A : Wait} {p : Four}
    {U : Set Four} (hU : IsOpen U) (hp : p ∈ U)
    (hG : ∀ i j, ContDiffOn ℝ 2 (fun q => A.metric q i j) U)
    (hDet : ∀ q ∈ U, (A.metric q).det ≠ 0)
    {S : Set (Four × Four)} (hS : IsOpen S) (hpS : (p,(0 : Four)) ∈ S)
    {J : Set ℝ} (hJ : IsOpen J) (hConn : IsPreconnected J)
    {T : ℝ} (hT : 0 < T) (hSpan : Icc 0 T ⊆ J)
    (Φ : (Four × Four) × ℝ → Four × Four)
    (hΦ : ContDiffOn ℝ ∞ Φ (S ×ˢ J))
    (hIn : ∀ z ∈ S, ∀ t ∈ J, (Φ (z,t)).1.1 ∈ A.times)
    (hInit : ∀ z ∈ S, Φ (z,0) = z)
    (hGeod : ∀ z ∈ S, ∀ t ∈ J,
      HasDerivAt (fun t' => Φ (z,t')) (geodesicSpray A.metric (Φ (z,t))) t) :
    Nonempty (LocalNormalCharts A p) := by
  have hJ0 := hSpan ⟨le_rfl,hT.le⟩
  have hJT := hSpan ⟨hT.le,le_rfl⟩
  let E (z : Four × Four) := (Φ (z,T)).1
  let F (z : Four × Four) := (z.1,E z)
  let D := endpointLinear T hT.ne'
  have hE : ContDiffOn ℝ ∞ E S := hΦ.fst.comp
    (contDiff_id.prodMk contDiff_const).contDiffOn (fun z hz => ⟨hz,hJT⟩)
  have hF : ContDiffOn ℝ ∞ F S := contDiff_fst.contDiffOn.prodMk hE
  have hEA := hE.contDiffAt (hS.mem_nhds hpS)
  have hFA := hF.contDiffAt (hS.mem_nhds hpS)
  have hEq : (D : (Four × Four) →L[ℝ] (Four × Four)) =
      (ContinuousLinearMap.fst ℝ Four Four).prod (fderiv ℝ E (p,0)) := by
    apply ContinuousLinearMap.ext
    rintro ⟨u,w⟩
    apply Prod.ext
    · rfl
    · exact (geodesic_position_at_rest_fderiv hU hG hDet hS hJ hConn hJ0 hp hpS
        (hΦ.of_le (by simp)) hInit hGeod hJT u w).symm
  have hFD : HasFDerivAt F (D : (Four × Four) →L[ℝ] (Four × Four)) (p,0) := by
    rw [hEq]
    exact (ContinuousLinearMap.fst ℝ Four Four).hasFDerivAt.prodMk
      (hEA.differentiableAt (by simp)).hasFDerivAt
  have hRest (q : Four) (hq : q ∈ U) (hz : (q,(0 : Four)) ∈ S) : F (q,0) = (q,q) := by
    have h := geodesic_flow_at_rest_eq hU hG hDet hJ hConn hJ0 hq (hInit (q,0) hz)
      (hGeod (q,0) hz) T hJT
    simp [F,E,h]
  let C := hFA.toOpenPartialHomeomorph F hFD (by simp)
  have hpC : (p,(0 : Four)) ∈ C.source := hFA.mem_toOpenPartialHomeomorph_source hFD (by simp)
  have hpcT : (p,p) ∈ C.target := hRest p hp hpS ▸ C.map_source hpC
  have hInvP : C.symm (p,p) = (p,0) := by
    have h := C.left_inv hpC
    change C.symm (F (p,0)) = _ at h
    simpa only [hRest p hp hpS] using h
  obtain ⟨Q,V,hQ,hpQ,hV,h0V,hQV⟩ := mem_nhds_prod_iff'.mp <|
    ((hS.inter C.open_source).mem_nhds (show (p,(0 : Four)) ∈ S ∩ C.source from ⟨hpS,hpC⟩))
  have hInvCont : ContinuousAt C.symm (p,p) := C.continuousAt_symm hpcT
  have hInV : ∀ᶠ z in 𝓝 (p,p), (C.symm z).2 ∈ V :=
    hInvCont.snd.tendsto.eventually (hV.mem_nhds (hInvP.symm ▸ h0V))
  have hDnear : ∀ᶠ z in 𝓝 (p,0), ∃ D' : (Four × Four) ≃L[ℝ] (Four × Four),
      (D' : (Four × Four) →L[ℝ] (Four × Four)) = fderiv ℝ F z :=
    (hFA.continuousAt_fderiv (by simp : (∞ : WithTop ℕ∞) ≠ 0)).tendsto.eventually
      (hFD.fderiv ▸ D.nhds)
  have hReg : ∀ᶠ z in 𝓝 (p,p), C.symm z ∈ S ∧
      ∃ D' : (Four × Four) ≃L[ℝ] (Four × Four),
        (D' : (Four × Four) →L[ℝ] (Four × Four)) = fderiv ℝ F (C.symm z) :=
    by
      have hNearS : ∀ᶠ z in 𝓝 (p,(0 : Four)), z ∈ S := hS.mem_nhds hpS
      have hBoth := hNearS.and hDnear
      rw [← hInvP] at hBoth
      exact hInvCont.tendsto.eventually hBoth
  have hNearT : ∀ᶠ z in 𝓝 (p,p), z ∈ C.target := C.open_target.mem_nhds hpcT
  have hNear := hNearT.and (hInV.and hReg)
  obtain ⟨P₁,P₂,hP₁,hp₁,hP₂,hp₂,hPsub⟩ := mem_nhds_prod_iff'.mp hNear
  let P := ((P₁ ∩ P₂) ∩ Q) ∩ U
  have hP : IsOpen P := ((hP₁.inter hP₂).inter hQ).inter hU
  have hpP : p ∈ P := ⟨⟨⟨hp₁,hp₂⟩,hpQ⟩,hp⟩
  have hPair : P ×ˢ P ⊆ P₁ ×ˢ P₂ := fun _ hz => ⟨hz.1.1.1.1,hz.2.1.1.2⟩
  let L (z : Four × Four) := (C.symm z).2
  have hLS : ContDiffOn ℝ ∞ L (P ×ˢ P) := by
    intro z hz
    obtain ⟨hzT,_,hzS,D',hD'⟩ := hPsub (hPair hz)
    have hAt := hF.contDiffAt (hS.mem_nhds hzS)
    have hDer : HasFDerivAt C (D' : (Four × Four) →L[ℝ] (Four × Four)) (C.symm z) :=
      hD'.symm ▸ (hAt.differentiableAt (by simp)).hasFDerivAt
    exact ((C.contDiffAt_symm hzT hDer hAt).snd).contDiffWithinAt
  have hInvD : HasFDerivAt C.symm (D.symm : (Four × Four) →L[ℝ] (Four × Four)) (p,p) := by
    have h := (hFA.hasStrictFDerivAt' hFD (by simp : (∞ : WithTop ℕ∞) ≠ 0)).to_localInverse.hasFDerivAt
    change HasFDerivAt C.symm _ (F (p,0)) at h
    simpa only [hRest p hp hpS] using h
  refine ⟨⟨P,V,J,hP,hV,hJ,hConn,hpP,T,hT,hSpan,Φ,?_,?_,?_,?_,L,hLS,?_,?_,?_,?_⟩⟩
  · exact hΦ.mono fun _ hz => ⟨(hQV ⟨hz.1.1.1.2,hz.1.2⟩).1,hz.2⟩
  · exact fun q hq v hv t ht => hIn (q,v) (hQV ⟨hq.1.2,hv⟩).1 t ht
  · exact fun q hq v hv t ht => hGeod (q,v) (hQV ⟨hq.1.2,hv⟩).1 t ht
  · exact fun q hq v hv => hInit (q,v) (hQV ⟨hq.1.2,hv⟩).1
  · exact fun q hq r hr => (hPsub (hPair (show (q,r) ∈ P ×ˢ P from ⟨hq,hr⟩))).2.1
  · intro q hq r hr
    have hrT := (hPsub (hPair (show (q,r) ∈ P ×ˢ P from ⟨hq,hr⟩))).1
    have h := C.right_inv hrT
    change F (C.symm (q,r)) = (q,r) at h
    have hBase : (C.symm (q,r)).1 = q := congrArg Prod.fst h
    have hEnd : E (C.symm (q,r)) = r := congrArg Prod.snd h
    have hState : (q,L (q,r)) = C.symm (q,r) := Prod.ext hBase.symm rfl
    change E (q,L (q,r)) = r
    rwa [hState]
  · intro q hq
    obtain ⟨hqS,hqC⟩ := hQV (show (q,(0 : Four)) ∈ Q ×ˢ V from ⟨hq.1.2,h0V⟩)
    have h := C.left_inv hqC
    change C.symm (F (q,0)) = _ at h
    rw [hRest q hq.2 hqS] at h
    exact congrArg Prod.snd h
  · rw [hInvD.snd.fderiv]
    change T⁻¹ • (((1,0) : Four)-0) = _
    rw [sub_zero]

end QG.Scalar.Geometry
