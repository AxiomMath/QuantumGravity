import QG.Scalar.Measurements.Stations.Optics.StationOpticalRaw
import QG.Scalar.Measurements.NullFaces.Charts.SeedRawRegularFields

/-! Match the optical clock to the original incoming labels in a collar of the marked ray. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The optical clock is constant on each incoming ray and agrees with the registered
axis clock up to the equator value. -/
theorem SeedDiamondRawInputs.stationOpticalMatch
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {W : Set QuotientPoint} (ho : IsOpen W)
    (hIn : ∀ r ∈ Icc 0 P.rim, P.q (0,r) ∈ W)
    {C : QuotientPoint → ℝ} (hC : DifferentiableOn ℝ C W)
    (hAxis : ∀ t, (t,0) ∈ W → HasDerivAt (fun s => C (s,0)) (-(singletonLapse e z (t,0))) t)
    (hRay : ∀ a ∈ W, fderiv ℝ C a
      (1,-seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z) a) = 0) :
    (∀ r ∈ Icc 0 P.rim, C (P.q (0,r)) = C (0,b)) ∧
    ∀ r ∈ Ioc 0 P.rim, ∀ᶠ p in 𝓝 ((0,r) : QuotientPoint),
      P.q p ∈ W ∧ C (P.q p) = p.1 + C (0,b) ∧
        singletonPsi e z (P.q p)^2 * (P.q p).2 = p.2 := by
  let O := (P.U ×ˢ P.S) ∩ P.q ⁻¹' W
  have hO : IsOpen O := P.smooth.continuousOn.isOpen_inter_preimage (P.open_u.prod P.open_s) ho
  have hCore : ({0} : Set ℝ) ×ˢ Icc 0 P.rim ⊆ O := by
    rintro ⟨u,r⟩ hp
    have hu : u = 0 := hp.1
    subst u
    exact ⟨⟨P.zero_u,P.arc hp.2⟩,hIn r hp.2⟩
  obtain ⟨U,S,hU,hS,hU₀,hSArc,hTube⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hO hCore
  obtain ⟨l,h,hu₀,huSub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds (hU₀ rfl))
  obtain ⟨L,hL,R,hR,hrSub⟩ := seedUpper_signedInterval hS P.rim_pos hSArc
  have hArc : Icc 0 P.rim ⊆ Ioo L R :=
    fun _ hr => ⟨hL.trans_le hr.1,hr.2.trans_lt hR⟩
  have hr₀ : (0 : ℝ) ∈ Ioo L R := hArc ⟨le_rfl,P.rim_pos.le⟩
  have hRect (u r : ℝ) (hu : u ∈ Ioo l h) (hr : r ∈ Ioo L R) : (u,r) ∈ O :=
    hTube ⟨huSub hu,hrSub hr⟩
  let v := seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)
  have hRadial (u r : ℝ) (hu : u ∈ Ioo l h) (hr : r ∈ Ioo L R) :
      HasDerivAt (fun s => C (P.q (u,s))) 0 r := by
    have hp := hRect u r hu hr
    have hW : P.q (u,r) ∈ W := hp.2
    obtain ⟨_,d,_,hD⟩ := P.ray (u,r) hp.1
    have hCDiff := (hC _ hW).differentiableAt (ho.mem_nhds hW)
    have hComp := hCDiff.hasFDerivAt.comp_hasDerivAt r hD
    change HasDerivAt (fun s => C (P.q (u,s))) (fderiv ℝ C (P.q (u,r)) (-d,v (P.q (u,r))*d)) r
      at hComp
    have hDir : ((-d,v (P.q (u,r))*d) : QuotientPoint) = (-d) • (1,-v (P.q (u,r))) := by
      apply Prod.ext <;> simp [Prod.smul_mk,mul_comm]
    rw [hDir,map_smul,show fderiv ℝ C (P.q (u,r)) (1,-v (P.q (u,r))) = 0 from hRay _ hW,smul_zero]
      at hComp
    exact hComp
  have hConstant (u : ℝ) (hu : u ∈ Ioo l h) :
      EqOn (fun s => C (P.q (u,s))) (fun _ => C (P.q (u,0))) (Ioo L R) :=
    isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo L R).isPreconnected
      (fun r hr => (hRadial u r hu hr).differentiableAt.differentiableWithinAt)
      (differentiableOn_const _)
      (fun r hr => by rw [(hRadial u r hu hr).deriv,deriv_const]) hr₀ rfl
  obtain ⟨hAreal,hClock⟩ := P.stationOpticalRaw hχ hz
  obtain ⟨_,_,_,_,_,_,hPositive,_,_,_⟩ := seedRaw_regularFields (e := e) hχ hz P.regular
  let T (u : ℝ) := (P.q (u,0)).1
  have hOnAxis (u : ℝ) (hu : u ∈ Ioo l h) : P.q (u,0) = (T u,0) :=
    Prod.ext rfl (P.fields.vertex u (hRect u 0 hu hr₀).1.1).1
  have hClockDerivative (u : ℝ) (hu : u ∈ Ioo l h) :
      HasDerivAt (fun s => C (P.q (s,0))) 1 u := by
    have hp := hRect u 0 hu hr₀
    have hW : (T u,0) ∈ W := hOnAxis u hu ▸ hp.2
    have hDeriv := hClock u hp.1.1
    have hLapse : 0 < singletonLapse e z (P.q (u,0)) :=
      (hPositive _ ⟨P.date (u,0) hp.1,mem_univ _⟩).2
    have hComp := (hAxis (T u) hW).comp u hDeriv
    change HasDerivAt (fun s => C (T s,0))
      (-(singletonLapse e z (T u,0)) * (-(singletonLapse e z (P.q (u,0)))⁻¹)) u at hComp
    rw [← hOnAxis u hu,neg_mul_neg,mul_inv_cancel₀ hLapse.ne'] at hComp
    apply hComp.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hu] with s hs
    rw [hOnAxis s hs]
  have hAxisEq :
      EqOn (fun u => C (P.q (u,0))) (fun u => u + C (P.q (0,0))) (Ioo l h) :=
    isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo l h).isPreconnected
      (fun u hu => (hClockDerivative u hu).differentiableAt.differentiableWithinAt)
      (fun u _ => ((hasDerivAt_id' u).add_const (C (P.q (0,0)))).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [(hClockDerivative u hu).deriv,((hasDerivAt_id' u).add_const (C (P.q (0,0)))).deriv])
      hu₀ (by simp)
  have hBase : C (P.q (0,0)) = C (0,b) := by
    have h := (hConstant 0 hu₀ (hArc ⟨P.rim_pos.le,le_rfl⟩)).symm
    simpa only [P.equator] using h
  refine ⟨fun r hr => (hConstant 0 hu₀ (hArc hr)).trans hBase,?_⟩
  intro r hr
  have hNear : Ioo l h ×ˢ (Ioo L R ∩ Ioi (0 : ℝ)) ∈ 𝓝 ((0,r) : QuotientPoint) :=
    (isOpen_Ioo.prod (isOpen_Ioo.inter isOpen_Ioi)).mem_nhds
      ⟨hu₀,hArc ⟨hr.1.le,hr.2⟩,hr.1⟩
  filter_upwards [hNear] with p hp
  have hP := hRect p.1 p.2 hp.1 hp.2.1
  exact ⟨hP.2,(hConstant p.1 hp.1 hp.2.1).trans ((hAxisEq hp.1).trans (by rw [hBase])),
    hAreal p hP.1 hp.2.2.le⟩

end QG.Scalar.Laboratory
