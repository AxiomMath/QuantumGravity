import QG.Scalar.Measurements.NullFaces.Charts.SeedIncomingAreal
import QG.ScalarModel.NullFace

/-! The equatorial radius as a first integral of the incoming rays. -/

noncomputable section

open Filter Set
open QG.ScalarModel.Null (Param)
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private incoming_fibre_chart from QG.Scalar.Measurements.NullFaces.Charts.SeedIncomingAreal

set_option autoImplicit false

/-- The inverse radius coordinate is smooth and has zero derivative along each incoming ray. -/
theorem stationOpticalFoot {θ : Param} {O : Set (Param × ℝ × ℝ)}
    (ho : IsOpen O) (h₀ : (θ,0,0) ∈ O) {R v : Param × ℝ × ℝ → ℝ}
    (hR : ContDiffOn ℝ ∞ R O)
    (hEq : ∀ p ∈ O, R (p.1,p.2.1,0) = p.2.1)
    (hD : ∀ p ∈ O, HasDerivAt (fun t => R (p.1,p.2.1,t))
      (-v (p.1,p.2.2,R p)) p.2.2) :
    ∃ (V W : Set (Param × ℝ × ℝ)) (B : Param × ℝ × ℝ → ℝ),
      IsOpen V ∧ IsOpen W ∧ (θ,0,0) ∈ V ∧ (θ,0,0) ∈ W ∧ V ⊆ O ∧
      ContDiffOn ℝ ∞ B W ∧
      (∀ p ∈ V, (p.1,p.2.2,R p) ∈ W ∧ B (p.1,p.2.2,R p) = p.2.1) ∧
      (∀ q ∈ W, (q.1,B q,q.2.1) ∈ V ∧ R (q.1,B q,q.2.1) = q.2.2 ∧
        fderiv ℝ (fun a : ℝ × ℝ => B (q.1,a)) q.2 (1,-v q) = 0) := by
  let pack (p : Param × ℝ × ℝ) : (Param × ℝ) × ℝ := ((p.1,p.2.2),p.2.1)
  let unpack (a : (Param × ℝ) × ℝ) : Param × ℝ × ℝ := (a.1.1,a.2,a.1.2)
  let target (q : Param × ℝ × ℝ) : (Param × ℝ) × ℝ := ((q.1,q.2.1),q.2.2)
  let S := unpack ⁻¹' O
  have hPack : ContDiff ℝ ∞ pack := by dsimp [pack]; fun_prop
  have hUnpack : ContDiff ℝ ∞ unpack := by dsimp [unpack]; fun_prop
  have hTarget : ContDiff ℝ ∞ target := by dsimp [target]; fun_prop
  have hS : IsOpen S := ho.preimage hUnpack.continuous
  have hS₀ : ((θ,(0 : ℝ)),(0 : ℝ)) ∈ S := h₀
  have hRadius : ContDiffOn ℝ ∞ (R ∘ unpack) S :=
    hR.comp hUnpack.contDiffOn (fun _ ha => ha)
  have hEquator : HasDerivAt (fun r => R (θ,r,0)) 1 0 := by
    have hLine : ContinuousAt (fun r : ℝ => (θ,r,(0 : ℝ))) 0 :=
      continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
    apply (hasDerivAt_id' (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [hLine.preimage_mem_nhds (ho.mem_nhds h₀)] with r hr
    exact hEq (θ,r,0) hr
  have hNonzero : deriv (fun r => (R ∘ unpack) ((θ,0),r)) 0 ≠ 0 := by
    change deriv (fun r => R (θ,r,0)) 0 ≠ 0
    rw [hEquator.deriv]
    exact one_ne_zero
  obtain ⟨H,hSource,hInside,hMap,hInverse⟩ := incoming_fibre_chart hS hRadius hS₀ hNonzero
  let V := pack ⁻¹' H.source
  let W := target ⁻¹' H.target
  let B (q : Param × ℝ × ℝ) := (H.symm (target q)).2
  have hV : IsOpen V := H.open_source.preimage hPack.continuous
  have hW : IsOpen W := H.open_target.preimage hTarget.continuous
  have hV₀ : (θ,0,0) ∈ V := hSource
  have hFixed : H ((θ,0),0) = ((θ,0),0) := by
    rw [hMap]
    change ((θ,0),R (θ,0,0)) = ((θ,0),0)
    rw [hEq (θ,0,0) h₀]
  have hW₀ : (θ,0,0) ∈ W := by
    change ((θ,0),0) ∈ H.target
    exact hFixed ▸ H.map_source hSource
  have hSub : V ⊆ O := fun _ hp => hInside hp
  have hB : ContDiffOn ℝ ∞ B W := (hInverse.comp hTarget.contDiffOn (fun _ hq => hq)).snd
  have hForward (p : Param × ℝ × ℝ) (hp : p ∈ V) :
      (p.1,p.2.2,R p) ∈ W ∧ B (p.1,p.2.2,R p) = p.2.1 := by
    have hSourceP : pack p ∈ H.source := hp
    have hPlacement : H (pack p) = target (p.1,p.2.2,R p) := hMap (pack p)
    have hInv := H.left_inv hSourceP
    rw [hPlacement] at hInv
    refine ⟨?_,congrArg Prod.snd hInv⟩
    change target (p.1,p.2.2,R p) ∈ H.target
    exact hPlacement ▸ H.map_source hSourceP
  refine ⟨V,W,B,hV,hW,hV₀,hW₀,hSub,hB,hForward,?_⟩
  intro q hq
  have hValue : H (H.symm (target q)) = target q := H.right_inv hq
  have hParam : (H.symm (target q)).1 = (q.1,q.2.1) := by
    rw [hMap] at hValue
    exact congrArg Prod.fst hValue
  have hState : H.symm (target q) = pack (q.1,B q,q.2.1) := Prod.ext hParam rfl
  have hIn : (q.1,B q,q.2.1) ∈ V := by
    change pack (q.1,B q,q.2.1) ∈ H.source
    rw [← hState]
    exact H.map_target hq
  have hRad : R (q.1,B q,q.2.1) = q.2.2 := by
    rw [hState,hMap] at hValue
    exact congrArg Prod.snd hValue
  refine ⟨hIn,hRad,?_⟩
  let ray (t : ℝ) : Param × ℝ × ℝ := (q.1,B q,t)
  let graph (t : ℝ) : ℝ × ℝ := (t,R (ray t))
  have hRay : HasDerivAt (fun t => R (ray t)) (-v q) q.2.1 := by
    have h := hD (q.1,B q,q.2.1) (hSub hIn)
    change HasDerivAt (fun t => R (ray t)) (-v (q.1,q.2.1,R (q.1,B q,q.2.1))) q.2.1 at h
    rw [hRad] at h
    exact h
  have hGraph : HasDerivAt graph (1,-v q) q.2.1 := (hasDerivAt_id' q.2.1).prodMk hRay
  have hGraph₀ : graph q.2.1 = q.2 := Prod.ext rfl hRad
  have hSlice : DifferentiableAt ℝ (fun a : ℝ × ℝ => B (q.1,a)) q.2 :=
    ((hB.contDiffAt (hW.mem_nhds hq)).comp q.2
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hCompose := hSlice.hasFDerivAt.comp_hasDerivAt_of_eq q.2.1 hGraph hGraph₀.symm
  have hRayContinuous : ContinuousAt ray q.2.1 :=
    continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)
  have hConst : HasDerivAt (fun t => B (q.1,graph t)) 0 q.2.1 := by
    apply (hasDerivAt_const q.2.1 (B q)).congr_of_eventuallyEq
    filter_upwards [hRayContinuous.preimage_mem_nhds (hV.mem_nhds hIn)] with t ht
    exact (hForward (ray t) ht).2
  exact hCompose.unique hConst

end QG.Scalar.Measurements.Stations
