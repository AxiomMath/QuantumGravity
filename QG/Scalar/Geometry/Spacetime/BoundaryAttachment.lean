import QG.Scalar.Geometry.Spacetime.BoundaryExteriorTrap
import QG.Scalar.Geometry.Spacetime.CausalSeedRestriction

/-! Restrict a compatible open comparison to causally attached patches once
its exterior causal segments are trapped on both sides. -/

noncomputable section
open Set

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment QG.Scalar.Fields

private def trappedEndpoints (A : Wait) (U W : Set Four) : Set Four :=
  {p ∈ W | ∀ q ∉ U, (q,p) ∈ closure (towardsMarkedSliceGraph A) → q ∈ W}

private theorem isOpen_trappedEndpoints {A : Wait} {U W : Set Four}
    {C : ℝ} (hC : 0 ≤ C) (hSpeed : CausalSpeedBound A C) (hU : IsOpen U) (hW : IsOpen W) :
    IsOpen (trappedEndpoints A U W) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨V,hV,hpV,hVW,h⟩ := exterior_trap_of_closed_causal_past_in hC hSpeed hU hW hp.1 hp.2
  exact Filter.mem_of_superset (hV.mem_nhds hpV) (fun q hq => ⟨hVW hq,h q hq⟩)

/-- Composition of one closed relation with an actual causal segment toward
the marked slice, in the order needed for restricting an exterior patch. -/
def ClosedCausalComposition (A : Wait) : Prop :=
  ∀ {r q p : Four}, (r,q) ∈ closure (towardsMarkedSliceGraph A) →
    (q,p) ∈ towardsMarkedSliceGraph A → (r,p) ∈ closure (towardsMarkedSliceGraph A)

private theorem mem_trappedEndpoints_of_reaches {A : Wait} {U W : Set Four}
    (hComp : ClosedCausalComposition A) {q p : Four} (hp : p ∈ trappedEndpoints A U W)
    (hqW : q ∈ W) (hqp : (q,p) ∈ towardsMarkedSliceGraph A) : q ∈ trappedEndpoints A U W :=
  ⟨hqW,fun r hr hrq => hp.2 r hr (hComp hrq hqp)⟩

private theorem OpenComparison.maps_trapped_exterior_segment {A B : Wait} (P : OpenComparison A B)
    {O O' : Set Space3} {U : Set Four} (hU : IsSubdevelopment A O U)
    (hPA : P.source ⊆ A.domain O) (hPB : P.target ⊆ B.domain O')
    (hAI : OrdConnected A.times) {C : ℝ} (hSpeed : CausalSpeedBound A C)
    (hFuture : ∀ p ∈ P.source, ∀ v : Four, 0 ≤ v.1 → metricPair (A.metric p) v v ≤ 0 →
      0 ≤ (fderiv ℝ P.toFun p v).1)
    (hSide : ∀ q ∈ P.source, (A.time ≤ q.1 → B.time ≤ (P.toFun q).1) ∧
      (q.1 ≤ A.time → (P.toFun q).1 ≤ B.time))
    {q p : Four} (hp : p ∈ trappedEndpoints A U P.source) (hqOut : q ∉ U)
    (hqp : (q,p) ∈ towardsMarkedSliceGraph A) :
    (P.toFun q,P.toFun p) ∈ towardsMarkedSliceGraph B := by
  have hqP : q ∈ P.source := hp.2 q hqOut (subset_closure hqp)
  have htA (z : Four) (hz : z ∈ P.source) : z.1 ∈ A.times := (interior_subset (hPA hz)).1
  have htB (z : Four) (hz : z ∈ P.target) : z.1 ∈ B.times := (interior_subset (hPB hz)).1
  refine ⟨htB _ (P.maps hqP),?_⟩
  obtain ⟨hSideA,hReach⟩ | ⟨hSideA,hReach⟩ := hqp.2
  · refine Or.inl ⟨(hSide q hqP).1 hSideA,P.maps_reaches htB hFuture hReach ?_⟩
    intro z hqz hzp
    have hqzT := (reaches_of_speed_bound hSpeed hqz).1
    have hzpT := (reaches_of_speed_bound hSpeed hzp).1
    have hzT := hAI.out hqp.1 (htA p hp.1) ⟨hqzT,hzpT⟩
    have hzOut : z ∉ U := fun hz => hqOut (hU.towardsSlice z hz q hqp.1 (Or.inl ⟨hSideA,hqz⟩))
    exact hp.2 z hzOut (subset_closure ⟨hzT,Or.inl ⟨hSideA.trans hqzT,hzp⟩⟩)
  · refine Or.inr ⟨(hSide q hqP).2 hSideA,P.maps_reaches htB hFuture hReach ?_⟩
    intro z hpz hzq
    have hpzT := (reaches_of_speed_bound hSpeed hpz).1
    have hzqT := (reaches_of_speed_bound hSpeed hzq).1
    have hzT := hAI.out (htA p hp.1) hqp.1 ⟨hpzT,hzqT⟩
    have hzOut : z ∉ U := fun hz => hqOut (hU.towardsSlice z hz q hqp.1 (Or.inr ⟨hSideA,hzq⟩))
    exact hp.2 z hzOut (subset_closure ⟨hzT,Or.inr ⟨hzqT.trans hSideA,hpz⟩⟩)

private theorem OpenComparison.trapped_restriction_source {A B : Wait} (P : OpenComparison A B)
    {O O' : Set Space3} {U U' : Set Four} (hU : IsSubdevelopment A O U)
    (hPA : P.source ⊆ A.domain O) (hPB : P.target ⊆ B.domain O')
    (hAI : OrdConnected A.times) {C : ℝ} (hSpeed : CausalSpeedBound A C)
    (hFuture : ∀ p ∈ P.source, ∀ v : Four, 0 ≤ v.1 → metricPair (A.metric p) v v ≤ 0 →
      0 ≤ (fderiv ℝ P.toFun p v).1)
    (hSide : ∀ q ∈ P.source, (A.time ≤ q.1 → B.time ≤ (P.toFun q).1) ∧
      (q.1 ≤ A.time → (P.toFun q).1 ≤ B.time))
    (hCompA : ClosedCausalComposition A) (hCompB : ClosedCausalComposition B) :
    CausallyAttached A O U (trappedEndpoints A U P.source ∩ P.toFun ⁻¹' trappedEndpoints B U' P.target) := by
  refine ⟨fun _ hp => hPA hp.1.1,fun p hp q hqT hqReach => ?_⟩
  by_cases hq : q ∈ U
  · exact Or.inl hq
  · have hqp : (q,p) ∈ towardsMarkedSliceGraph A := ⟨hqT,hqReach⟩
    have hqP := hp.1.2 q hq (subset_closure hqp)
    have hImg := P.maps_trapped_exterior_segment hU hPA hPB hAI hSpeed hFuture hSide hp.1 hq hqp
    exact Or.inr ⟨mem_trappedEndpoints_of_reaches hCompA hp.1 hqP hqp,
      mem_trappedEndpoints_of_reaches hCompB hp.2 (P.maps hqP) hImg⟩

/-- With closed causal composition and exterior trapping on each side, a
compatible oriented comparison through the paired point has a smaller patch
attached to the original marked slices. -/
theorem OpenComparison.exists_attached_boundary_restriction {A B : Wait} (P : OpenComparison A B)
    {O O' : Set Space3} {σ : SliceIdentification O O'} (F : Identification A B σ)
    (hFP : (OpenComparison.ofIdentification F).Compatible P)
    (hPA : P.source ⊆ A.domain O) (hPB : P.target ⊆ B.domain O')
    (hAI : OrdConnected A.times) (hBI : OrdConnected B.times)
    {CA CB : ℝ} (hCA : 0 ≤ CA) (hCB : 0 ≤ CB)
    (hSpeedA : CausalSpeedBound A CA) (hSpeedB : CausalSpeedBound B CB)
    (hFutureA : ∀ p ∈ P.source, ∀ v : Four, 0 ≤ v.1 → metricPair (A.metric p) v v ≤ 0 →
      0 ≤ (fderiv ℝ P.toFun p v).1)
    (hFutureB : ∀ p ∈ P.target, ∀ v : Four, 0 ≤ v.1 → metricPair (B.metric p) v v ≤ 0 →
      0 ≤ (fderiv ℝ P.invFun p v).1)
    (hSide : ∀ q ∈ P.source, (A.time ≤ q.1 ↔ B.time ≤ (P.toFun q).1) ∧
      (q.1 ≤ A.time ↔ (P.toFun q).1 ≤ B.time))
    (hCompA : ClosedCausalComposition A) (hCompB : ClosedCausalComposition B)
    {u : Four} (hu : u ∈ P.source)
    (hTrapA : ∀ q ∉ F.source, (q,u) ∈ closure (towardsMarkedSliceGraph A) → q ∈ P.source)
    (hTrapB : ∀ q ∉ F.target, (q,P.toFun u) ∈ closure (towardsMarkedSliceGraph B) → q ∈ P.target) :
    ∃ Q : OpenComparison A B, u ∈ Q.source ∧ (OpenComparison.ofIdentification F).Compatible Q ∧
      CausallyAttached A O F.source Q.source ∧ CausallyAttached B O' F.target Q.target := by
  let V := trappedEndpoints A F.source P.source
  let V' := trappedEndpoints B F.target P.target
  have hV : IsOpen V := isOpen_trappedEndpoints hCA hSpeedA F.source_domain.isOpen P.source_open
  have hV' : IsOpen V' := isOpen_trappedEndpoints hCB hSpeedB F.target_domain.isOpen P.target_open
  let Q := P.restrictOpen hV hV' (fun _ h => h.1) (fun _ h => h.1)
  refine ⟨Q,⟨⟨hu,hTrapA⟩,⟨P.maps hu,hTrapB⟩⟩,?_,?_,?_⟩
  · exact ⟨fun _ h => hFP.1 ⟨h.1,h.2.1.1⟩,fun _ h => hFP.2 ⟨h.1,h.2.1.1⟩⟩
  · exact P.trapped_restriction_source F.source_domain hPA hPB hAI hSpeedA hFutureA
      (fun q hq => ⟨(hSide q hq).1.mp,(hSide q hq).2.mp⟩) hCompA hCompB
  · apply P.symm.trapped_restriction_source F.target_domain hPB hPA hBI hSpeedB hFutureB _ hCompB hCompA
    intro q hq
    have h := hSide (P.invFun q) (P.invMaps hq)
    rw [P.rightInv hq] at h
    exact ⟨h.1.mpr,h.2.mpr⟩

end QG.Scalar.Geometry
