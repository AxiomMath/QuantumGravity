import QG.Scalar.Geometry.Spacetime.CausalSeedNeighborhood

/-! Matching, causally attached restrictions of open isometry neighborhoods. -/

noncomputable section
open Filter Set Matrix
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment QG.Scalar.Fields

/-- The map of an ADM future cone preserves its closed cone by taking
arbitrarily small timelike perturbations in the unit normal direction. -/
theorem OpenComparison.closed_future_of_ADM {A B : Wait} (P : OpenComparison A B)
    {p : Four} (hp : p ∈ P.source) {h : Mat3} (hh : h.IsSymm)
    {N : ℝ} (hN : 0 < N) (V : Space3)
    (hg : A.metric p = assemble h N (fun j => V j))
    (v : Four) (hv : 0 ≤ v.1) (hc : metricPair (A.metric p) v v ≤ 0) :
    0 ≤ (fderiv ℝ P.toFun p v).1 := by
  let n := admUnitNormal N V
  let w : ℝ → Four := fun s => v + s • n
  have ht (s : ℝ) (hs : 0 < s) : v.1 < (w s).1 := by
    change v.1 < v.1 + s * N⁻¹
    exact lt_add_of_pos_right _ (mul_pos hs (inv_pos.mpr hN))
  have hmetric (s : ℝ) (hs : 0 < s) : metricPair (A.metric p) (w s) (w s) < 0 := by
    rw [hg, adm_metricPair _ _ _ hh] at hc ⊢
    have he : (fun j => (w s).2 j) + (w s).1 • (fun j => V j) =
        (fun j => v.2 j) + v.1 • (fun j => V j) := by
      funext j
      change (v.2 j + s * -(N⁻¹ * V j)) + (v.1 + s * N⁻¹) * V j = v.2 j + v.1 * V j
      ring
    rw [he]
    have hsquare : v.1 ^ 2 < (w s).1 ^ 2 :=
      (sq_lt_sq₀ hv (hv.trans (ht s hs).le)).mpr (ht s hs)
    have hmul := mul_lt_mul_of_pos_left hsquare (sq_pos_of_pos hN)
    nlinarith only [hc,hmul]
  let L := fderiv ℝ P.toFun p
  let F : ℝ → ℝ := fun s => (L (w s)).1
  have hF : Continuous F := (L.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).fst
  have hlim : Tendsto F (𝓝[>] 0) (𝓝 ((L v).1)) := by
    have h0 : F 0 = (L v).1 := by simp [F,w]
    rw [← h0]
    exact hF.continuousAt.continuousWithinAt
  apply (isClosed_Ici : IsClosed (Ici (0 : ℝ))).mem_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  exact ((P.future p hp (w s) (hmetric s hs)).mp (hv.trans_lt (ht s hs))).le

/-- Restriction to the source and target parts of prescribed open
neighborhoods, keeping matching inverse images on both sides. -/
def OpenComparison.restrictOpen {A B : Wait} (P : OpenComparison A B) {U V : Set Four}
    (hU : IsOpen U) (hV : IsOpen V) (hUP : U ⊆ P.source) (hVP : V ⊆ P.target) :
    OpenComparison A B where
  source := U ∩ P.toFun ⁻¹' V
  target := V ∩ P.invFun ⁻¹' U
  source_open := ((P.smooth 0).1.continuousOn.mono hUP).isOpen_inter_preimage hU hV
  target_open := ((P.smooth 0).2.continuousOn.mono hVP).isOpen_inter_preimage hV hU
  toFun := P.toFun
  invFun := P.invFun
  maps := fun p hp => ⟨hp.2, by
    change P.invFun (P.toFun p) ∈ U
    rw [P.leftInv (hUP hp.1)]
    exact hp.1⟩
  invMaps := fun p hp => ⟨hp.2, by
    change P.toFun (P.invFun p) ∈ V
    rw [P.rightInv (hVP hp.1)]
    exact hp.1⟩
  leftInv := fun _ hp => P.leftInv (hUP hp.1)
  rightInv := fun _ hp => P.rightInv (hVP hp.1)
  smooth := fun n => ⟨(P.smooth n).1.mono (inter_subset_left.trans hUP),
    (P.smooth n).2.mono (inter_subset_left.trans hVP)⟩
  carriesScalar := fun _ hp => P.carriesScalar _ (hUP hp.1)
  isometry := fun _ hp => P.isometry _ (hUP hp.1)
  future := fun _ hp => P.future _ (hUP hp.1)

private theorem transport_towards_slice {A B : Wait} (P : OpenComparison A B)
    {O : Set Space3} {U : Set Four} (hAtt : CausallyAttached A O ∅ U) (hUP : U ⊆ P.source)
    (hI : OrdConnected A.times) (hVert : VerticalCausality A)
    {C : ℝ} (hC : CausalSpeedBound A C)
    (hTimes : ∀ p ∈ P.target, p.1 ∈ B.times)
    (hFuture : ∀ p ∈ P.source, ∀ v : Four, 0 ≤ v.1 →
      metricPair (A.metric p) v v ≤ 0 → 0 ≤ (fderiv ℝ P.toFun p v).1)
    (hTimeMark : ∀ r : Space3, (A.time,r) ∈ U → (P.toFun (A.time,r)).1 = B.time)
    {CB : ℝ} (hCB : CausalSpeedBound B CB)
    {p q : Four} (hp : p ∈ U) (hq : q.1 ∈ A.times)
    (hTo : (A.time ≤ q.1 ∧ Reaches A.metric A.times q p) ∨
      (q.1 ≤ A.time ∧ Reaches A.metric A.times p q)) :
    (B.time ≤ (P.toFun q).1 ∧ Reaches B.metric B.times (P.toFun q) (P.toFun p)) ∨
      ((P.toFun q).1 ≤ B.time ∧ Reaches B.metric B.times (P.toFun p) (P.toFun q)) := by
  have hAfter {x y : Four} (hy : y ∈ U) (hx : x.1 ∈ A.times) (hx₀ : A.time ≤ x.1)
      (hxy : Reaches A.metric A.times x y) : Reaches B.metric B.times (P.toFun x) (P.toFun y) := by
    apply P.maps_reaches hTimes hFuture hxy
    intro z hxz hzy
    have h₁ := (reaches_of_speed_bound hC hxz).1
    have h₂ := (reaches_of_speed_bound hC hzy).1
    exact hUP (hAtt.mem_of_towards_slice hy (hI.out hx (hAtt.time_mem hy) ⟨h₁,h₂⟩)
      (Or.inl ⟨hx₀.trans h₁,hzy⟩))
  have hBefore {x y : Four} (hx : x ∈ U) (hy : y.1 ∈ A.times) (hy₀ : y.1 ≤ A.time)
      (hxy : Reaches A.metric A.times x y) : Reaches B.metric B.times (P.toFun x) (P.toFun y) := by
    apply P.maps_reaches hTimes hFuture hxy
    intro z hxz hzy
    have h₁ := (reaches_of_speed_bound hC hxz).1
    have h₂ := (reaches_of_speed_bound hC hzy).1
    exact hUP (hAtt.mem_of_towards_slice hx (hI.out (hAtt.time_mem hx) hy ⟨h₁,h₂⟩)
      (Or.inr ⟨h₂.trans hy₀,hxz⟩))
  have hqU := hAtt.mem_of_towards_slice hp hq hTo
  have hMark := hTimeMark q.2 (hAtt.vertical_mark_mem hI hVert hqU).1
  obtain ⟨hle,hreach⟩ | ⟨hle,hreach⟩ := hTo
  · have hside := (reaches_of_speed_bound hCB
      (hAfter hqU A.time_mem le_rfl (vertical_reaches hI hVert A.time_mem hq hle q.2))).1
    exact Or.inl ⟨hMark ▸ hside,hAfter hp hq hle hreach⟩
  · have hside := (reaches_of_speed_bound hCB
      (hBefore hqU A.time_mem le_rfl (vertical_reaches hI hVert hq A.time_mem hle q.2))).1
    exact Or.inr ⟨hMark ▸ hside,hBefore hp hq hle hreach⟩

/-- The source of a matched restriction inherits attachment on both sides
of the marked slice. Apply the same result to the inverse for its target. -/
theorem OpenComparison.attached_restriction_source {A B : Wait} (P : OpenComparison A B)
    {O O' : Set Space3} {U V : Set Four}
    (hAU : CausallyAttached A O ∅ U) (hBV : CausallyAttached B O' ∅ V)
    (hUP : U ⊆ P.source) (hAT : OrdConnected A.times) (hVertA : VerticalCausality A)
    {CA CB : ℝ} (hCA : CausalSpeedBound A CA) (hCB : CausalSpeedBound B CB)
    (hTimes : ∀ p ∈ P.target, p.1 ∈ B.times)
    (hFuture : ∀ p ∈ P.source, ∀ v : Four, 0 ≤ v.1 →
      metricPair (A.metric p) v v ≤ 0 → 0 ≤ (fderiv ℝ P.toFun p v).1)
    (hMark : ∀ r : Space3, (A.time,r) ∈ U → (P.toFun (A.time,r)).1 = B.time) :
    CausallyAttached A O ∅ (U ∩ P.toFun ⁻¹' V) := by
  refine ⟨fun _ hp => hAU.inside hp.1, fun p hp q hq hTo => Or.inr ⟨?_,?_⟩⟩
  · exact hAU.mem_of_towards_slice hp.1 hq hTo
  · have hqU := hAU.mem_of_towards_slice hp.1 hq hTo
    exact hBV.mem_of_towards_slice hp.2 (hTimes _ (P.maps (hUP hqU)))
      (transport_towards_slice P hAU hUP hAT hVertA hCA hTimes hFuture hMark hCB hp.1 hq hTo)

/-- Every marked point in an oriented open comparison with prescribed
slice maps has a smaller comparison attached to both original slices. -/
theorem OpenComparison.exists_attached_restriction {A B : Wait} (P : OpenComparison A B)
    {O O' : Set Space3} (hO : IsOpen O) (hO' : IsOpen O') (σ : SliceIdentification O O')
    {r : Space3} (hr : r ∈ O) (hrP : (A.time,r) ∈ P.source)
    (hAOpen : IsOpen A.times) (hBOpen : IsOpen B.times)
    (hAT : OrdConnected A.times) (hBT : OrdConnected B.times)
    (hVertA : VerticalCausality A) (hVertB : VerticalCausality B)
    {CA CB : ℝ} (hCA : CausalSpeedBound A CA) (hCB : CausalSpeedBound B CB)
    (hA : ∀ p ∈ P.source, p.1 ∈ A.times ∧ ∃ (h : Mat3) (N : ℝ) (V : Space3),
      h.IsSymm ∧ 0 < N ∧ A.metric p = assemble h N (fun i => V i))
    (hB : ∀ p ∈ P.target, p.1 ∈ B.times ∧ ∃ (h : Mat3) (N : ℝ) (V : Space3),
      h.IsSymm ∧ 0 < N ∧ B.metric p = assemble h N (fun i => V i))
    (hMarkA : ∀ w ∈ O, (A.time,w) ∈ P.source → P.toFun (A.time,w) = (B.time,σ.toFun w))
    (hMarkB : ∀ w ∈ O', (B.time,w) ∈ P.target → P.invFun (B.time,w) = (A.time,σ.invFun w)) :
    ∃ Q : OpenComparison A B, (A.time,r) ∈ Q.source ∧
      CausallyAttached A O ∅ Q.source ∧ CausallyAttached B O' ∅ Q.target ∧
      (∀ w ∈ O, (A.time,w) ∈ Q.source → Q.toFun (A.time,w) = (B.time,σ.toFun w)) ∧
      (∀ w ∈ O', (B.time,w) ∈ Q.target → Q.invFun (B.time,w) = (A.time,σ.invFun w)) := by
  have hrP' : (B.time,σ.toFun r) ∈ P.target := hMarkA r hr hrP ▸ P.maps hrP
  obtain ⟨U,hU,hrU,hUP,hAU⟩ := causal_neighborhood_inside hAOpen hAT hVertA hCA hO hr P.source_open hrP
  obtain ⟨V,hV,hrV,hVP,hBV⟩ := causal_neighborhood_inside hBOpen hBT hVertB hCB hO'
    (σ.maps hr) P.target_open hrP'
  let Q := P.restrictOpen hU hV hUP hVP
  have hrF : P.toFun (A.time,r) ∈ V := (hMarkA r hr hrP).symm ▸ hrV
  refine ⟨Q,⟨hrU,hrF⟩,?_,?_,?_,?_⟩
  · refine P.attached_restriction_source hAU hBV hUP hAT hVertA hCA hCB
      (fun p hp => (hB p hp).1) (fun p hp v hvt hvc => ?_) (fun w hw => ?_)
    · obtain ⟨h,N,V,hh,hN,hg⟩ := (hA p hp).2
      exact P.closed_future_of_ADM hp hh hN V hg v hvt hvc
    · have hwO := (hAU.vertical_mark_mem hAT hVertA hw).2
      exact congrArg Prod.fst (hMarkA w hwO (hUP hw))
  · refine P.symm.attached_restriction_source hBV hAU hVP hBT hVertB hCB hCA
      (fun p hp => (hA p hp).1) (fun p hp v hvt hvc => ?_) (fun w hw => ?_)
    · obtain ⟨h,N,V,hh,hN,hg⟩ := (hB p hp).2
      exact P.symm.closed_future_of_ADM hp hh hN V hg v hvt hvc
    · have hwO' := (hBV.vertical_mark_mem hBT hVertB hw).2
      exact congrArg Prod.fst (hMarkB w hwO' (hVP hw))
  · exact fun w hw hp => hMarkA w hw (hUP hp.1)
  · exact fun w hw hp => hMarkB w hw (hVP hp.1)

end QG.Scalar.Geometry
