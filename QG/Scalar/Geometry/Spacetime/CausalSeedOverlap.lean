import QG.Scalar.Geometry.Spacetime.CausalSeedRestriction

/-! Compatibility of attached initial isometries by their common marked jet. -/

noncomputable section
open Filter Set Matrix
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment

private def markedTrace (A : Wait) (U : Set Four) : Set Space3 :=
  (fun r => (A.time,r)) ⁻¹' U

private theorem markedTrace_open (A : Wait) {U : Set Four} (hU : IsOpen U) :
    IsOpen (markedTrace A U) :=
  hU.preimage (continuous_const.prodMk continuous_id)

private theorem markedTrace_inside {A : Wait} {O : Set Space3} {U : Set Four}
    (hU : CausallyAttached A O ∅ U) : markedTrace A U ⊆ O := by
  intro r hr
  exact (interior_subset (hU.inside hr)).2 r (Or.inl Relation.ReflTransGen.refl)

private theorem attached_subdevelopment_on_trace {A : Wait} {O : Set Space3} {U : Set Four}
    (hU : IsOpen U) (hAtt : CausallyAttached A O ∅ U) :
    IsSubdevelopment A (markedTrace A U) U where
  isOpen := hU
  inside := interior_maximal (fun _ hp => ⟨hAtt.time_mem hp, fun _ hr =>
    hAtt.mem_of_towards_slice hp A.time_mem (hr.imp (fun h => ⟨le_rfl,h⟩) (fun h => ⟨le_rfl,h⟩))⟩) hU
  slice := fun _ h => h
  towardsSlice := fun _ hp _ hq hTo => hAtt.mem_of_towards_slice hp hq hTo

private def restrictSliceToTrace {A B : Wait} {O O' : Set Space3}
    (σ : SliceIdentification O O') (P : OpenComparison A B)
    (hPA : CausallyAttached A O ∅ P.source) (hPB : CausallyAttached B O' ∅ P.target)
    (hMarkA : ∀ w ∈ O, (A.time,w) ∈ P.source → P.toFun (A.time,w) = (B.time,σ.toFun w))
    (hMarkB : ∀ w ∈ O', (B.time,w) ∈ P.target → P.invFun (B.time,w) = (A.time,σ.invFun w)) :
    SliceIdentification (markedTrace A P.source) (markedTrace B P.target) where
  toFun := σ.toFun
  invFun := σ.invFun
  maps := fun r hr => by
    change (B.time,σ.toFun r) ∈ P.target
    rw [← hMarkA r (markedTrace_inside hPA hr) hr]
    exact P.maps hr
  invMaps := fun r hr => by
    change (A.time,σ.invFun r) ∈ P.source
    rw [← hMarkB r (markedTrace_inside hPB hr) hr]
    exact P.invMaps hr
  leftInv := fun _ hr => σ.leftInv (markedTrace_inside hPA hr)
  rightInv := fun _ hr => σ.rightInv (markedTrace_inside hPB hr)
  smooth := fun n => ⟨(σ.smooth n).1.mono (markedTrace_inside hPA),
    (σ.smooth n).2.mono (markedTrace_inside hPB)⟩

private theorem attached_vertical_overlap {A : Wait} {O : Set Space3} {U V : Set Four}
    (hU : CausallyAttached A O ∅ U) (hV : CausallyAttached A O ∅ V)
    (hI : OrdConnected A.times) (hVert : VerticalCausality A)
    {p : Four} (hp : p ∈ U ∩ V) :
    ∃ S : Set Four, IsPreconnected S ∧ S ⊆ U ∩ V ∧
      (A.time,p.2) ∈ S ∧ p ∈ S := by
  let J := Icc (min A.time p.1) (max A.time p.1)
  let f : ℝ → Four := fun t => (t,p.2)
  have hconnect : IsPreconnected (f '' J) := isPreconnected_Icc.image _
    (continuous_id.prodMk continuous_const).continuousOn
  refine ⟨f '' J, hconnect, ?_, ⟨A.time, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩,
    ⟨p.1, ⟨min_le_right _ _,le_max_right _ _⟩, rfl⟩⟩
  rintro _ ⟨t,ht,rfl⟩
  have hpT := hU.time_mem hp.1
  have htT : t ∈ A.times :=
    (hI.out (min_choice A.time p.1 |>.elim (fun h => h.symm ▸ A.time_mem) (fun h => h.symm ▸ hpT))
      (max_choice A.time p.1 |>.elim (fun h => h.symm ▸ A.time_mem) (fun h => h.symm ▸ hpT))) ht
  have hTo : (A.time ≤ t ∧ Reaches A.metric A.times (f t) p) ∨
      (t ≤ A.time ∧ Reaches A.metric A.times p (f t)) := by
    rcases le_total A.time p.1 with h|h
    · exact Or.inl ⟨(min_eq_left h) ▸ ht.1, vertical_reaches hI hVert htT hpT ((max_eq_right h) ▸ ht.2) p.2⟩
    · exact Or.inr ⟨(max_eq_left h) ▸ ht.2, vertical_reaches hI hVert hpT htT ((min_eq_right h) ▸ ht.1) p.2⟩
  exact ⟨hU.mem_of_towards_slice hp.1 htT hTo, hV.mem_of_towards_slice hp.2 htT hTo⟩

private theorem attached_fderiv_eq {A B : Wait} {O O' : Set Space3} (σ : SliceIdentification O O')
    (P Q : OpenComparison A B)
    (hPA : CausallyAttached A O ∅ P.source) (hPB : CausallyAttached B O' ∅ P.target)
    (hQA : CausallyAttached A O ∅ Q.source) (hQB : CausallyAttached B O' ∅ Q.target)
    (hPa : ∀ w ∈ O, (A.time,w) ∈ P.source → P.toFun (A.time,w) = (B.time,σ.toFun w))
    (hPb : ∀ w ∈ O', (B.time,w) ∈ P.target → P.invFun (B.time,w) = (A.time,σ.invFun w))
    (hQa : ∀ w ∈ O, (A.time,w) ∈ Q.source → Q.toFun (A.time,w) = (B.time,σ.toFun w))
    (hQb : ∀ w ∈ O', (B.time,w) ∈ Q.target → Q.invFun (B.time,w) = (A.time,σ.invFun w))
    {r : Space3} (hrP : (A.time,r) ∈ P.source) (hrQ : (A.time,r) ∈ Q.source)
    {h k : Mat3} {N M : ℝ} {V W : Space3} (hh : h.IsSymm) (hk : k.PosDef)
    (hN : 0 < N) (hM : 0 < M)
    (hgA : A.metric (A.time,r) = assemble h N (fun i => V i))
    (hgB : B.metric (B.time,σ.toFun r) = assemble k M (fun i => W i)) :
    fderiv ℝ P.toFun (A.time,r) = fderiv ℝ Q.toFun (A.time,r) := by
  let σP := restrictSliceToTrace σ P hPA hPB hPa hPb
  let σQ := restrictSliceToTrace σ Q hQA hQB hQa hQb
  let F : Identification A B σP := P.toIdentification
    (attached_subdevelopment_on_trace P.source_open hPA)
    (attached_subdevelopment_on_trace P.target_open hPB)
    (fun w hw => hPa w (markedTrace_inside hPA hw) hw)
  let G : Identification A B σQ := Q.toIdentification
    (attached_subdevelopment_on_trace Q.source_open hQA)
    (attached_subdevelopment_on_trace Q.target_open hQB)
    (fun w hw => hQa w (markedTrace_inside hQA hw) hw)
  have hPo := markedTrace_open A P.source_open
  have hP'o := markedTrace_open B P.target_open
  have hQo := markedTrace_open A Q.source_open
  have hQ'o := markedTrace_open B Q.target_open
  have hP₀ (u : Space3) := Identification.tangent_at_slice F hPo hrP u
  have hQ₀ (u : Space3) := Identification.tangent_at_slice G hQo hrQ u
  have hPN := Identification.normal_at_slice F hPo hP'o hrP hh hk hN hM hgA hgB
  have hQN := Identification.normal_at_slice G hQo hQ'o hrQ hh hk hN hM hgA hgB
  let n := admUnitNormal N V
  have hn : fderiv ℝ P.toFun (A.time,r) n = fderiv ℝ Q.toFun (A.time,r) n := hPN.trans hQN.symm
  have htan (u : Space3) : fderiv ℝ P.toFun (A.time,r) (0,u) =
      fderiv ℝ Q.toFun (A.time,r) (0,u) := (hP₀ u).trans (hQ₀ u).symm
  apply ContinuousLinearMap.ext
  intro u
  let a := N * u.1
  let v := u - a • n
  have hv : v = (0,v.2) := by
    apply Prod.ext
    · change u.1 - a * N⁻¹ = 0
      dsimp [a]
      rw [mul_comm N u.1, mul_assoc, mul_inv_cancel₀ hN.ne', mul_one, sub_self]
    · rfl
  have hu : u = a • n + (0,v.2) := by rw [← hv]; dsimp [v]; abel
  calc
    _ = fderiv ℝ P.toFun (A.time,r) (a • n + (0,v.2)) := congrArg _ hu
    _ = fderiv ℝ Q.toFun (A.time,r) (a • n + (0,v.2)) := by
      rw [map_add,map_add,map_smul,map_smul,hn,htan]
    _ = _ := congrArg _ hu.symm

/-- Regular open comparisons attached to the same spatial identification
agree on every source overlap. -/
theorem OpenComparison.eqOn_of_attached {c : Constants} {A B : Wait} {O O' : Set Space3}
    (σ : SliceIdentification O O') (P Q : OpenComparison A B)
    (hSA : SolvedWait c A) (hSB : SolvedWait c B)
    (hAT : OrdConnected A.times) (hVert : VerticalCausality A)
    (hADM_A : ∀ p : Four, p.1 ∈ A.times → ∃ (h : Mat3) (N : ℝ) (V : Space3),
      h.PosDef ∧ 0 < N ∧ A.metric p = assemble h N (fun i => V i))
    (hADM_B : ∀ p : Four, p.1 ∈ B.times → ∃ (h : Mat3) (N : ℝ) (V : Space3),
      h.PosDef ∧ 0 < N ∧ B.metric p = assemble h N (fun i => V i))
    (hPA : CausallyAttached A O ∅ P.source) (hPB : CausallyAttached B O' ∅ P.target)
    (hQA : CausallyAttached A O ∅ Q.source) (hQB : CausallyAttached B O' ∅ Q.target)
    (hPa : ∀ w ∈ O, (A.time,w) ∈ P.source → P.toFun (A.time,w) = (B.time,σ.toFun w))
    (hPb : ∀ w ∈ O', (B.time,w) ∈ P.target → P.invFun (B.time,w) = (A.time,σ.invFun w))
    (hQa : ∀ w ∈ O, (A.time,w) ∈ Q.source → Q.toFun (A.time,w) = (B.time,σ.toFun w))
    (hQb : ∀ w ∈ O', (B.time,w) ∈ Q.target → Q.invFun (B.time,w) = (A.time,σ.invFun w)) :
    EqOn P.toFun Q.toFun (P.source ∩ Q.source) := by
  intro p hp
  obtain ⟨S,hS,hSub,hMark,hpS⟩ := attached_vertical_overlap hPA hQA hAT hVert hp
  have hR := hSub hMark
  have hr := markedTrace_inside hPA hR.1
  obtain ⟨h,N,V,hh,hN,hA⟩ := hADM_A (A.time,p.2) A.time_mem
  obtain ⟨k,M,W,hk,hM,hB⟩ := hADM_B (B.time,σ.toFun p.2) B.time_mem
  have hAst (q : Four) (hq : q ∈ P.source ∪ Q.source) : q.1 ∈ A.times :=
    hq.elim hPA.time_mem hQA.time_mem
  have hBst (q : Four) (hq : q ∈ P.target ∪ Q.target) : q.1 ∈ B.times :=
    hq.elim hPB.time_mem hQB.time_mem
  have hBs (q : Four) (hq : q ∈ P.target ∪ Q.target) : (B.metric q)ᵀ = B.metric q := by
    obtain ⟨k,M,W,hk,_,hB⟩ := hADM_B q (hBst q hq)
    rw [hB]
    exact (ADM.assemble_symm _ _ _ (Matrix.isHermitian_iff_isSymm.mp hk.1)).eq
  exact P.eqOn_of_preconnected Q
    (fun q hq => (hSA.margins q (hAst q hq)).2.2.ne)
    (fun i j => ((hSA.metric_smooth i j).of_le (by simp)).mono
      (fun q hq => ⟨hAst q (Or.inl hq.1), mem_univ _⟩))
    (fun q hq => (hSB.margins q (hBst q hq)).2.2.ne) hBs
    (fun i j => ((hSB.metric_smooth i j).of_le (by simp)).mono
      (fun q hq => ⟨hBst q hq, mem_univ _⟩)) hS hSub hMark
    ((hPa p.2 hr hR.1).trans (hQa p.2 hr hR.2).symm)
    (attached_fderiv_eq σ P Q hPA hPB hQA hQB hPa hPb hQa hQb hR.1 hR.2
      (Matrix.isHermitian_iff_isSymm.mp hh.1) hk hN hM hA hB) hpS

end QG.Scalar.Geometry
