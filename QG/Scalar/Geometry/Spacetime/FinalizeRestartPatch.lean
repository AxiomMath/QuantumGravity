import QG.Scalar.Geometry.Spacetime.PairedBoundaryExtrema
import QG.Scalar.Geometry.Spacetime.VerticalRestartCompatibility

/-! Restrict an oriented restart isometry to a comparison compatible with
the full identification on both overlaps. -/

noncomputable section

open Filter Matrix Set
open scoped Topology

namespace QG.Scalar.Geometry
open ScalarModel Canonical.CommonDevelopment Gauge

/-- Matching vertical states on the spacelike section identifies the restart
map throughout a cylinder. The inverse boundary limit gives a target
neighborhood on which the reverse overlap also agrees. -/
theorem Identification.finalize_restart_patch {c : Constants} {A B : Wait}
    {O O' : Set Space3} {σ : SliceIdentification O O'} (F : Identification A B σ)
    (hA : SolvedWait c A) (hB : SolvedWait c B)
    (hADMB : ∀ q : Four, q.1 ∈ B.times → ∃ (h : Mat3) (N : ℝ) (V : Space3),
      h.PosDef ∧ 0 < N ∧ B.metric q = assemble h N (fun j => V j))
    {W W' : Set Four} {H K : Four → Four} {V : Four → VerticalState}
    (hW : IsOpen W) (hW' : IsOpen W') (hWA : W ⊆ A.domain O) (hWB : W' ⊆ B.domain O')
    (hH : EqOn H F.toFun (W ∩ F.source))
    (hK : ContinuousOn K W') (hKEq : EqOn K F.invFun (W' ∩ F.target))
    (hImg : EqOn H (fun q => (V q).2.1) W)
    (hOrbit : ∀ s r, (s,r) ∈ W →
      HasDerivAt (fun t => V (t,r)) (verticalTransportField A B (V (s,r))) s)
    {z : Four} (hzW : z ∈ W) (hHzW' : H z ∈ W') (hPair : (z,H z) ∈ pairedExterior F)
    (P : OpenComparison A B) (hzP : z ∈ P.source) (hPz : P.toFun z = H z)
    (hPA : P.source ⊆ A.domain O) (hPB : P.target ⊆ B.domain O')
    (hConeA : ∀ p ∈ P.source, ∀ w : Four, 0 ≤ w.1 → metricPair (A.metric p) w w ≤ 0 →
      0 ≤ (fderiv ℝ P.toFun p w).1)
    (hConeB : ∀ p ∈ P.target, ∀ w : Four, 0 ≤ w.1 → metricPair (B.metric p) w w ≤ 0 →
      0 ≤ (fderiv ℝ P.invFun p w).1)
    {S : Set Space3} {f : Space3 → ℝ} (hS : IsOpen S) (hzS : z.2 ∈ S)
    (hf : ContinuousOn f S) (hfz : f z.2 = z.1)
    (hInit : ∀ w ∈ S, P.verticalState (f w,w) = V (f w,w)) :
    ∃ Q : OpenComparison A B, z ∈ Q.source ∧ Q.toFun z = H z ∧
      (OpenComparison.ofIdentification F).Compatible Q ∧
      Q.source ⊆ A.domain O ∧ Q.target ⊆ B.domain O' ∧
      (∀ p ∈ Q.source, ∀ w : Four, 0 ≤ w.1 → metricPair (A.metric p) w w ≤ 0 →
        0 ≤ (fderiv ℝ Q.toFun p w).1) ∧
      (∀ p ∈ Q.target, ∀ w : Four, 0 ≤ w.1 → metricPair (B.metric p) w w ≤ 0 →
        0 ≤ (fderiv ℝ Q.invFun p w).1) := by
  have hzN : z ∈ P.source ∩ W := ⟨hzP,hzW⟩
  obtain ⟨I₀,X₀,hI₀,hzI₀,hX₀,hzX₀,hN⟩ :=
    mem_nhds_prod_iff'.mp ((P.source_open.inter hW).mem_nhds hzN)
  obtain ⟨⟨l,u⟩,⟨hl,hu⟩,hIU⟩ := (nhds_basis_Ioo z.1).mem_iff.mp (hI₀.mem_nhds hzI₀)
  let I := Ioo l u
  let X := (S ∩ f ⁻¹' I) ∩ X₀
  let U := I ×ˢ X
  have hX : IsOpen X := (hf.isOpen_inter_preimage hS isOpen_Ioo).inter hX₀
  have hzX : z.2 ∈ X := by
    refine ⟨⟨hzS,?_⟩,hzX₀⟩
    change f z.2 ∈ Ioo l u
    rw [hfz]
    exact ⟨hl,hu⟩
  have hU : IsOpen U := isOpen_Ioo.prod hX
  have hzU : z ∈ U := ⟨⟨hl,hu⟩,hzX⟩
  have hUN : U ⊆ P.source ∩ W := fun _ hp => hN ⟨hIU hp.1,hp.2.2⟩
  have hUP : U ⊆ P.source := hUN.trans inter_subset_left
  have hUW : U ⊆ W := hUN.trans inter_subset_right
  have hAt : ∀ p ∈ P.source, p.1 ∈ A.times := fun _ hp => (interior_subset (hPA hp)).1
  have hBt : ∀ p ∈ P.target, p.1 ∈ B.times := fun _ hp => (interior_subset (hPB hp)).1
  have hBs (p : Four) (hp : p ∈ P.target) : (B.metric p)ᵀ = B.metric p := by
    obtain ⟨h,N,v,hh,_,he⟩ := hADMB p (hBt p hp)
    rw [he]
    exact ADM.assemble_symm h N _ (Matrix.isHermitian_iff_isSymm.mp hh.1)
  have hPEq : EqOn P.toFun H U :=
    P.eqOn_of_restart_orbits hA hB hAt hBt hBs isOpen_Ioo isPreconnected_Ioo hUP
      (fun _ hx => hx.1.2) (fun _ hx => hInit _ hx.1.1) (hImg.mono hUW)
      (fun s r hp => hOrbit s r (hUW hp))
  have hKz : K (H z) = z := by
    obtain ⟨_,_,x,hx,hxLim,hyLim⟩ := (mem_pairedExterior_iff (F := F)).mp hPair
    have hKLim : Tendsto (K ∘ F.toFun ∘ x) atTop (𝓝 (K (H z))) :=
      (hK.continuousAt (hW'.mem_nhds hHzW')).tendsto.comp hyLim
    refine tendsto_nhds_unique_of_eventuallyEq hKLim hxLim ?_
    filter_upwards [hyLim.eventually (hW'.mem_nhds hHzW')] with n hn
    exact (hKEq ⟨hn,F.maps (hx n)⟩).trans (F.leftInv (hx n))
  let Y := (W' ∩ K ⁻¹' U) ∩ P.target
  have hY : IsOpen Y := (hK.isOpen_inter_preimage hW' hU).inter P.target_open
  have hzY : P.toFun z ∈ Y := by
    refine ⟨?_,P.maps hzP⟩
    rw [hPz]
    refine ⟨hHzW',?_⟩
    change K (H z) ∈ U
    rwa [hKz]
  have hYP : Y ⊆ P.target := inter_subset_right
  let Q := P.restrictOpen hU hY hUP hYP
  refine ⟨Q,⟨hzU,hzY⟩,hPz,
    Identification.compatible_restart_restriction F P hU hY hUP hYP hPEq
      (hH.mono (inter_subset_inter_left _ hUW))
      (hKEq.mono (inter_subset_inter_left _ (fun _ hp => hp.1.1))) (fun _ hp => hp.1.2),
    fun _ hp => hWA (hUW hp.1),fun _ hp => hWB hp.1.1.1,?_,?_⟩
  · exact fun p hp w hw hc => hConeA p (hUP hp.1) w hw hc
  · exact fun p hp w hw hc => hConeB p (hYP hp.1) w hw hc

end QG.Scalar.Geometry
