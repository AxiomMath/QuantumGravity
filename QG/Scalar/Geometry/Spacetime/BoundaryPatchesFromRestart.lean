import QG.Scalar.Geometry.Spacetime.BoundaryRestartCallback
import QG.Scalar.Geometry.Spacetime.ActualRestartFlows

/-! At a full identification a paired exterior limit is excluded by a
compatible oriented local comparison through the selected spacelike graph. -/

noncomputable section
open Filter Set Matrix
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment Gauge

/-- The smooth forward orbit of one paired limit, with its invertible
boundary derivative and its transport equation in the original chart. -/
structure BoundaryOrbitAt {A B : Wait} {O O' : Set Space3} {σ : SliceIdentification O O'}
    (F : Identification A B σ) (u v : Four) where
  region : Set Four
  forward : Four → Four
  state : Four → VerticalState
  open_region : IsOpen region
  at_limit : u ∈ region
  smooth : ContDiffOn ℝ ∞ forward region
  image_limit : forward u = v
  agrees : EqOn forward F.toFun (region ∩ F.source)
  invertible : IsUnit (jacobian forward u).det
  continuous_state : ContinuousOn state region
  state_image : EqOn forward (fun q => (state q).2.1) region
  state_agrees : EqOn state (fun q => (q,forward q,jacobian forward q)) (region ∩ closure F.source)
  vertical_equation : ∀ s r, (s,r) ∈ region →
    HasDerivAt (fun t => state (t,r)) (verticalTransportField A B (state (s,r))) s

private theorem jacobian_det_continuousOn {H : Four → Four} {U : Set Four}
    (hU : IsOpen U) (hH : ContDiffOn ℝ ∞ H U) :
    ContinuousOn (fun q => (jacobian H q).det) U := by
  apply continuous_id.matrix_det.comp_continuousOn
  intro q hq
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  have hD := (hH.contDiffAt (hU.mem_nhds hq)).continuousAt_fderiv (by simp)
  have he := (coordinate i).continuous.continuousAt.comp
    (hD.clm_apply (show ContinuousAt (fun _ : Four => unit4 j) q from continuousAt_const))
  simpa only [Function.comp_def,coordinate_apply,jacobian,matrixOf_apply] using he

/-- The specified compatible restart supplier excludes exterior paired
limits of full comparisons, using only the two original open domains. -/
theorem boundaryPatches_of_compatible_restart {c : Constants} (hRestart : CompatibleRestartAtSection c)
    {A B : Wait} {O O' : Set Space3} {σ : SliceIdentification O O'}
    (F : Identification A B σ) (hFull : F.IsFull)
    (hA : MarkedCausalControl (c := c) A) (hB : MarkedCausalControl (c := c) B)
    (hADM_A : ∀ q : Four, q.1 ∈ A.times → ∃ (h : Mat3) (N : ℝ) (V : Space3),
      h.PosDef ∧ 0 < N ∧ A.metric q = assemble h N (fun j => V j))
    (hADM_B : ∀ q : Four, q.1 ∈ B.times → ∃ (h : Mat3) (N : ℝ) (V : Space3),
      h.PosDef ∧ 0 < N ∧ B.metric q = assemble h N (fun j => V j))
    (hFutureA : ∀ p ∈ F.source, ∀ w : Four, 0 ≤ w.1 → metricPair (A.metric p) w w ≤ 0 →
      0 ≤ (fderiv ℝ F.toFun p w).1)
    (hFutureB : ∀ p ∈ F.target, ∀ w : Four, 0 ≤ w.1 → metricPair (B.metric p) w w ≤ 0 →
      0 ≤ (fderiv ℝ F.invFun p w).1)
    (hOrbit : ∀ {u v : Four}, (u,v) ∈ pairedExterior F → u ∈ A.domain O → v ∈ B.domain O' →
      Nonempty (BoundaryOrbitAt F u v) ∧ Nonempty (BoundaryOrbitAt (reverseIdentification F) v u)) :
    BoundaryPatches F := by
  intro p u v hp hu hv huD hvD huOut hvOut
  have hPair := (mem_pairedExterior_iff (F := F)).mpr ⟨huOut,hvOut,p,hp,hu,hv⟩
  obtain ⟨a,ha,haD,hbD,haExt,_⟩ := Identification.exists_paired_exterior_extrema_of_control
    F hA hB hFutureA hFutureB hPair huD hvD
  obtain ⟨⟨H⟩,⟨K⟩⟩ := hOrbit ha haD hbD
  let W' := K.region ∩ B.domain O'
  have hW' : IsOpen W' := K.open_region.inter isOpen_interior
  have hHa : H.forward a.1 ∈ W' := H.image_limit.symm ▸ ⟨K.at_limit,hbD⟩
  let U := H.region ∩ {q | (jacobian H.forward q).det ≠ 0}
  have hU : IsOpen U := (jacobian_det_continuousOn H.open_region H.smooth).isOpen_inter_preimage
    H.open_region isClosed_singleton.isOpen_compl
  have haU : a.1 ∈ U := ⟨H.at_limit,isUnit_iff_ne_zero.mp H.invertible⟩
  let N := U ∩ H.forward ⁻¹' W'
  have hN : IsOpen N :=
    (H.smooth.continuousOn.mono (show U ⊆ H.region from inter_subset_left)).isOpen_inter_preimage hU hW'
  obtain ⟨W,tip,τ,hW,haW,hWN,hWD,hTip,hTrap,hTime,hτ⟩ :=
    exists_actual_restart_profile_at_exterior_extremum hA
      (fun q hq => by obtain ⟨h,n,V,hh,_,he⟩ := hADM_A q hq; exact ⟨h,n,V,hh,he⟩)
      F.source_domain haD ha.2.1 haExt (hN.mem_nhds ⟨haU,hHa⟩)
  have hWH : W ⊆ H.region := fun q hq => (hWN hq).1.1
  have hMap : MapsTo H.forward W W' := fun q hq => (hWN hq).2
  have hEq : EqOn H.forward F.toFun (W ∩ F.source) :=
    H.agrees.mono (inter_subset_inter_left _ hWH)
  have hTrans := Identification.pairedExteriorPredecessorTransport F hA hB hFutureA hFutureB
  obtain ⟨z,S,f,hzW,hzPair,hzA,hzB,hS,hzS,hf,hfz,hGraph,hData⟩ :=
    Identification.exists_paired_spacelike_restart F hA hB.solved hTrans hW hWD
      ((H.smooth.mono hWH).of_le (by simp)) (fun q hq => (hMap hq).2)
      hEq hTip hTrap hTime haW ha.2.1 hτ
  obtain ⟨P,hzP,hzImage,hPCompat,hPA,hPB,hConeA,hConeB⟩ :=
    hRestart F hA hB hADM_A hADM_B hW hW' hWD inter_subset_right hMap
      (H.smooth.mono hWH) hEq (K.smooth.continuousOn.mono inter_subset_left)
      (K.agrees.mono (inter_subset_inter_left _ inter_subset_left))
      (H.continuous_state.mono hWH) (H.state_image.mono hWH)
      (H.state_agrees.mono (inter_subset_inter_left _ hWH))
      (fun s r h => H.vertical_equation s r (hWH h))
      hzW hzPair (isUnit_iff_ne_zero.mpr (hWN hzW).1.2) hS hzS hf hfz hGraph hData
  exact (Identification.IsFull.no_compatible_patch_at_paired_extrema hFull hA hB P hPCompat
    hPA hPB hConeA hConeB hzP (hzImage.symm ▸ hzPair) hzA (hzImage.symm ▸ hzB)).elim

end QG.Scalar.Geometry
