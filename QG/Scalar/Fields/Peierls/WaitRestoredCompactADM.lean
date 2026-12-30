import QG.Scalar.Fields.Peierls.WaitRestoredADMSlice
import QG.Scalar.Fields.Peierls.WaitCompactChartADM
import QG.Scalar.Fields.Peierls.WaitCompactChartGauge
import QG.Scalar.Fields.Peierls.WaitCompactEulerJet

/-! Apply the compact ADM comparison on the same restored Green direction. -/

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.ADM
open QG.Scalar.Geometry.Dirichlet QG.Geometry.Hamiltonian
open QG.Canonical.Energy (spatialBlock_assemble)
open private posDef_of_eventually_symmetric from QG.Scalar.Fields.Peierls.WaitBoundaryParameter
open private coordinateCut_contDiffOn normalCut_contDiffOn from QG.Scalar.Fields.Peierls.WaitBoundaryJets
open private boundaryLegendreDirection_smooth from QG.Scalar.Fields.Peierls.WaitLegendreCarrier
open private matrix_det_smooth from QG.Scalar.Geometry.Dirichlet.PerturbSmooth

private abbrev Param := ℝ × Four

set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 2048

/-- Exact compact comparison for the affine ray formed by the restored
coefficient variations, when the canonical chart representatives of that
same direction have been chosen at all interior dates. -/
theorem wait_compactADM_of_chart_source (c : Constants) :
    ∃ δ > 0, ∀ {x : Realized c} (e : Canonical.Background x) {d : History} {i : ℕ}
      (_ : Canonical.Regular e d) (_ : i < d.length)
      {W D : Source}
      (_ : ∀ j k, ContDiffOn ℝ ∞ (fun p => W.1 p j k) (interior d i ×ˢ univ))
      (_ : ContDiffOn ℝ ∞ W.2 (interior d i ×ˢ univ))
      (_ : ∀ p ∈ interior d i ×ˢ univ, (W.1 p).IsSymm)
      (a w : ℝ → Auxiliary 2) (v : ℝ → Amp),
      let I := interior d i
      let y := Canonical.segment e d i
      let g := Canonical.waitMetric e d i
      let φ := Canonical.waitScalar e d i
      let h := waitSpatialMetric e d i
      let N := waitLapse e d i
      let V := fun j q => waitShift e d i q j
      let H (s : ℝ) (q : Four) := h q + s • boundarySpatialVariation W.1 q
      let L (s : ℝ) (q : Four) := N q + s * boundaryLapseVariation N V W.1 q
      let X (s : ℝ) (k : Axis) (q : Four) := V k q + s * boundaryShiftVariation h V W.1 k q
      let Ψ := affineScalar φ W.2
      let Z (q : Four) := boundaryLegendreDirection c g φ W q
      (∀ t ∈ I, e.lift (y t) = realizeAux (a t)) →
      (∀ t ∈ I, SmoothEnergy (v t) ∧
        (∀ r, candidateRayMetricRate c (v t) (w t) r = (Z (t,r)).metric) ∧
        (∀ r, candidateRayMomentumRate c (v t) (w t) r = (Z (t,r)).momentum) ∧
        (∀ r, (Z (t,r)).phi = position (v t) sc r) ∧
        (∀ r, (Z (t,r)).pi = velocity (v t) sc r) ∧
        (∀ r, (realizeAux (w t)).2.1 r = boundaryLapseVariation N V W.1 (t,r)) ∧
        (∀ j r, (realizeAux (w t)).2.2 j r = boundaryShiftVariation h V W.1 j (t,r)) ∧
        (∀ f ∈ auxFields (realizeAux (w t)), ContDiff ℝ ∞ f)) →
      (∀ q : Four, q.1 ∈ I →
        HasDerivAt (fun s : ℝ => fieldEq c (g+s • W.1) (φ+s • W.2) q) (D.1 q,D.2 q) 0) →
      ∀ t ∈ I, xNorm 2 (y t) + ‖a t‖ < δ →
      ∀ b : TestAux, compactAux b →
      let Probe (s : ℝ) : Source :=
        (fun q => sliceChartMetricTangent c (coordinates 2 (y t + s • v t),a t + s • w t)
          (0,includeAux 2 b) q.2, 0)
      let G (s : ℝ) := admMetric (H s) (L s) (X s)
      G 0 = g ∧
      CompactAuxiliaryADMFirstVariation c (y t) (v t) (a t) (w t) b G Ψ Probe t ∧
      HasDerivAt (fun s : ℝ => ∫ r, compactEulerPairDensity c G Ψ Probe t (s,r))
        (sourcePairAt g D (Probe 0) t) 0 := by
  obtain ⟨δ,hδ,hRay⟩ := compactChartRay_eventually_regular_finite c
  refine ⟨δ,hδ,?_⟩
  intro x e d i hd hi W D hW hψ hSym a w v I y g φ h N V H L X Ψ Z haLift hChart hEuler
  let S : Set Four := I ×ˢ univ
  let U : Set Param := Prod.snd ⁻¹' S
  let O : Set Param := {q ∈ U | (H q.1 q.2).PosDef ∧ 0 < L q.1 q.2}
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  have hU : IsOpen U := hS.preimage continuous_snd
  obtain ⟨B,hB⟩ := wait_openADM e hd hi
  have hSub : S ⊆ B ×ˢ (univ : Set Space3) := prod_mono hB.interior_subset subset_rfl
  have hh (i j : Axis) := (hB.spatial_smooth i j).mono hSub
  have hN := hB.lapse_smooth.mono hSub
  have hV (j : Axis) := (hB.shift_smooth j).mono hSub
  have hφ := hB.scalar_smooth.mono hSub
  have hPos (q : Four) (hq : q ∈ S) :=
    wait_ADM_positive e hd hi hq.1
  obtain ⟨hdL,hdX⟩ := boundaryMultiplierVariations_smooth hS hh hN hV hW
    (fun q hq => ⟨(hPos q hq).1,(hPos q hq).2.1⟩)
  have hPull {f : Four → ℝ} (hf : ContDiffOn ℝ ∞ f S) :
      ContDiffOn ℝ ∞ (fun z : Param => f z.2) U :=
    hf.comp contDiff_snd.contDiffOn (fun _ hz => hz)
  have hH (j k : Axis) : ContDiffOn ℝ ∞ (fun q : Param => H q.1 q.2 j k) U :=
    (hPull (hh j k)).add (contDiff_fst.contDiffOn.mul (hPull (hW j.succ k.succ)))
  have hL : ContDiffOn ℝ ∞ (fun q : Param => L q.1 q.2) U :=
    (hPull hN).add (contDiff_fst.contDiffOn.mul (hPull hdL))
  have hX (j : Axis) : ContDiffOn ℝ ∞ (fun q : Param => X q.1 j q.2) U :=
    (hPull (hV j)).add (contDiff_fst.contDiffOn.mul (hPull (hdX j)))
  have hΨ : ContDiffOn ℝ ∞ (fun q : Param => Ψ q.1 q.2) U :=
    (hPull hφ).add (contDiff_fst.contDiffOn.mul (hPull hψ))
  have hSymH (q : Param) (hq : q ∈ U) : (H q.1 q.2).IsSymm := by
    have hs := isHermitian_iff_isSymm.mp (hPos q.2 hq).1.1
    have ht : (boundarySpatialVariation W.1 q.2).IsSymm := (hSym q.2 hq).submatrix Fin.succ
    change (h q.2 + q.1 • boundarySpatialVariation W.1 q.2)ᵀ = _
    rw [Matrix.transpose_add, Matrix.transpose_smul,hs.eq,ht.eq]
  have hO : IsOpen O := isOpen_iff_mem_nhds.mpr fun q hq => by
    have hUq : ∀ᶠ p in 𝓝 q, p ∈ U := hU.mem_nhds hq.1
    have hHp := posDef_of_eventually_symmetric
      (fun j k => ((hH j k).continuousOn.continuousAt (hU.mem_nhds hq.1)))
      (hUq.mono hSymH) hq.2.1
    have hLp := (hL.continuousOn.continuousAt (hU.mem_nhds hq.1)).eventually (Ioi_mem_nhds hq.2.2)
    exact hUq.and (hHp.and hLp)
  have hOU : O ⊆ U := inter_subset_left
  have hSlots (s t : ℝ) (ht : t ∈ I) :=
    (wait_restored_chartRay_slots (W := W) (w := w t) e hd hi ht (hChart t ht).1 (haLift t ht)
      (hChart t ht).2.1 (hChart t ht).2.2.1 (hChart t ht).2.2.2.1
      (hChart t ht).2.2.2.2.1 (hChart t ht).2.2.2.2.2.1
      (hChart t ht).2.2.2.2.2.2.1).1 s
  let P (q : Param) := (candidateRayData (y q.2.1) (v q.2.1) q.1).momentum c
    (candidateRayPotentials (a q.2.1) (w q.2.1) q.1) q.2.2
  let pScalar (q : Param) := (candidateRayData (y q.2.1) (v q.2.1) q.1).pi q.2.2
  let Q (q : Param) := tensorLegendreRate c (H q.1) (L q.1) (X q.1) q.2
  let π (q : Param) := scalarLegendreRate (H q.1) (L q.1) (X q.1) (Ψ q.1) q.2
  have hP₀ (j k : Axis) : ContDiffOn ℝ ∞
      (fun q : Four => tensorLegendreRate c h N V q j k) S := by
    have hz : ContDiffOn ℝ ∞ (fun q : Param => tensorLegendreRate c h N V q.2 j k) U :=
      (boundaryJets_contDiffOn (h := fun _ : ℝ => h) (N := fun _ => N)
      (V := fun _ => V) c hU (fun j k => hPull (hh j k)) (hPull hN) (fun j => hPull (hV j))
      (fun q hq => ⟨(hPos q.2 hq).1.det_pos,(hPos q.2 hq).2.1⟩)).2.2 j k
    exact hz.comp (f := fun q => ((0 : ℝ),q))
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hq => hq)
  have hπ₀ : ContDiffOn ℝ ∞ (scalarLegendreRate h N V φ) S := by
    have hv : ContDiffOn ℝ ∞ (fun q => Real.sqrt (h q).det) S := by
      apply ContDiffOn.sqrt _ (fun q hq => (hPos q hq).1.det_pos.ne')
      intro q hq
      exact (matrix_det_smooth (fun j k => (hh j k).contDiffAt (hS.mem_nhds hq))).contDiffWithinAt
    have hn : ContDiffOn ℝ ∞ (fun q : Param => normalD V φ q.2) U :=
      normalCut_contDiffOn (V := fun _ : ℝ => V) (F := fun q : Param => φ q.2) hU
        (hPull hφ) (fun j => hPull (hV j))
    have hD : ContDiffOn ℝ ∞ (normalD V φ) S :=
      hn.comp (f := fun q => ((0 : ℝ),q))
        (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hq => hq)
    exact (hv.div hN (fun q hq => (hPos q hq).2.1.ne')).mul hD
  have hZ (q : Four) (hq : q ∈ S) :
      (∀ j k, ContDiffAt ℝ ∞ (fun p => (Z p).momentum j k) q) ∧
        ContDiffAt ℝ ∞ (fun p => (Z p).pi) q := by
    have hReg := wait_development_regular e hd hi
    have hg : ContDiffOn ℝ ∞ g S := by
      intro p hp
      exact (contDiffAt_metric_iff.mpr fun j k =>
        ((hB.metric_smooth j k).mono hSub).contDiffAt (hS.mem_nhds hp)).contDiffWithinAt
    have hM : ContDiffOn ℝ ∞ W.1 S := by
      intro p hp
      exact (contDiffAt_metric_iff.mpr fun j k =>
        (hW j k).contDiffAt (hS.mem_nhds hp)).contDiffWithinAt
    have hAdm (p : Four) (hp : p ∈ S) : (spatialBlock (g p)).PosDef ∧ 0 < blockLapseSq (g p) := by
      change (spatialBlock (assemble (h p) (N p) (fun j => V j p))).PosDef ∧
        0 < blockLapseSq (assemble (h p) (N p) (fun j => V j p))
      rw [spatialBlock_assemble,blockLapseSq_assemble _ _ _ (hPos p hp).1]
      exact ⟨(hPos p hp).1,sq_pos_of_pos (hPos p hp).2.1⟩
    have h := boundaryLegendreDirection_smooth (c := c) hS hg hφ hM hψ
      (fun p hp => ⟨(hReg.signature p hp).1,hSym p hp⟩) hAdm hq
    exact ⟨h.2.1,h.2.2.2⟩
  have hAff (q : Param) (hq : q ∈ U) :
      P q = tensorLegendreRate c h N V q.2 + q.1 • (Z q.2).momentum ∧
        pScalar q = scalarLegendreRate h N V φ q.2 + q.1 * (Z q.2).pi := by
    obtain ⟨s,t,r⟩ := q
    have ht : t ∈ I := hq.1
    have hBr := segment_branch e hd hi ht
    have hReg := Energy.regularPoint_of_stationary hBr.stationary hBr.smooth
    change Energy.RegularPoint c (y t) (e.lift (y t)) at hReg
    rw [haLift t ht] at hReg
    have hm := wait_legendre_momenta_eq_canonical e hd hi (p := (t,r)) ht
    change tensorLegendreRate c h N V (t,r) = spatialMomentum c (y t) (e.lift (y t)) r ∧
      scalarLegendreRate h N V φ (t,r) = velocity (y t) sc r at hm
    rw [haLift t ht] at hm
    constructor
    · change (candidateRayData (y t) (v t) s).momentum c (candidateRayPotentials (a t) (w t) s) r = _
      rw [candidateRay_momentum_affine (hBr.smooth 2) ((hChart t ht).1 2) hReg
        (realizeAux_contDiff_one _) (realizeAux_contDiff_one _),
        (hChart t ht).2.2.1, Energy.momentum_data,hm.1]
    · change (candidateRayData (y t) (v t) s).pi r = _
      rw [(candidateRay_scalar_affine (hBr.smooth 2) ((hChart t ht).1 2) s).2,hm.2,(hChart t ht).2.2.2.2.1]
      rfl
  have hP₁ (j k : Axis) : ContDiffOn ℝ ∞ (fun q => P q j k) U := by
    have hz : ContDiffOn ℝ ∞ (fun q : Four => (Z q).momentum j k) S :=
      fun q hq => ((hZ q hq).1 j k).contDiffWithinAt
    apply ((hPull (hP₀ j k)).add (contDiff_fst.contDiffOn.mul (hPull hz))).congr
    intro q hq
    rw [(hAff q hq).1,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  have hπ₁ : ContDiffOn ℝ ∞ pScalar U := by
    have hz : ContDiffOn ℝ ∞ (fun q : Four => (Z q).pi) S :=
      fun q hq => (hZ q hq).2.contDiffWithinAt
    exact ((hPull hπ₀).add (contDiff_fst.contDiffOn.mul (hPull hz))).congr
      (fun q hq => (hAff q hq).2)
  have hQ : ∀ j k, ContDiffOn ℝ ∞ (fun q => Q q j k) O :=
    (boundaryJets_contDiffOn c hO (fun j k => (hH j k).mono hOU) (hL.mono hOU)
      (fun j => (hX j).mono hOU) (fun _ hq => ⟨hq.2.1.det_pos,hq.2.2⟩)).2.2
  have hπ : ContDiffOn ℝ ∞ π O := by
    have hv : ContDiffOn ℝ ∞ (fun q : Param => Real.sqrt (H q.1 q.2).det) O := by
      apply ContDiffOn.sqrt _ (fun q hq => hq.2.1.det_pos.ne')
      intro q hq
      exact (matrix_det_smooth (fun j k =>
        ((hH j k).mono hOU).contDiffAt (hO.mem_nhds hq))).contDiffWithinAt
    exact (hv.div (hL.mono hOU) (fun _ hq => hq.2.2.ne')).mul
      (normalCut_contDiffOn hO (hΨ.mono hOU) (fun j => (hX j).mono hOU))
  have hGeom (q : Four) (hq : q ∈ S) :=
    restoredADMPath_local (c := c) (W := W) hS hh hN hV hφ hW hψ
      (fun p hp => ⟨(hPos p hp).1,(hPos p hp).2.1⟩) hSym hq
  have hBase {q : Four} (hq : q ∈ S) :
      Q (0,q) = tensorLegendreRate c h N V q ∧ π (0,q) = scalarLegendreRate h N V φ q := by
    have h₁ : H 0 = h := by funext p; simp [H]
    have h₂ : L 0 = N := by funext p; simp [L]
    have h₃ : X 0 = V := by funext j p; simp [X]
    simp [Q,π,h₁,h₂,h₃,show Ψ 0 = φ from affineScalar_zero ..]
  have hMatchP (j k : Axis) : SameParameterTangent O (fun q => P q j k) (fun q => Q q j k) := by
    refine ⟨(hP₁ j k).mono hOU,hQ j k,fun q hq => ?_,fun q hq => ?_⟩
    · rw [(hAff (0,q) hq.1).1, (hBase hq.1).1, zero_smul,add_zero]
    · have hd := (hGeom q hq.1).1 j k
      refine ⟨(Z q).momentum j k,?_,hd⟩
      have he (s : ℝ) : P (s,q) j k = tensorLegendreRate c h N V q j k + s * (Z q).momentum j k := by
        rw [(hAff (s,q) hq.1).1,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
      exact (hasDerivAt_affine_value _ _).congr_of_eventuallyEq (.of_forall he)
  have hMatchπ : SameParameterTangent O pScalar π := by
    refine ⟨hπ₁.mono hOU,hπ,fun q hq => ?_,fun q hq => ?_⟩
    · rw [(hAff (0,q) hq.1).2,(hBase hq.1).2,zero_mul,add_zero]
    · refine ⟨(Z q).pi,?_,(hGeom q hq.1).2.1⟩
      have he (s : ℝ) : pScalar (s,q) = scalarLegendreRate h N V φ q + s * (Z q).pi :=
        (hAff (s,q) hq.1).2
      exact (hasDerivAt_affine_value _ _).congr_of_eventuallyEq (.of_forall he)
  intro t ht hSmall b hb Probe G
  have hBr := segment_branch e hd hi ht
  have hAux (f : Function3) (hf : f ∈ auxFields (realizeAux (a t))) : ContDiff ℝ ∞ f := by
    rw [← haLift t ht] at hf
    exact contDiff_infty.mpr fun n => (hBr.stationary.regular f hf).1 n
  have hReg := hRay hBr.smooth (hChart t ht).1 hAux
    (hChart t ht).2.2.2.2.2.2.2 hSmall
  have hNear : ∀ᶠ s : ℝ in 𝓝 0, ∀ r : Space3, (s,(t,r)) ∈ O := by
    filter_upwards [hReg] with s hs r
    obtain ⟨hH,hL,_,_⟩ := hSlots s t ht
    refine ⟨⟨ht,mem_univ _⟩,?_⟩
    change (H s (t,r)).PosDef ∧ 0 < L s (t,r)
    have hMetricAt : H s (t,r) =
        (Energy.data (y t + s • v t)).metric c (Energy.potentials (realizeAux (a t + s • w t))) r :=
      congrFun (hH.trans (Energy.metric_data ..).symm) r
    have hLapseAt : L s (t,r) = 1 + (realizeAux (a t + s • w t)).2.1 r :=
      congrFun hL r
    rw [hMetricAt,hLapseAt]
    exact ⟨hs.2.1.positive r,hs.2.1.lapse r⟩
  have hIntegral :
      CompactAuxiliaryADMFirstVariation c (y t) (v t) (a t) (w t) b G Ψ Probe t ∧
      (∀ {D' : Space3 → ℝ},
        (∀ r, HasDerivAt (fun s => compactEulerPairDensity c G Ψ Probe t (s,r)) (D' r) 0) →
        HasDerivAt (fun s => ∫ r, compactEulerPairDensity c G Ψ Probe t (s,r)) (∫ r, D' r) 0) := by
    apply compactAuxiliaryADMFirstVariation_of_matching_chart_source c y v a w b hb t H L Ψ X Probe hO
      hNear.self_of_nhds hNear (fun j k => (hH j k).mono hOU) (hL.mono hOU)
      (fun j => (hX j).mono hOU) (hΨ.mono hOU) (fun _ hq => hq.2) ?_ hMatchP hMatchπ ?_
      (.of_forall fun _ _ => ⟨rfl,rfl⟩)
    · intro s τ hτ
      obtain ⟨q,⟨p,hp,rfl⟩,rfl⟩ := hτ
      obtain ⟨hH,hL,hX,hΨ⟩ := hSlots s p.2.1 hp.1.1
      exact ⟨hH.trans (Energy.metric_data ..).symm,hL,hX,hΨ⟩
    · filter_upwards [hReg] with s hs
      refine ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2,?_⟩
      have hsmooth {F : Param → ℝ} (hF : ContDiffOn ℝ ∞ F U) (r : Space3) :
          ContDiffAt ℝ ∞ (fun q => F (s,q)) (t,r) :=
        (hF.contDiffAt (hU.mem_nhds (show (s,(t,r)) ∈ U from ⟨ht,mem_univ _⟩))).comp _
          (contDiffAt_const.prodMk contDiffAt_id)
      refine tangentToGauge_of_timeRate (fun r j k => (hsmooth (hH j k) r).of_le (by simp))
        (fun r j k => (hsmooth (hP₁ j k) r).differentiableAt (by simp)) ?_ ?_
      · filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ r
        have hBr := segment_branch e hd hi hτ
        have hY : SmoothEnergy (y τ + s • v τ) := fun n => x_add (hBr.smooth n) (x_smul s ((hChart τ hτ).1 n))
        exact canonical_chart_momentum_trace c hY (realizeAux (a τ + s • w τ)) r
      · filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ j r
        have hBr := segment_branch e hd hi hτ
        have hY : SmoothEnergy (y τ + s • v τ) := fun n => x_add (hBr.smooth n) (x_smul s ((hChart τ hτ).1 n))
        have he (x : Space3) : H s (τ,x) = spatialMetric c (y τ + s • v τ) (realizeAux (a τ + s • w τ)) x :=
          congrFun (hSlots s τ hτ).1 x
        simp_rw [he]
        exact canonical_chart_metric_div c hY (realizeAux (a τ + s • w τ)) j r
  have hG₀ : G 0 = g := by
    have h₁ : H 0 = h := by funext p; simp [H]
    have h₂ : L 0 = N := by funext p; simp [L]
    have h₃ : X 0 = V := by funext j p; simp [X]
    simp only [G,h₁,h₂,h₃]
    rfl
  have hΨ₀ : Ψ 0 = φ := affineScalar_zero ..
  refine ⟨hG₀,hIntegral.1,?_⟩
  rw [← hG₀]
  apply hIntegral.2
  intro r
  have hEuler₀ : fieldEq c (G 0) (Ψ 0) (t,r) = 0 := by
    rw [hG₀,hΨ₀]
    exact wait_fieldEq_interior e hd hi ht
  have hEuler := (hGeom (t,r) ⟨ht,mem_univ _⟩).2.2 _ (hEuler (t,r) ht)
  have hMass : DifferentiableAt ℝ (fun s : ℝ => massElement (G s (t,r))) 0 := by
    have hD : ContDiffAt ℝ ∞ (fun s : ℝ => (H s (t,r)).det) 0 :=
      matrix_det_smooth fun j k => contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)
    have hL : ContDiffAt ℝ ∞ (fun s : ℝ => L s (t,r)) 0 :=
      contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)
    have hPositive : 0 < (L 0 (t,r)) ^ 2 * (H 0 (t,r)).det :=
      mul_pos (sq_pos_of_pos (hNear.self_of_nhds r).2.2) (hNear.self_of_nhds r).2.1.det_pos
    have hDiff := (((hL.pow 2).mul hD).sqrt hPositive.ne').differentiableAt (by simp)
    exact hDiff.congr_of_eventuallyEq (.of_forall fun s => by
      change Real.sqrt (-(assemble (H s (t,r)) (L s (t,r)) (fun j => X s j (t,r))).det) = _
      rw [det_assemble _ _ _ (hSymH (s,(t,r)) ⟨ht,mem_univ _⟩),neg_mul,neg_neg])
  exact compactEulerPairDensity_hasDerivAt_source c (D := D) (by simpa only [Prod.mk_zero_zero] using hEuler₀) hEuler
    (sliceChartAuxiliaryProbe_differentiableAt c hBr.smooth (hChart t ht).1 (a t) (w t) b r)
    (differentiableAt_const (0 : ℝ)) hMass

/-- The homogeneous specialization on the restored Green difference. -/
theorem wait_restored_compactADM_of_chart (c : Constants) :
    ∃ δ > 0, ∀ {x : Realized c} (e : Canonical.Background x) {d : History} {i : ℕ}
      (_ : Canonical.Regular e d) (_ : i < d.length)
      {J ret adv : Source} {u : ℝ → Potential 2}
      (_ : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J ret true)
      (_ : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J adv false)
      (_ : ContDiffOn ℝ ∞ (fun p : Four => auxShift p.2 ((0,u p.1) : Auxiliary 2))
        (interior d i ×ˢ univ))
      (a w : ℝ → Auxiliary 2) (v : ℝ → Amp),
      let I := interior d i
      let y := Canonical.segment e d i
      let g := Canonical.waitMetric e d i
      let φ := Canonical.waitScalar e d i
      let W := Null.movePoints g φ (ret - adv) (wait_flatGaugeCorrectionVector e d i u)
      let h := waitSpatialMetric e d i
      let N := waitLapse e d i
      let V := fun j q => waitShift e d i q j
      let H (s : ℝ) (q : Four) := h q + s • boundarySpatialVariation W.1 q
      let L (s : ℝ) (q : Four) := N q + s * boundaryLapseVariation N V W.1 q
      let X (s : ℝ) (k : Axis) (q : Four) := V k q + s * boundaryShiftVariation h V W.1 k q
      let Ψ := affineScalar φ W.2
      let Z (q : Four) := boundaryLegendreDirection c g φ W q
      (∀ t ∈ I, e.lift (y t) = realizeAux (a t)) →
      (∀ t ∈ I, SmoothEnergy (v t) ∧
        (∀ r, candidateRayMetricRate c (v t) (w t) r = (Z (t,r)).metric) ∧
        (∀ r, candidateRayMomentumRate c (v t) (w t) r = (Z (t,r)).momentum) ∧
        (∀ r, (Z (t,r)).phi = position (v t) sc r) ∧
        (∀ r, (Z (t,r)).pi = velocity (v t) sc r) ∧
        (∀ r, (realizeAux (w t)).2.1 r = boundaryLapseVariation N V W.1 (t,r)) ∧
        (∀ j r, (realizeAux (w t)).2.2 j r = boundaryShiftVariation h V W.1 j (t,r)) ∧
        (∀ f ∈ auxFields (realizeAux (w t)), ContDiff ℝ ∞ f)) →
      (∀ q : Four, q.1 ∈ I →
        HasDerivAt (fun s : ℝ => fieldEq c (g+s • W.1) (φ+s • W.2) q) 0 0) →
      ∀ t ∈ I, xNorm 2 (y t) + ‖a t‖ < δ →
      ∀ b : TestAux, compactAux b →
      let Probe (s : ℝ) : Source :=
        (fun q => sliceChartMetricTangent c (coordinates 2 (y t + s • v t),a t + s • w t)
          (0,includeAux 2 b) q.2, 0)
      let G (s : ℝ) := admMetric (H s) (L s) (X s)
      CompactAuxiliaryADMFirstVariation c (y t) (v t) (a t) (w t) b G Ψ Probe t ∧
      HasDerivAt (fun s : ℝ => ∫ r, compactEulerPairDensity c G Ψ Probe t (s,r)) 0 0 := by
  obtain ⟨δ,hδ,hCompact⟩ := wait_compactADM_of_chart_source c
  refine ⟨δ,hδ,?_⟩
  intro x e d i hd hi J ret adv u hr ha hu a w v I y g φ W h N V H L X Ψ Z haLift hChart hHom
  obtain ⟨hW,hψ,hSym⟩ := wait_restoredVariation_smooth e hd hi hr ha hu
  intro t ht hSmall b hb
  obtain ⟨_,hCmp,hEuler⟩ := hCompact e hd hi (W := W) (D := 0) hW hψ hSym a w v haLift hChart
    (fun q hq => hHom q hq) t ht hSmall b hb
  exact ⟨hCmp,by simpa [sourcePairAt,contract] using hEuler⟩

end QG.Scalar.Fields
