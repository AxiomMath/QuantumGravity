import QG.Scalar.Fields.Peierls.WaitRestoredADMChartJet
import QG.Scalar.Fields.Peierls.WaitMomentumParameterJets
import QG.Scalar.Fields.Slices.ADMWaitSupport

/-! Local regularity and Legendre and Euler jets on the actual affine ADM ray. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry.ADM QG.Canonical.ProperChange
open QG.Canonical.Energy (spatialBlock_assemble)
open QG.Geometry.Hamiltonian (Direction)
open private assemble_contDiffOn_entries boundaryGeometricMomentum_assemble
  from QG.Scalar.Fields.Peierls.WaitGaugeTraceBoundary
open private posDef_of_eventually_symmetric from QG.Scalar.Fields.Peierls.WaitBoundaryParameter

private abbrev Param := ℝ × Four

/-- Extracted covariant multiplier directions are smooth on the same regular patch. -/
theorem boundaryMultiplierVariations_smooth {S : Set Four} (hS : IsOpen S)
    {h : Four → Mat3} {N : Function4} {V : Axis → Function4} {m : Metric4}
    (hh : ∀ i j, ContDiffOn ℝ ∞ (fun q => h q i j) S)
    (hN : ContDiffOn ℝ ∞ N S) (hV : ∀ k, ContDiffOn ℝ ∞ (V k) S)
    (hm : ∀ i j, ContDiffOn ℝ ∞ (fun q => m q i j) S)
    (hPos : ∀ q ∈ S, (h q).PosDef ∧ 0 < N q) :
    ContDiffOn ℝ ∞ (boundaryLapseVariation N V m) S ∧
    ∀ i, ContDiffOn ℝ ∞ (boundaryShiftVariation h V m i) S := by
  have hQ (i j : Index) : ContDiffOn ℝ ∞ (fun q => admFrame V q i j) S := by
    intro q hq
    exact ((contDiffAt_metric_iff.mp (admFrame_smooth_at
      (fun k => (hV k).contDiffAt (hS.mem_nhds hq)))) i j).contDiffWithinAt
  have hF (i j : Index) : ContDiffOn ℝ ∞ (fun q => frameMetric m (admFrame V) q i j) S := by
    simp only [frameMetric,Matrix.mul_apply,Matrix.transpose_apply]
    exact ContDiffOn.sum fun k _ =>
      (ContDiffOn.sum fun a _ => (hQ a i).mul (hm a k)).mul (hQ k j)
  refine ⟨(hF 0 0).neg.div (contDiffOn_const.mul hN)
    (fun q hq => mul_ne_zero two_ne_zero (hPos q hq).2.ne'),?_⟩
  intro i
  change ContDiffOn ℝ ∞ (fun q => ∑ j, (h q)⁻¹ i j * frameMetric m (admFrame V) q j.succ 0) S
  exact ContDiffOn.sum fun j _ =>
    (inv_contDiffOn_entries hh (fun q hq => (hPos q hq).1.det_pos.ne') i j).mul (hF j.succ 0)

/-- The geometric Legendre and Euler derivatives on the affine ADM ray
are the derivatives of the original covariant perturbation at the same
point. The metric, lapse and shift of the ray are affine in the parameter. -/
theorem restoredADMPath_local {c : Constants} {S : Set Four} (hS : IsOpen S)
    {h : Four → Mat3} {N : Function4} {V : Axis → Function4} {φ : Function4} {W : Source}
    (hh : ∀ i j, ContDiffOn ℝ ∞ (fun q => h q i j) S)
    (hN : ContDiffOn ℝ ∞ N S) (hV : ∀ k, ContDiffOn ℝ ∞ (V k) S)
    (hφ : ContDiffOn ℝ ∞ φ S) (hW : ∀ i j, ContDiffOn ℝ ∞ (fun q => W.1 q i j) S)
    (hψ : ContDiffOn ℝ ∞ W.2 S)
    (hPos : ∀ q ∈ S, (h q).PosDef ∧ 0 < N q)
    (hSym : ∀ q ∈ S, (W.1 q).IsSymm)
    {q : Four} (hq : q ∈ S) :
    let g := admMetric h N V
    let H (s : ℝ) (q : Four) := h q + s • boundarySpatialVariation W.1 q
    let L (s : ℝ) (q : Four) := N q + s * boundaryLapseVariation N V W.1 q
    let X (s : ℝ) (k : Axis) (q : Four) := V k q + s * boundaryShiftVariation h V W.1 k q
    let Ψ := affineScalar φ W.2
    let D := boundaryLegendreDirection c g φ W q
    (∀ i j, HasDerivAt (fun s => tensorLegendreRate c (H s) (L s) (X s) q i j)
      (D.momentum i j) 0) ∧
    HasDerivAt (fun s => scalarLegendreRate (H s) (L s) (X s) (Ψ s) q) D.pi 0 ∧
    ∀ d, HasDerivAt (fun s : ℝ => fieldEq c (g + s • W.1) (φ + s • W.2) q) d 0 →
      HasDerivAt (fun s : ℝ => fieldEq c (admMetric (H s) (L s) (X s)) (Ψ s) q) d 0 := by
  intro g H L X Ψ D
  let U : Set Param := Prod.snd ⁻¹' S
  let A (z : Param) := affineMetric g W.1 z.1 z.2
  let B (z : Param) := admMetric (H z.1) (L z.1) (X z.1) z.2
  have hU : IsOpen U := hS.preimage continuous_snd
  have h0 : (0,q) ∈ U := hq
  have hPull {f : Four → ℝ} (hf : ContDiffOn ℝ ∞ f S) :
      ContDiffOn ℝ ∞ (fun z : Param => f z.2) U :=
    hf.comp contDiff_snd.contDiffOn (fun _ hz => hz)
  obtain ⟨hδN,hδV⟩ := boundaryMultiplierVariations_smooth hS hh hN hV hW hPos
  have hg (i j : Index) : ContDiffOn ℝ ∞ (fun q => g q i j) S :=
    assemble_contDiffOn_entries hh hN hV i j
  have hA (i j : Index) : ContDiffOn ℝ ∞ (fun z => A z i j) U :=
    (hPull (hg i j)).add (contDiff_fst.contDiffOn.mul (hPull (hW i j)))
  have hH (i j : Axis) : ContDiffOn ℝ ∞ (fun z : Param => H z.1 z.2 i j) U :=
    (hPull (hh i j)).add (contDiff_fst.contDiffOn.mul (hPull (hW i.succ j.succ)))
  have hL : ContDiffOn ℝ ∞ (fun z : Param => L z.1 z.2) U :=
    (hPull hN).add (contDiff_fst.contDiffOn.mul (hPull hδN))
  have hX (j : Axis) : ContDiffOn ℝ ∞ (fun z : Param => X z.1 j z.2) U :=
    (hPull (hV j)).add (contDiff_fst.contDiffOn.mul (hPull (hδV j)))
  have hΨ : ContDiffOn ℝ ∞ (fun z : Param => Ψ z.1 z.2) U :=
    (hPull hφ).add (contDiff_fst.contDiffOn.mul (hPull hψ))
  have hHz (z : Param) (hz : z ∈ U) : (H z.1 z.2).IsSymm := by
    have hs := Matrix.isHermitian_iff_isSymm.mp (hPos z.2 hz).1.1
    have ht : (boundarySpatialVariation W.1 z.2).IsSymm := (hSym z.2 hz).submatrix Fin.succ
    change (h z.2 + z.1 • boundarySpatialVariation W.1 z.2)ᵀ = _
    rw [Matrix.transpose_add, Matrix.transpose_smul,hs.eq,ht.eq]
  have hAz (z : Param) (hz : z ∈ U) : (A z).IsSymm := by
    have hs : (g z.2).IsSymm := assemble_symm (h z.2) (N z.2) (fun i => V i z.2)
      (Matrix.isHermitian_iff_isSymm.mp (hPos z.2 hz).1.1)
    change (g z.2 + z.1 • W.1 z.2)ᵀ = _
    rw [Matrix.transpose_add, Matrix.transpose_smul,hs.eq,(hSym z.2 hz).eq]
    rfl
  have hP₀ : (spatialBlock (A (0,q))).PosDef := by
    rw [show A (0,q) = g q from congrFun (affineMetric_zero g W.1) q]
    change (spatialBlock (assemble (h q) (N q) (fun i => V i q))).PosDef
    rw [spatialBlock_assemble]
    exact (hPos q hq).1
  have hN₀ : 0 < blockLapseSq (A (0,q)) := by
    rw [show A (0,q) = g q from congrFun (affineMetric_zero g W.1) q]
    change 0 < blockLapseSq (assemble (h q) (N q) (fun i => V i q))
    rw [blockLapseSq_assemble _ _ _ (hPos q hq).1]
    exact sq_pos_of_pos (hPos q hq).2
  obtain ⟨OA,hOA,hqOA,hUA,hAdmA,_,_,_⟩ := exists_parameterADM_patch hU h0 hA hAz hP₀ hN₀
  have hPosB : ∀ᶠ z : Param in 𝓝 (0,q), (H z.1 z.2).PosDef := by
    have hNearU : ∀ᶠ z : Param in 𝓝 (0,q), z ∈ U := hU.mem_nhds h0
    apply posDef_of_eventually_symmetric
      (fun i j => (hH i j).continuousOn.continuousAt (hU.mem_nhds h0))
      (hNearU.mono hHz)
    simpa only [H,zero_smul,add_zero] using (hPos q hq).1
  have hNpos : ∀ᶠ z : Param in 𝓝 (0,q), 0 < L z.1 z.2 := by
    apply (hL.continuousOn.continuousAt (hU.mem_nhds h0)).eventually
    apply Ioi_mem_nhds
    simpa only [L,zero_mul,add_zero] using (hPos q hq).2
  obtain ⟨O,hInc,hO,hqO⟩ := mem_nhds_iff.mp (hPosB.and (hNpos.and (hOA.mem_nhds hqOA)))
  have hSub : O ⊆ U := fun z hz => hUA (hInc hz).2.2
  have hT (i j : Index) : SameParameterTangent O (fun z => A z i j) (fun z => B z i j) :=
    restoredADMChart_sameTangent (fun _ _ => rfl)
      (fun z hz => ⟨(hPos z (hSub hz)).1,(hPos z (hSub hz)).2.ne',hSym z (hSub hz)⟩)
      (fun i j => (hA i j).mono hSub) (fun i j => (hH i j).mono hSub) (hL.mono hSub)
      (fun i => (hX i).mono hSub) i j
  have hFT : SameParameterTangent O (fun z : Param => Ψ z.1 z.2) (fun z => Ψ z.1 z.2) :=
    SameParameterTangent.refl hO (hΨ.mono hSub)
  have hSigA (z : Param) (hz : z ∈ O) : 0 < (spatialBlock (A z)).det ∧ (A z).det < 0 := by
    obtain ⟨hp,hn,he⟩ := hAdmA z (hInc hz).2.2
    refine ⟨hp.det_pos,?_⟩
    rw [← he, det_assemble _ _ _ (Matrix.isHermitian_iff_isSymm.mp hp.1)]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hn)) hp.det_pos
  have hSigB (z : Param) (hz : z ∈ O) : 0 < (spatialBlock (B z)).det ∧ (B z).det < 0 := by
    have hp := (hInc hz).1
    have hn := (hInc hz).2.1
    refine ⟨by simpa only [B,admMetric,spatialBlock_assemble] using hp.det_pos,?_⟩
    change (assemble (H z.1 z.2) (L z.1 z.2) (fun i => X z.1 i z.2)).det < 0
    rw [det_assemble _ _ _ (Matrix.isHermitian_iff_isSymm.mp hp.1)]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hn)) hp.det_pos
  have hM := SameParameterTangent.momenta (c := c) hO hT hFT hSigA hSigB
  have hNear : ∀ᶠ s : ℝ in 𝓝 0, (s,q) ∈ O :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually (hO.mem_nhds hqO)
  have hGeomA : ∀ᶠ s : ℝ in 𝓝 0,
      boundaryGeometricMomentum c (affineMetric g W.1 s) q = densitized c (affineMetric g W.1 s) q := by
    filter_upwards [hNear] with s hs
    exact boundaryGeometricMomentum_eq_densitized c _ q (hAz (s,q) (hSub hs))
      (hAdmA (s,q) (hInc hs).2.2).1 (hSigA (s,q) hs).2
  have hGeomB : ∀ᶠ s : ℝ in 𝓝 0,
      tensorLegendreRate c (H s) (L s) (X s) q = densitized c (admMetric (H s) (L s) (X s)) q := by
    filter_upwards [hNear] with s hs
    have hGerm : ∀ᶠ p in 𝓝 q, (H s p).PosDef ∧ 0 < L s p :=
      ((continuous_const.prodMk continuous_id).continuousAt.eventually (hO.mem_nhds hs)).mono
        fun p hp => ⟨(hInc hp).1,(hInc hp).2.1⟩
    have hB : (B (s,q)).IsSymm := assemble_symm _ _ _ (hHz (s,q) (hSub hs))
    exact (boundaryGeometricMomentum_assemble hGerm c).symm.trans
      (boundaryGeometricMomentum_eq_densitized c _ _ hB
        (by simpa only [B,admMetric,spatialBlock_assemble] using (hInc hs).1)
        (hSigB (s,q) hs).2)
  have hScalarB : ∀ᶠ s : ℝ in 𝓝 0,
      scalarLegendreRate (H s) (L s) (X s) (Ψ s) q = scalarPi (admMetric (H s) (L s) (X s),Ψ s) q := by
    filter_upwards [hNear] with s hs
    unfold scalarLegendreRate scalarPi
    rw [show lapseOf (admMetric (H s) (L s) (X s) q) = L s q from
      Canonical.Energy.lapseOf_assemble _ _ _ (hInc hs).1 (hInc hs).2.1]
    simp only [admMetric,spatialBlock_assemble]
    congr 1
    rw [normalD]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by
      rw [Canonical.Energy.shiftOf_assemble _ _ _ (hInc hs).1]
  refine ⟨fun i j => ?_, ?_,fun d hd => ?_⟩
  · obtain ⟨a,ha,hb⟩ := (hM.1 i j).rate q hqO
    have ha' := ha.congr_of_eventuallyEq (hGeomA.mono fun s hs => congrArg (fun M : Mat3 => M i j) hs)
    have hD : D.momentum i j = a := ha'.deriv
    rw [hD]
    exact hb.congr_of_eventuallyEq (hGeomB.mono fun s hs => congrArg (fun M : Mat3 => M i j) hs)
  · obtain ⟨a,ha,hb⟩ := hM.2.rate q hqO
    have hD : D.pi = a := ha.deriv
    rw [hD]
    exact hb.congr_of_eventuallyEq hScalarB
  · exact hasDerivAt_Euler_of_gauge_parameter_agreement hO hT hFT
      (fun z hz => (hSigA z hz).2.ne) (fun z hz => (hSigB z hz).2.ne) hqO hd

end QG.Scalar.Fields
