import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterLowChart

/-! A signed low-mode chart covering a compact box of nonzero pivots. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedMaster_dipolePivot_det from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterDipolePivot

set_option autoImplicit false

/-- A compact box of nonzero scalar and dipole reads is contained in a signed low chart. -/
theorem stationLowBox {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {τ b : ℝ} {z : Label}
    (P : SeedDiamondRawInputs e z τ b)
    {K : Set ℝ} {R : ℝ} (hK : IsCompact K) (h₀ : 0 ∈ K) (hR : P.rim ≤ R)
    {O : Set QuotientPoint} (ho : IsOpen O) (hsub : O ⊆ P.U ×ˢ P.S)
    {W : QuotientPoint → ℝ} (hw : ContDiffOn ℝ ∞ W O)
    (he : ∀ p ∈ O, 0 < p.2 → seedMasterDipolePivot P p = p.2^5 * W p)
    (hgood : ∀ p ∈ K ×ˢ Icc 0 R, p ∈ O ∧ W p ≠ 0 ∧
      radialSliceDeriv P.fields.φ p ≠ 0 ∧ angularSliceDeriv P.fields.φ p ≠ 0) :
    ∃ L : SeedMasterLowChart P, K ×ˢ Icc 0 R ⊆ L.U ×ˢ L.I := by
  let F := radialSliceDeriv P.fields.φ
  let A := angularSliceDeriv P.fields.φ
  let N := O ∩ {p | W p ≠ 0 ∧ F p ≠ 0 ∧ A p ≠ 0}
  obtain ⟨hA, hF⟩ := seedUpper_sliceSmooth (P.open_u.prod P.open_s) P.fields.smooth.2.2
  have hN : IsOpen N := by
    refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
    have hNear := ho.mem_nhds hp.1
    have hRead {f : QuotientPoint → ℝ} (hf : ContDiffOn ℝ ∞ f O) (hn : f p ≠ 0) :
        {q | f q ≠ 0} ∈ 𝓝 p :=
      (hf.continuousOn.continuousAt hNear).tendsto (isClosed_singleton.isOpen_compl.mem_nhds hn)
    exact inter_mem hNear
      (inter_mem (hRead hw hp.2.1) (inter_mem (hRead (hF.mono hsub) hp.2.2.1)
        (hRead (hA.mono hsub) hp.2.2.2)))
  have hCore : K ×ˢ Icc 0 R ⊆ N := fun p hp => hgood p hp
  obtain ⟨U, S, hU, hS, hKU, hRS, hTube⟩ := generalized_tube_lemma hK isCompact_Icc hN hCore
  obtain ⟨l, hl, r, hr, hI⟩ := seedUpper_signedInterval hS (P.rim_pos.trans_le hR) hRS
  have hArc : Icc 0 R ⊆ Ioo l r := fun _ hp => ⟨hl.trans_le hp.1, hp.2.trans_lt hr⟩
  have hBox : U ×ˢ Ioo l r ⊆ N := (prod_mono Subset.rfl hI).trans hTube
  have hBoxO : U ×ˢ Ioo l r ⊆ O := fun _ hp => (hBox hp).1
  refine ⟨{
    U := U
    I := Ioo l r
    open_u := hU
    open_i := isOpen_Ioo
    convex_i := convex_Ioo l r
    zero_u := hKU h₀
    arc := (Icc_subset_Icc_right hR).trans hArc
    sub := hBoxO.trans hsub
    W₀ := W
    smooth := hw.mono hBoxO
    point := ?_ }, prod_mono hKU hArc⟩
  intro p hp
  obtain ⟨hpO, hW, hrφ, huφ⟩ := hBox hp
  refine ⟨hW, hrφ, huφ, fun hpPos => ?_⟩
  have hPivot := he p hpO hpPos
  have hDet := (seedMaster_dipolePivot_det P p).trans (congrArg (fun w => w^2) hPivot)
  refine ⟨hPivot, hDet, ?_⟩
  rw [hDet]
  exact (pow_ne_zero 2 (mul_ne_zero (pow_ne_zero 5 hpPos.ne') hW)).isUnit

end QG.Scalar.Measurements.Stations
