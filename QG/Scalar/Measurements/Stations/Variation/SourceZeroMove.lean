import QG.Scalar.Measurements.NullFaces.Flux.SourceZeroPair
import QG.Scalar.Measurements.Stations.Optics.SourceGreenSupport
import QG.Scalar.Fields.Peierls.WaitGaugeEulerCovariance
import QG.Scalar.Fields.Peierls.WaitGaugeBoundaryJets

/-! Compact extension of a moved Green variation. Only the move
on the open diamond enters the equation for the extension. -/

noncomputable section
open Set Filter QG.ScalarModel
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open Canonical.Null Fields QG.Scalar.Laboratory QG.Scalar.Geometry
open ScalarModel.Null (movePoints)
open private lie_entry_smooth from QG.Scalar.Fields.Peierls.WaitGaugeEulerCovariance
open private lie_isSymm from QG.Scalar.Fields.Peierls.WaitGaugeBoundaryJets
open private wardBackground_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardMatchedReads
open private original_symm from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private fieldEq_germ from QG.Scalar.Integration.Charts.Proper

set_option autoImplicit false
set_option maxHeartbeats 1400000

private theorem station_zero_extension {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set Four} (ho : IsOpen U) (hc : IsCompact (closure U))
    {f : Four → E} (hf : ContDiffOn ℝ ∞ f U)
    (hz : ∀ p ∈ frontier U, ∀ᶠ q in 𝓝 p, q ∈ U → f q = 0) :
    HasCompactSupport (U.indicator f) ∧ ContDiff ℝ ∞ (U.indicator f) ∧
      tsupport (U.indicator f) ⊆ U := by
  have hout (p : Four) (hp : p ∉ U) : U.indicator f =ᶠ[𝓝 p] 0 := by
    by_cases h : p ∈ closure U
    · have hfr : p ∈ frontier U := by rw [ho.frontier_eq]; exact ⟨h,hp⟩
      filter_upwards [hz p hfr] with q hq
      by_cases hmem : q ∈ U
      · exact (indicator_of_mem hmem f).trans (hq hmem)
      · exact indicator_of_notMem hmem f
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with q hq
      exact indicator_of_notMem (fun h' => hq (subset_closure h')) f
  have hsub : tsupport (U.indicator f) ⊆ U := by
    intro p hp
    exact by_contra fun h => (notMem_tsupport_iff_eventuallyEq.mpr (hout p h)) hp
  refine ⟨hc.of_isClosed_subset (isClosed_tsupport _) (hsub.trans subset_closure),
    contDiff_iff_contDiffAt.mpr ?_,hsub⟩
  intro p
  by_cases hp : p ∈ U
  · apply (hf.contDiffAt (ho.mem_nhds hp)).congr_of_eventuallyEq
    exact mem_of_superset (ho.mem_nhds hp) fun q hq => indicator_of_mem hq f
  · exact contDiffAt_const.congr_of_eventuallyEq (hout p hp)

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {z : Label} {b : ℝ} {D : Diamond e b z} {J R : Source}

/-- A gauge move of a Green solution that vanishes in the inner
germs of the frontier gives a literal compact Euler preimage. -/
theorem station_sourceZero_of_move (hc : IsCompact (closure D.domain))
    (hR : Green c D.g D.field D.slab J R true)
    {X : Four → Four} (hX : ContDiffOn ℝ ∞ X D.domain)
    (hfront : let v := movePoints D.g D.field R X
      ∀ p ∈ frontier D.domain, ∀ᶠ q in 𝓝 p, q ∈ D.domain → v.1 q = 0 ∧ v.2 q = 0) :
    sourceZero D J := by
  let v := movePoints D.g D.field R X
  let w : Source := (D.domain.indicator v.1, D.domain.indicator v.2)
  have ho := stationCone_open D
  have hsub : D.domain ⊆ Prod.fst ⁻¹' D.slab :=
    fun _ hp => D.regular.2.1 (stationPrior_domain_dates D (subset_closure hp))
  have hg (i j : Index) := (wardBackground_smooth D i j).mono hsub
  have hφ := (station_scalar_smooth D).mono hsub
  have hm : ContDiffOn ℝ ∞ R.1 D.domain :=
    contDiffOn_infty.mpr fun n => (hR.1 n).1.mono hsub
  have hs : ContDiffOn ℝ ∞ R.2 D.domain :=
    contDiffOn_infty.mpr fun n => (hR.1 n).2.mono hsub
  have hM (i j : Index) : ContDiffOn ℝ ∞ (fun p => R.1 p i j) D.domain :=
    fun p hp => (ADM.contDiffAt_metric_iff.mp
      (hm.contDiffAt (ho.mem_nhds hp)) i j).contDiffWithinAt
  have hv : ContDiffOn ℝ ∞ v.1 D.domain := by
    intro p hp
    apply ContDiffAt.contDiffWithinAt
    apply ADM.contDiffAt_metric_iff.mpr
    exact fun i j => ((hM i j).add (lie_entry_smooth ho hg hX i j)).contDiffAt (ho.mem_nhds hp)
  have hu : ContDiffOn ℝ ∞ v.2 D.domain :=
    hs.add ((hφ.fderiv_of_isOpen ho (by simp)).clm_apply hX)
  obtain ⟨hc₁,hd₁,hl₁⟩ := station_zero_extension ho hc hv fun p hp =>
    (hfront p hp).mono fun q hq h => (hq h).1
  obtain ⟨hc₂,hd₂,hl₂⟩ := station_zero_extension ho hc hu fun p hp =>
    (hfront p hp).mono fun q hq h => (hq h).2
  have hgSymm (p : Four) (hp : p ∈ D.domain) : (D.g p).IsSymm :=
    original_symm (D := D) p (hsub hp)
  refine ⟨w,⟨hc₁,contDiff_infty.mp hd₁,?_⟩,hc₂,contDiff_infty.mp hd₂,
    union_subset hl₁ hl₂,?_⟩
  · intro p
    change (D.domain.indicator v.1 p).IsSymm
    by_cases hp : p ∈ D.domain
    · rw [indicator_of_mem hp]
      exact (hR.2 p (hsub hp)).1.add
        (lie_isSymm (mem_of_superset (ho.mem_nhds hp) hgSymm))
    · rw [indicator_of_notMem hp]
      exact Matrix.isSymm_zero
  · intro p hp
    have hV := openMetric_movePoints_Euler (V := R) ho hg hφ hM hs hX hgSymm
      (fun q hq => (hR.2 q (hsub hq)).1)
      (fun q hq => isUnit_iff_ne_zero.mpr (station_metric_det D q (hsub hq)).ne)
      (fun q hq => facePast_originalFieldEq (D := D) (hsub hq)) hp (hR.2 p (hsub hp)).2.1
    have h₁ : w.1 =ᶠ[𝓝 p] v.1 :=
      mem_of_superset (ho.mem_nhds hp) fun q hq => indicator_of_mem hq _
    have h₂ : w.2 =ᶠ[𝓝 p] v.2 :=
      mem_of_superset (ho.mem_nhds hp) fun q hq => indicator_of_mem hq _
    apply hV.congr_of_eventuallyEq
    exact Eventually.of_forall fun s => fieldEq_germ c (EventuallyEq.rfl.add (h₁.const_smul s))
      (EventuallyEq.rfl.add (h₂.const_smul s))

end QG.Scalar.Measurements.Stations
