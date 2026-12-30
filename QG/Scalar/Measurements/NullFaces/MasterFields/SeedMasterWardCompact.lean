import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWardSidesOpen
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Cartesian localization of the metric and scalar germs on an open tilted graph. -/

noncomputable section

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem compactGraph_cutoff {G C : Set Four} (hG : IsOpen G)
    (hC : IsCompact C) (hCG : C ⊆ G) :
    ∃ β : Four → ℝ, ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧ tsupport β ⊆ G ∧
      ∀ p ∈ C, β =ᶠ[𝓝 p] fun _ => 1 := by
  obtain ⟨L,hL,hCL,hLG⟩ := exists_compact_between hC hG hCG
  obtain ⟨L',hL',hLL',hL'G⟩ := exists_compact_between hL hG hLG
  obtain ⟨β,hβ,_,hβSupp,hβOne⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) isOpen_interior hL.isClosed hLL'
  have hβL' : tsupport β ⊆ L' := by
    change closure (Function.support β) ⊆ L'
    rw [hβSupp]
    exact closure_minimal interior_subset hL'.isClosed
  refine ⟨β,hβ,hL'.of_isClosed_subset (isClosed_tsupport β) hβL',hβL'.trans hL'G,?_⟩
  intro p hp
  exact (isOpen_interior.eventually_mem (hCL hp)).mono fun q hq =>
    (hβOne q).mp (interior_subset hq)

/-- One Cartesian cutoff preserves the full metric and scalar germs along the
open tilted graph, including the zero germs off the compact radial carrier. -/
theorem seedMaster_wardCompact (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) {s : ℝ} (_hs : 0 < s)
    {O : Set QuotientPoint} (hO : IsOpen O) (hPatch : O ⊆ (P.realize hχ hz).patch)
    (hGraph : ∀ r ∈ Ioo 0 P.rim, (s * (P.rim - r),r) ∈ O)
    {K : Set ℝ} (hK : IsCompact K) (hKSub : K ⊆ Ioo 0 P.rim) (W : Source)
    (hReg : ∀ r ∈ Ioo 0 P.rim, ∀ n : Space3, ‖n‖ = 1 →
      let y := radialMap P.q (s * (P.rim - r),r) n
      (∀ᶠ q in 𝓝 y, ContDiffAt ℝ ∞ W.1 q ∧ ContDiffAt ℝ ∞ W.2 q ∧ (W.1 q).IsSymm) ∧
        (r ∉ K → W.1 =ᶠ[𝓝 y] 0 ∧ W.2 =ᶠ[𝓝 y] 0)) :
    ∃ v : Source, MetricSource v.1 ∧ HasCompactSupport v.2 ∧
      (∀ n : ℕ, ContDiff ℝ n v.2) ∧ locus v ⊆ seedMasterRayImage P O ∧
      ∀ r ∈ Ioo 0 P.rim, ∀ n : Space3, ‖n‖ = 1 →
        let y := radialMap P.q (s * (P.rim - r),r) n
        v.1 =ᶠ[𝓝 y] W.1 ∧ v.2 =ᶠ[𝓝 y] W.2 := by
  let γ (r : ℝ) : QuotientPoint := (s * (P.rim - r),r)
  let Γ (p : ℝ × Space3) : Four := radialMap P.q (γ p.1) p.2
  let H := K ×ˢ sphere (0 : Space3) 1
  let C := Γ '' H
  let L : Set Four := {q | ContDiffAt ℝ ∞ W.1 q ∧ ContDiffAt ℝ ∞ W.2 q ∧ (W.1 q).IsSymm}
  let G := _root_.interior L ∩ seedMasterRayImage P O
  have hG : IsOpen G := isOpen_interior.inter (seedMasterRayImage_open P hχ hz hO hPatch)
  have hγ : Continuous γ := (continuous_const.mul (continuous_const.sub continuous_id)).prodMk
    continuous_id
  have hγChart : MapsTo (fun p : ℝ × Space3 => γ p.1) H (P.U ×ˢ P.S) := by
    intro p hp
    have ha : γ p.1 ∈ P.U ×ˢ (P.S ∩ Ioi 0) := hPatch (hGraph p.1 (hKSub hp.1))
    exact ⟨ha.1,ha.2.1⟩
  have hQA : ContinuousOn (fun p : ℝ × Space3 => P.q (γ p.1)) H :=
    P.smooth.continuousOn.comp (hγ.comp continuous_fst).continuousOn hγChart
  have hΓ : ContinuousOn Γ H :=
    hQA.fst.prodMk (hQA.snd.smul continuous_snd.continuousOn)
  have hC : IsCompact C := (hK.prod (isCompact_sphere _ _)).image_of_continuousOn hΓ
  have hCG : C ⊆ G := by
    rintro _ ⟨⟨r,n⟩,hrn,rfl⟩
    have hr := hKSub hrn.1
    have hn : ‖n‖ = 1 := mem_sphere_zero_iff_norm.mp hrn.2
    exact ⟨mem_interior_iff_mem_nhds.mpr (hReg r hr n hn).1,
      ⟨γ r,hGraph r hr,n,hn,rfl⟩⟩
  obtain ⟨β,hβ,hβC,hβG,hβOne⟩ := compactGraph_cutoff hG hC hCG
  let v : Source := (fun q => β q • W.1 q, fun q => β q • W.2 q)
  have hSuppM : tsupport v.1 ⊆ tsupport β := tsupport_smul_subset_left β W.1
  have hSuppS : tsupport v.2 ⊆ tsupport β := tsupport_smul_subset_left β W.2
  have hOff (q : Four) (hq : q ∉ G) : v.1 =ᶠ[𝓝 q] 0 ∧ v.2 =ᶠ[𝓝 q] 0 :=
    ⟨notMem_tsupport_iff_eventuallyEq.mp (fun h => hq (hβG (hSuppM h))),
      notMem_tsupport_iff_eventuallyEq.mp (fun h => hq (hβG (hSuppS h)))⟩
  have hSmoothM : ContDiff ℝ ∞ v.1 := by
    refine contDiff_iff_contDiffAt.mpr fun q => ?_
    by_cases hq : q ∈ G
    · have h : q ∈ L := interior_subset hq.1
      exact hβ.contDiffAt.smul h.1
    · exact contDiffAt_const.congr_of_eventuallyEq (hOff q hq).1
  have hSmoothS : ContDiff ℝ ∞ v.2 := by
    refine contDiff_iff_contDiffAt.mpr fun q => ?_
    by_cases hq : q ∈ G
    · have h : q ∈ L := interior_subset hq.1
      exact hβ.contDiffAt.smul h.2.1
    · exact contDiffAt_const.congr_of_eventuallyEq (hOff q hq).2
  have hSymm (q : Four) : (v.1 q).IsSymm := by
    by_cases hq : q ∈ G
    · have h : q ∈ L := interior_subset hq.1
      exact h.2.2.smul _
    · rw [(hOff q hq).1.eq_of_nhds]
      exact Matrix.isSymm_zero
  refine ⟨v,⟨hβC.of_isClosed_subset (isClosed_tsupport _) hSuppM,
    fun n => hSmoothM.of_le (by simp),hSymm⟩,
    hβC.of_isClosed_subset (isClosed_tsupport _) hSuppS,
    fun n => hSmoothS.of_le (by simp), ?_,?_⟩
  · exact (union_subset hSuppM hSuppS).trans (hβG.trans inter_subset_right)
  · intro r hr n hn
    by_cases h : r ∈ K
    · have hPoint : Γ (r,n) ∈ C := ⟨(r,n),⟨h,mem_sphere_zero_iff_norm.mpr hn⟩,rfl⟩
      have hOne := hβOne (Γ (r,n)) hPoint
      exact ⟨hOne.mono (fun q hq => by change β q • W.1 q = _; rw [hq,one_smul]),
        hOne.mono (fun q hq => by change β q • W.2 q = _; rw [hq,one_smul])⟩
    · obtain ⟨hM,hS⟩ := (hReg r hr n hn).2 h
      exact ⟨hM.mono (fun q hq => by change β q • W.1 q = _; simp only [hq, Pi.zero_apply, smul_zero]),
        hS.mono (fun q hq => by change β q • W.2 q = _; simp only [hq, Pi.zero_apply, smul_zero])⟩

end QG.Scalar.Measurements.Stations
