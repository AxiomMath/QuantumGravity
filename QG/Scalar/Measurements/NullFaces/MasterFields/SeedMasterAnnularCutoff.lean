import QG.ScalarModel.NullFace
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Extend a local annular field while preserving all graph germs in its patch. -/

noncomputable section

open Filter Set QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

set_option autoImplicit false

/-- Localize a field to compact support in its open patch. Along the graph its
germs agree with the original field inside the patch and vanish outside it. -/
theorem seedMasterAnnularCutoff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {γ : ℝ → QuotientPoint} (hγ : Continuous γ)
    {G : Set QuotientPoint} (hG : IsOpen G) {f : ℝ → E} (hf : HasCompactSupport f)
    (hMaps : MapsTo γ (tsupport f) G) {T : QuotientPoint → E} (hT : ContDiffOn ℝ ∞ T G)
    (hZero : ∀ r : ℝ, γ r ∈ G → f =ᶠ[𝓝 r] 0 → T =ᶠ[𝓝 (γ r)] 0) :
    ∃ S : QuotientPoint → E, ContDiff ℝ ∞ S ∧ HasCompactSupport S ∧ tsupport S ⊆ G ∧
      ∀ r : ℝ, (γ r ∈ G → S =ᶠ[𝓝 (γ r)] T) ∧
        (γ r ∉ G → S =ᶠ[𝓝 (γ r)] 0) ∧ (f =ᶠ[𝓝 r] 0 → S =ᶠ[𝓝 (γ r)] 0) := by
  let K := γ '' tsupport f
  have hK : IsCompact K := (show IsCompact (tsupport f) from hf).image hγ
  have hKG : K ⊆ G := by
    rintro _ ⟨r,hr,rfl⟩
    exact hMaps hr
  obtain ⟨L,hL,hKL,hLG⟩ := exists_compact_between hK hG hKG
  obtain ⟨L',hL',hLL',hL'G⟩ := exists_compact_between hL hG hLG
  obtain ⟨b,hb,_,hbSupp,hbOne⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) isOpen_interior hL.isClosed hLL'
  have hbL' : tsupport b ⊆ L' := by
    change closure (Function.support b) ⊆ L'
    rw [hbSupp]
    exact closure_minimal interior_subset hL'.isClosed
  let S (p : QuotientPoint) := b p • T p
  have hSL' : tsupport S ⊆ L' := (tsupport_smul_subset_left b T).trans hbL'
  have hSG : tsupport S ⊆ G := hSL'.trans hL'G
  have hOff (p : QuotientPoint) (hp : p ∉ G) : S =ᶠ[𝓝 p] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp fun h => hp (hSG h)
  have hSTzero {p : QuotientPoint} (h : T =ᶠ[𝓝 p] 0) : S =ᶠ[𝓝 p] 0 :=
    h.mono fun q hq => by
      change T q = 0 at hq
      simp only [S,hq,smul_zero,Pi.zero_apply]
  have hSmooth : ContDiff ℝ ∞ S := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p ∈ G
    · exact hb.contDiffAt.smul (hT.contDiffAt (hG.mem_nhds hp))
    · exact (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq (hOff p hp)
  refine ⟨S,hSmooth,hL'.of_isClosed_subset (isClosed_tsupport S) hSL',hSG,?_⟩
  intro r
  refine ⟨?_,hOff (γ r),?_⟩
  · intro hrG
    by_cases hr : r ∈ tsupport f
    · have hrL : γ r ∈ interior L := hKL ⟨r,hr,rfl⟩
      exact (isOpen_interior.eventually_mem hrL).mono fun p hp => by
        change b p • T p = T p
        rw [(hbOne p).mp (interior_subset hp),one_smul]
    · have hTzero := hZero r hrG (notMem_tsupport_iff_eventuallyEq.mp hr)
      exact (hSTzero hTzero).trans hTzero.symm
  · intro hr
    by_cases hrG : γ r ∈ G
    · exact hSTzero (hZero r hrG hr)
    · exact hOff (γ r) hrG

end QG.Scalar.Laboratory
