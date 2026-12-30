import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAnnularCutoff
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAnnularSum

/-! Preserve the local master equation and graph data under the annular cutoff. -/

noncomputable section

open Filter Set QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem seedMasterAnnularPiece_slices_congr {S T : QuotientPoint → E} {p : QuotientPoint}
    (h : S =ᶠ[𝓝 p] T) :
    radialSliceDeriv S p = radialSliceDeriv T p ∧ angularSliceDeriv S p = angularSliceDeriv T p := by
  have hr : Tendsto (fun r : ℝ => (p.1,r)) (𝓝 p.2) (𝓝 p) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hu : Tendsto (fun u : ℝ => (u,p.2)) (𝓝 p.1) (𝓝 p) :=
    (continuous_id.prodMk continuous_const).continuousAt
  exact ⟨(h.comp_tendsto hr).deriv_eq,(h.comp_tendsto hu).deriv_eq⟩

private theorem seedMasterAnnularPiece_system_congr (d : QuotientPoint → ℝ)
    (A Z : QuotientPoint → E →L[ℝ] E) {S T : QuotientPoint → E} {p : QuotientPoint}
    (h : S =ᶠ[𝓝 p] T) : seedMasterSystem d A Z S p ↔ seedMasterSystem d A Z T p := by
  have hr : radialSliceDeriv S =ᶠ[𝓝 p] radialSliceDeriv T :=
    h.eventuallyEq_nhds.mono fun _ hq => (seedMasterAnnularPiece_slices_congr hq).1
  have hu : angularSliceDeriv S =ᶠ[𝓝 p] angularSliceDeriv T :=
    h.eventuallyEq_nhds.mono fun _ hq => (seedMasterAnnularPiece_slices_congr hq).2
  have hFlux : (fun q => d q • radialSliceDeriv S q) =ᶠ[𝓝 p] fun q => d q • radialSliceDeriv T q :=
    hr.mono fun q hq => congrArg (fun u => d q • u) hq
  unfold seedMasterSystem
  rw [(seedMasterAnnularPiece_slices_congr hu).1,(seedMasterAnnularPiece_slices_congr hFlux).1,
    hr.eq_of_nhds,h.eq_of_nhds]

private theorem seedMasterAnnularPiece_zero_slices (p : QuotientPoint) :
    radialSliceDeriv (0 : QuotientPoint → E) p = 0 ∧ angularSliceDeriv (0 : QuotientPoint → E) p = 0 :=
  ⟨deriv_const p.2 (0 : E),deriv_const p.1 (0 : E)⟩

private theorem seedMasterAnnularPiece_system_zero (d : QuotientPoint → ℝ)
    (A Z : QuotientPoint → E →L[ℝ] E) (p : QuotientPoint) : seedMasterSystem d A Z 0 p := by
  have hu : angularSliceDeriv (0 : QuotientPoint → E) = 0 :=
    funext fun q => (seedMasterAnnularPiece_zero_slices q).2
  have hFlux : (fun q => d q • radialSliceDeriv (0 : QuotientPoint → E) q) = 0 :=
    funext fun q => by simp only [(seedMasterAnnularPiece_zero_slices q).1,smul_zero,Pi.zero_apply]
  rw [seedMasterSystem,hu,hFlux]
  simp only [(seedMasterAnnularPiece_zero_slices p).1,Pi.zero_apply,map_zero,add_zero,smul_zero]

/-- A local solution on a graph patch gives a globally smooth compactly
supported piece satisfying the system near every graph point and carrying
the prescribed graph data. -/
theorem seedMasterAnnularPiece [CompleteSpace E]
    {d : QuotientPoint → ℝ} {A Z : QuotientPoint → E →L[ℝ] E}
    {γ : ℝ → QuotientPoint} (hγ : Continuous γ)
    {G : Set QuotientPoint} (hG : IsOpen G) {f : ℝ → E} (hf : HasCompactSupport f)
    (hMaps : MapsTo γ (tsupport f) G) {T : QuotientPoint → E} (hT : ContDiffOn ℝ ∞ T G)
    (hfSmooth : ContDiff ℝ ∞ f) (hEq : ∀ p ∈ G, seedMasterSystem d A Z T p)
    (hData : ∀ r : ℝ, γ r ∈ G →
      T (γ r) = f r ∧ radialSliceDeriv T (γ r) = deriv f r ∧ angularSliceDeriv T (γ r) = 0 ∧
        (f =ᶠ[𝓝 r] 0 → T =ᶠ[𝓝 (γ r)] 0)) :
    ∃ S : QuotientPoint → E, ContDiff ℝ ∞ S ∧ HasCompactSupport S ∧ tsupport S ⊆ G ∧
      (∀ r : ℝ, ∀ᶠ p in 𝓝 (γ r), seedMasterSystem d A Z S p) ∧
      ∀ r : ℝ, S (γ r) = f r ∧ radialSliceDeriv S (γ r) = deriv f r ∧ angularSliceDeriv S (γ r) = 0 ∧
        (f =ᶠ[𝓝 r] 0 → S =ᶠ[𝓝 (γ r)] 0) := by
  obtain ⟨S,hSmooth,hCompact,hSupp,hGerm⟩ :=
    seedMasterAnnularCutoff hγ hG hf hMaps hT (fun r hr => (hData r hr).2.2.2)
  refine ⟨S,hSmooth,hCompact,hSupp,?_,?_⟩
  · intro r
    by_cases hr : γ r ∈ G
    · filter_upwards [((hGerm r).1 hr).eventuallyEq_nhds,hG.eventually_mem hr] with p hp hpG
      exact (seedMasterAnnularPiece_system_congr d A Z hp).mpr (hEq p hpG)
    · exact ((hGerm r).2.1 hr).eventuallyEq_nhds.mono fun p hp =>
        (seedMasterAnnularPiece_system_congr d A Z hp).mpr (seedMasterAnnularPiece_system_zero d A Z p)
  · intro r
    by_cases hr : γ r ∈ G
    · have hST := (hGerm r).1 hr
      obtain ⟨hR,hU⟩ := seedMasterAnnularPiece_slices_congr hST
      obtain ⟨hVal,hRad,hAng,_⟩ := hData r hr
      exact ⟨hST.eq_of_nhds.trans hVal,hR.trans hRad,hU.trans hAng,(hGerm r).2.2⟩
    · have hfZero : f =ᶠ[𝓝 r] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp fun h => hr (hMaps h)
      have hd := (hfSmooth.differentiable (by simp) r).hasDerivAt
      have hdf : deriv f r = 0 :=
        (hd.congr_of_eventuallyEq hfZero.symm).unique (hasDerivAt_const r (0 : E))
      have hS := (hGerm r).2.1 hr
      obtain ⟨hR,hU⟩ := seedMasterAnnularPiece_slices_congr hS
      obtain ⟨hR₀,hU₀⟩ := seedMasterAnnularPiece_zero_slices (E := E) (γ r)
      exact ⟨hS.eq_of_nhds.trans hfZero.eq_of_nhds.symm,(hR.trans hR₀).trans hdf.symm,
        hU.trans hU₀,(hGerm r).2.2⟩

end QG.Scalar.Laboratory
