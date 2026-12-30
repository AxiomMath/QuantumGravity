import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestPhysicalLogGroupLink
import Mathlib.Analysis.Normed.Operator.Banach

/-! Exact finite occupation cuts of the closed physical graph-core
operator at every future total. -/

noncomputable section
open Set
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Recognition Spectral

open private cut cut_inner from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationEvolution
open private fixedTotalOccupationCoreElement_cut cut_as_fixedTotalOccupationCut
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalWeightedEvolution

variable {P : Four} {hP : P ∈ futureCone}
local notation "H" => fixedTotalOccupationSumHilbert P hP
local notation "Fibre" => FixedTotalOccupationSum P hP
local notation "Core" => fixedTotalFiniteOccupations P hP

set_option maxHeartbeats 1500000 in
/-- Compress the closed graph operator between the very same finite
occupation cuts used by the Wick formula. -/
theorem exists_fixedTotalWickCut_of_spectrum (M : BlockLaw) (S : Spectrum H)
    (hD : Core ≤ S.operator.domain)
    (hEntry : ∀ u v : Core, ⟪v.val, S.operator ⟨u.val,hD u.property⟩⟫_ℂ =
      fixedTotalOccupationCoreElement M u v) :
    ∃ T : ℕ → Op H, ∀ N (u v : Fibre),
      ⟪v,T N u⟫_ℂ = fixedTotalLiftElement M P N (fixedTotalOccupationSumWave u)
        (fixedTotalOccupationSumWave v) := by
  have hN (N : ℕ) : ∃ T : Op H, ∀ u v : Fibre,
      ⟪v,T u⟫_ℂ = fixedTotalLiftElement M P N (fixedTotalOccupationSumWave u)
        (fixedTotalOccupationSumWave v) := by
    let C : Fibre →L[ℂ] Fibre := fixedTotalOccupationCut N
    let I : Core →ₗ[ℂ] S.operator.domain :=
      LinearMap.codRestrict S.operator.domain (fixedTotalFiniteOccupations P hP).subtype
        (fun u => hD u.property)
    let L : Fibre →ₗ[ℂ] Fibre := S.operator.toFun.comp (I.comp (cut N))
    have hGraph : IsClosed (L.graph : Set (Fibre × Fibre)) := by
      let f (p : Fibre × Fibre) : Fibre × Fibre := (C p.1, p.2)
      have hf : Continuous f := (C.continuous.comp continuous_fst).prodMk continuous_snd
      have hclosed : IsClosed (S.operator.graph : Set (Fibre × Fibre)) :=
        (S.real id measurable_id).isClosed
      rw [show (L.graph : Set (Fibre × Fibre)) = f ⁻¹' (S.operator.graph : Set (Fibre × Fibre)) by
        ext ⟨u,v⟩
        change (u,v) ∈ L.graph ↔ (u,v) ∈ f ⁻¹' (S.operator.graph : Set _)
        rw [LinearMap.mem_graph_iff, mem_preimage]
        have hCut : C u = (cut N u : Fibre) := (cut_as_fixedTotalOccupationCut N u).symm
        rw [show f (u,v) = ((cut N u : Fibre), v) by exact Prod.ext hCut rfl]
        change v = L u ↔ ((cut N u : Fibre), v) ∈ S.operator.graph
        rw [LinearPMap.mem_graph_iff]
        constructor
        · intro h
          exact ⟨I (cut N u),rfl,h.symm⟩
        · rintro ⟨z,hz,hv⟩
          have he : z = I (cut N u) := Subtype.ext hz
          exact (he ▸ hv).symm]
      exact hclosed.preimage hf
    refine ⟨C.comp (ContinuousLinearMap.ofIsClosedGraph hGraph),?_⟩
    intro u v
    change ⟪v,C (L u)⟫_ℂ = _
    calc
      _ = ⟪(cut N v : Fibre), L u⟫_ℂ := by
        rw [← cut_as_fixedTotalOccupationCut N]
        exact (cut_inner N v (L u)).symm
      _ = fixedTotalOccupationCoreElement M (cut N u) (cut N v) := hEntry _ _
      _ = _ := fixedTotalOccupationCoreElement_cut M N u v
  choose T hT using hN
  exact ⟨T,hT⟩

end QG.Scalar.Scattering
