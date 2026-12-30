import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexPlateauCut

/-! A finite disjoint physical shell partition with the original dyadic modes. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel

/-- One dyadic ring and one cell of its fixed transverse subdivision. -/
abbrev WickVertexShellCell (N : ℕ) := ℤ × {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N}

def WickVertexShellCell.region {N : ℕ} (v : WickVertexShellCell N) : Set Space3 :=
  wickVertexHalfOpenCube ((2 : ℝ)^v.1 * (1 / (N : ℝ))) v.2.val

def wickVertexPhysicalShell (s ℓ : ℝ) : Set Space3 :=
  {k | ‖k‖ ∈ Icc (1 / (4*s*ℓ)) s⁻¹}

/-- One family of transverse template charts works for the entire physical
shell, using the same chart every time a template cell is dilated. -/
theorem wickVertexShellFamily_exists : ∃ N : ℕ, Nonempty (WickVertexCubeFamily N) := by
  obtain ⟨N, _, hN, _, hCover⟩ := wickVertexCube_transverseSubdivision
  have hPatch (i : {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N}) := hCover i.val i.property
  choose P _ hP using hPatch
  exact ⟨N, ⟨⟨hN, P, hP⟩⟩⟩

/-- The physical shell has a finite list of active cells. Every selected cell
meets the shell, and almost every momentum there has a unique owner. -/
theorem wickVertexShellCover {N : ℕ} (hN : 0 < N) {s ℓ : ℝ} (hs : 0 < s) (hℓ : 0 < ℓ) :
    ∃ I : Finset (WickVertexShellCell N),
      (∀ v ∈ I, ∃ k ∈ v.region, k ∈ wickVertexPhysicalShell s ℓ) ∧
      ∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell s ℓ →
        ∃! v, v ∈ I ∧ k ∈ v.region := by
  obtain ⟨J, hJ⟩ := wickVertexCube_finiteShellList
    (a := 1 / (4*s*ℓ)) (b := s⁻¹) (by positivity) (inv_pos.mpr hs) hN
  let live (u : WickVertexShellCell N) := ∃ k ∈ u.region, k ∈ wickVertexPhysicalShell s ℓ
  let I := (J.product Finset.univ).filter live
  refine ⟨I, fun v hv => (Finset.mem_filter.mp hv).2, ?_⟩
  filter_upwards [hJ] with k hk hShell
  obtain ⟨v, hv, hUnique⟩ := hk hShell
  let w : WickVertexShellCell N := (v.1, ⟨v.2, hv.2.1⟩)
  have hw : k ∈ w.region := by
    simpa only [WickVertexShellCell.region, w, div_eq_mul_inv, one_div, one_mul] using hv.2.2
  refine ⟨w, ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv.1, Finset.mem_univ _⟩,
    ⟨k, hw, hShell⟩⟩, hw⟩, ?_⟩
  intro z hz
  have hzJ := (Finset.mem_product.mp (Finset.mem_filter.mp hz.1).1).1
  have hzRaw : (z.1, z.2.val) = v := hUnique _ ⟨hzJ, z.2.property, by
    simpa only [WickVertexShellCell.region, div_eq_mul_inv, one_div, one_mul] using hz.2⟩
  exact Prod.ext (congrArg (fun u : ℤ × (Axis → ℤ) => u.1) hzRaw)
    (Subtype.ext (congrArg (fun u : ℤ × (Axis → ℤ) => u.2) hzRaw))

/-- The same active list has a unique owning cube triple on the original
Lebesgue contact measure, with all spin and spectator coordinates retained. -/
theorem wickVertexShellContactCover {N : ℕ} {s ℓ : ℝ}
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell s ℓ →
      ∃! v, v ∈ I ∧ k ∈ v.region) (m : ℕ) :
    ∀ᵐ p ∂relativeEntry_wickShellMeasure m,
      (∀ j, wickVertexMomenta (wickVertexContactMomenta p) j ∈ wickVertexPhysicalShell s ℓ) →
      ∃! z : Fin 3 → I, ∀ j, wickVertexMomenta (wickVertexContactMomenta p) j ∈ (z j).val.region := by
  filter_upwards [wickVertexCube_contact_ae hI m] with p hp hShell
  choose z hz hUnique using fun j => hp j (hShell j)
  refine ⟨fun j => ⟨z j, (hz j).1⟩, fun j => (hz j).2, ?_⟩
  intro v hv
  funext j
  exact Subtype.ext (hUnique j (v j).val ⟨(v j).property, hv j⟩)

end QG.Scalar.Fields
