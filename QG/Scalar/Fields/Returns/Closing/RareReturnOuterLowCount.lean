import QG.Scalar.Fields.Returns.Closing.RareReturnOuterDyadicInstall

/-! Exact low-count fixed vectors for the original outer slab and boundary product. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap

namespace QG.Scalar.Fields

open ScalarModel Recognition Scattering
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

variable {c : Constants} {x : Realized c}

private theorem outer_energy_project_finiteCount {N : ℕ} {A : Set ℝ}
    (hA : MeasurableSet A) {v : x.H.E} (hv : finiteCount x N v) :
    finiteCount x N (x.F.energy.P A v) := by
  rw [x.F.totalEnergy A hA]
  refine (finiteCount_iff _ _).mpr fun n hn => ?_
  filter_upwards [x.F.particles _ (measurable_fst hA) n v,
    (finiteCount_iff _ _).mp hv n hn] with k hk hvk
  rw [hk, hvk]
  simp

/-- The closed slab graph can be tested separately on each energy
projection of a low-count vector. Spectral resolution then gives the
zero graph on the entire low-count sector, with no energy ceiling. -/
theorem rareReturn_outer_closed_slab_low_count {N : ℕ} {B : ℝ} (hB : 0 < B)
    (G : Spectrum x.H) (Z : ℕ → Spectrum x.H)
    (hGraph : ∀ j v w, x.F.energy.P (rareReturn_outerDyadicSlab B j) v = v →
      (Graph G.operator v w ↔ Graph (Z j).operator v w))
    (hLocal : ∀ j v, finiteCount x N v → x.F.energy.P (rareReturn_outerDyadicSlab B j) v = v →
      Graph (Z j).operator v 0) {v : x.H.E} (hv : finiteCount x N v) :
    Graph G.operator v 0 := by
  let E := x.F.energy
  let I := rareReturn_outerDyadicSlab B
  obtain ⟨hI, hId, hCover, _⟩ := rareReturn_outerDyadicSlab_laws hB
  change (⋃ j, I j) = univ at hCover
  have hSum : HasSum (fun j => E.P (I j) v) v := by
    simpa only [hCover, E.unit, one_apply_eq_self] using E.add I hI hId v
  have hPiece (j : ℕ) : Graph G.operator (E.P (I j) v) 0 := by
    have hFix : E.P (I j) (E.P (I j) v) = E.P (I j) v :=
      outer_projection_of_subset E (hI j) (hI j) Subset.rfl v
    exact (hGraph j _ 0 hFix).mpr (hLocal j _
      (outer_energy_project_finiteCount (hI j) hv) hFix)
  apply rareReturn_outer_generator_zero_of_limits (gCut := fun _ => 0) hSum.tendsto_sum_nat
  · refine Filter.Eventually.of_forall fun n => ?_
    induction n with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty]
      exact graphMem.mpr G.operator.graph.zero_mem
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hh := G.operator.graph.add_mem (graphMem.mp ih) (graphMem.mp (hPiece n))
      exact graphMem.mpr (by simpa only [Prod.mk_add_mk, add_zero] using hh)
  · exact Filter.Eventually.of_forall fun _ => rfl

/-- Every physical low-count vector fixed by the two boundary evolutions
on their designated ranges is fixed by the whole signed boundary
correction. The complement of these ranges contributes the identity. -/
theorem rareReturn_outer_closed_boundary_low_count {N : ℕ} {B : ℝ} (hB : 0 < B)
    (C : Unitary x.H x.H) (full diag : ℕ → Unitary x.H x.H)
    (hOff : ∀ v, C (x.F.energy.P (⋃ j, rareReturn_outerDyadicBoundaryWindow B j)ᶜ v) =
      x.F.energy.P (⋃ j, rareReturn_outerDyadicBoundaryWindow B j)ᶜ v)
    (hOn : ∀ j v, C (x.F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) v) =
      diag j (full j (x.F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) v)))
    (hFull : ∀ j v, finiteCount x N v → x.F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) v = v →
      full j v = v)
    (hDiag : ∀ j v, finiteCount x N v → x.F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) v = v →
      diag j v = v) {v : x.H.E} (hv : finiteCount x N v) :
    C v = v := by
  let E := x.F.energy
  let J := rareReturn_outerDyadicBoundaryWindow B
  let D := ⋃ j, J j
  obtain ⟨hJ, hJd, _, _⟩ := rareReturn_outerDyadicBoundaryWindow_laws hB
  have hSum := E.add J hJ hJd v
  have hMapped := hSum.mapL C.toContinuousLinearEquiv.toContinuousLinearMap
  have hPiece (j : ℕ) : C (E.P (J j) v) = E.P (J j) v := by
    have hn := outer_energy_project_finiteCount (hJ j) hv
    have hp : E.P (J j) (E.P (J j) v) = E.P (J j) v :=
      outer_projection_of_subset E (hJ j) (hJ j) Subset.rfl v
    rw [hOn, hFull j _ hn hp, hDiag j _ hn hp]
  simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, hPiece] at hMapped
  have hD : C (E.P D v) = E.P D v := hMapped.unique hSum
  have hDecomp : E.P D v + E.P Dᶜ v = v :=
    outer_projection_compl E (MeasurableSet.iUnion hJ) v
  calc
    C v = C (E.P D v + E.P Dᶜ v) := congrArg C hDecomp.symm
    _ = v := by rw [map_add, hD, hOff, hDecomp]

/-- The same slab and boundary product used in the energy-transfer
theorem fixes the original low-count sector in both directions. -/
theorem rareReturn_outer_dyadic_low_count {N : ℕ} {B : ℝ} (hB : 0 < B)
    {G : Spectrum x.H} {U : ℝ → Unitary x.H x.H} (hU : Stone G U)
    (Z : ℕ → Spectrum x.H) (C : Unitary x.H x.H) (full diag : ℕ → Unitary x.H x.H)
    (hGraph : ∀ j v w, x.F.energy.P (rareReturn_outerDyadicSlab B j) v = v →
      (Graph G.operator v w ↔ Graph (Z j).operator v w))
    (hLocal : ∀ j v, finiteCount x N v → x.F.energy.P (rareReturn_outerDyadicSlab B j) v = v →
      Graph (Z j).operator v 0)
    (hOff : ∀ v, C (x.F.energy.P (⋃ j, rareReturn_outerDyadicBoundaryWindow B j)ᶜ v) =
      x.F.energy.P (⋃ j, rareReturn_outerDyadicBoundaryWindow B j)ᶜ v)
    (hOn : ∀ j v, C (x.F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) v) =
      diag j (full j (x.F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) v)))
    (hFull : ∀ j v, finiteCount x N v → x.F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) v = v →
      full j v = v)
    (hDiag : ∀ j v, finiteCount x N v → x.F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) v = v →
      diag j v = v) (t : ℝ) {v : x.H.E} (hv : finiteCount x N v) :
    (C.trans (U t)) v = v ∧ (C.trans (U t)).symm v = v := by
  have hC := rareReturn_outer_closed_boundary_low_count hB C full diag hOff hOn hFull hDiag hv
  have hG := rareReturn_outer_closed_slab_low_count hB G Z hGraph hLocal hv
  have hFixed : (C.trans (U t)) v = v :=
    (congrArg (U t) hC).trans (rareReturn_outer_stone_fixes_kernel hU hG t).1
  exact ⟨hFixed, (C.trans (U t)).symm_apply_eq.mpr hFixed.symm⟩

end QG.Scalar.Fields
