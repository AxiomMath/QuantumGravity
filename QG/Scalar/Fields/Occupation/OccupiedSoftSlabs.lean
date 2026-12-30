import QG.Scalar.Fields.Occupation.OccupiedSoft
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterDyadicInstall

/-! Fixed ultrasoft columns for the installed diagonal slab and signed boundary correction. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

variable {c : Constants} {x : Realized c}

private theorem occupied_soft_spectral_sum_fixes (U : Unitary x.H x.H)
    (I : ℕ → Set ℝ) (hI : ∀ j, MeasurableSet (I j))
    (hDisjoint : Pairwise fun i j => Disjoint (I i) (I j))
    (v : x.H.E) (hFix : ∀ j, U (x.F.energy.P (I j) v) = x.F.energy.P (I j) v) :
    U (x.F.energy.P (⋃ j, I j) v) = x.F.energy.P (⋃ j, I j) v := by
  have hS := x.F.energy.add I hI hDisjoint v
  have hMapped := hS.mapL U.toContinuousLinearEquiv.toContinuousLinearMap
  simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, hFix] at hMapped
  exact hMapped.unique hS

/-- Apply the zero columns to the actual dyadic Stone and boundary
readbacks. This covers every slab meeting the cap, including those
above the initial slab, and retains the full/diagonal boundary order. -/
theorem rareReturn_conversion_soft_slab_fixes (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {a b : ℝ} (hb : 0 < b)
    {G : Spectrum x.H} {U : ℝ → Unitary x.H x.H} (hU : Stone G U)
    (Z : ℕ → Spectrum x.H) (C : Unitary x.H x.H)
    (full diag : ℕ → Unitary x.H x.H)
    (hGraph : ∀ j w z, x.F.energy.P (rareReturn_outerDyadicSlab b j) w = w →
      (Graph G.operator w z ↔ Graph (Z j).operator w z))
    (hLocal : ∀ j w, OccupiedSoftColumn c S a w →
      x.F.energy.P (rareReturn_outerDyadicSlab b j) w = w → Graph (Z j).operator w 0)
    (hOff : ∀ w, C (x.F.energy.P (⋃ j, rareReturn_outerDyadicBoundaryWindow b j)ᶜ w) =
      x.F.energy.P (⋃ j, rareReturn_outerDyadicBoundaryWindow b j)ᶜ w)
    (hOn : ∀ j w, C (x.F.energy.P (rareReturn_outerDyadicBoundaryWindow b j) w) =
      diag j (full j (x.F.energy.P (rareReturn_outerDyadicBoundaryWindow b j) w)))
    (hFull : ∀ j w, OccupiedSoftColumn c S a w →
      x.F.energy.P (rareReturn_outerDyadicBoundaryWindow b j) w = w → full j w = w)
    (hDiag : ∀ j w, OccupiedSoftColumn c S a w →
      x.F.energy.P (rareReturn_outerDyadicBoundaryWindow b j) w = w → diag j w = w)
    (t : ℝ) {v : x.H.E} (hv : OccupiedSoftColumn c S a v) :
    (C.trans (U t)) v = v ∧ (C.trans (U t)).symm v = v := by
  let E := x.F.energy
  let I := rareReturn_outerDyadicSlab b
  let J := rareReturn_outerDyadicBoundaryWindow b
  obtain ⟨hI, hId, hCover, _⟩ := rareReturn_outerDyadicSlab_laws hb
  obtain ⟨hJ, hJd, _, _⟩ := rareReturn_outerDyadicBoundaryWindow_laws hb
  change (⋃ j, I j) = univ at hCover
  have hUSum := occupied_soft_spectral_sum_fixes (U t) I hI hId v fun j => by
    have hProj := outer_projection_of_subset E (hI j) (hI j) Subset.rfl v
    have hz := hLocal j _ (hv.energyProjection S hF (hI j)) hProj
    exact (rareReturn_outer_stone_fixes_kernel hU ((hGraph j _ 0 hProj).mpr hz) t).1
  rw [hCover, E.unit, one_apply_eq_self] at hUSum
  have hCOn := occupied_soft_spectral_sum_fixes C J hJ hJd v fun j => by
    have hProj := outer_projection_of_subset E (hJ j) (hJ j) Subset.rfl v
    have hSoft := hv.energyProjection S hF (hJ j)
    rw [hOn, hFull j _ hSoft hProj, hDiag j _ hSoft hProj]
  have hSplit := outer_projection_compl E (MeasurableSet.iUnion hJ) v
  have hCFix : C v = v := by
    calc
      _ = C (E.P (⋃ j, J j) v + E.P (⋃ j, J j)ᶜ v) := congrArg C hSplit.symm
      _ = v := by rw [map_add, hCOn, hOff, hSplit]
  have hFix : (C.trans (U t)) v = v := (congrArg (U t) hCFix).trans hUSum
  exact ⟨hFix, (C.trans (U t)).symm_apply_eq.mpr hFix.symm⟩

/-- The two manuscript occupied factors both fix the same ultrasoft column.
The boundary-corrected conversion remainder can follow them in the
original adjoint order. -/
theorem rareReturn_three_outer_remainders_soft_fixes (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {a : ℝ} (ha : 1 ≤ a)
    {P : Op x.H} (hP : Body.project P)
    (hCarrier : ∀ u n, ∀ᵐ k ∂volume, S.wave n (P u) k ≠ 0 →
      5 ≤ n ∧ (n : ℝ) ≤ (Body.energy c k)^3)
    (Sa Ss R : Unitary x.H x.H)
    (hSa : ∀ u, Sa u - u = P (Sa (P u) - P u))
    (hSs : ∀ u, Ss u - u = P (Ss (P u) - P u))
    {v : x.H.E} (hv : OccupiedSoftColumn c S a v) (hR : R v = v) :
    let Q := (Sa.trans Ss).symm.trans R.symm
    Q v = v ∧ Q.symm v = v := by
  let Q := (Sa.trans Ss).symm.trans R.symm
  have hA := (rareReturn_occupied_soft_fixes S hF hP Sa ha hCarrier hSa hv).2
  have hS := (rareReturn_occupied_soft_fixes S hF hP Ss ha hCarrier hSs hv).2
  have hFix : Q v = v := by
    simp only [Q, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_trans, hS, hA,
      R.symm_apply_eq.mpr hR.symm]
  exact ⟨hFix, Q.symm_apply_eq.mpr hFix.symm⟩

end QG.Scalar.Fields
