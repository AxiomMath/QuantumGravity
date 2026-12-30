import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalMerge

/-! Exact scalar return of two chronological physical colour prefixes. -/

noncomputable section

open MeasureTheory
namespace QG.Scalar.Fields
open ScalarModel Boson Recognition
open private spectator unitIncident_fst_preserving
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapScalarDescendant
open private tensorScalarValue tensorScalarSector from QG.Scalar.Fields.Returns.Laws.RareFilterGraph
open private incidentMeasure from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private physicalPair physicalPair_preserving physicalSingle physicalSingle_preserving
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalCoordinates
open private orderedRaise_apply from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedColumns

variable {H : Hilbert}

private theorem physicalOpeningShell_coord (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (u : H.E) (i j : Axis) :
    rareReturn_ordered_physicalShearCoord S (rareReturn_ordered_physicalOpeningShell S c cut D n u) i j =
      rareReturn_gapMixedBlock spectator c cut D n i j (rareReturn_ordered_physicalSingleCoord S u) := by
  let f := rareReturn_ordered_physicalSingleCoord S u
  let v := rareReturn_ordered_physicalOpeningShell S c cut D n u
  let P := rareReturn_ordered_physicalPairCoord S i j
  let K := rareReturn_gapMixedBlock spectator c cut D n i j
  have hwave := (rareReturn_ordered_physicalOpeningShell_wave S c cut D n u).1
  have h := (physicalPair_preserving.symm physicalPair).quasiMeasurePreserving.ae_eq_comp hwave
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (Real.sqrt 2 : ℂ) (P v),
    rareReturn_ordered_physicalPairCoord_ae S i j v, h,
    rareReturn_gapMixedBlock_ae spectator c cut D n i j f] with z hs hp hv hk
  have hwave' := congrFun hv ![tt i j,sc]
  change S.wave 2 v ![z.1.1,z.1.2] ![tt i j,sc] =
      (rareReturn_gapMixedCoefficient c cut D n i j z.1 * f (z.1.1+z.1.2,())) /
        (Real.sqrt 2 : ℂ) at hwave'
  change ((Real.sqrt 2 : ℂ) • P v) z = K f z
  have hz : z.2 = () := Subsingleton.elim _ _
  have hroot : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (by norm_num)).ne'
  rw [hs, Pi.smul_apply, smul_eq_mul, hp, hwave', hk, hz, mul_div_left_comm,
    div_self hroot, mul_one]

private theorem physicalOpening_coord (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (A : Finset ℕ) (u : H.E) (i j : Axis) :
    rareReturn_ordered_physicalShearCoord S (rareReturn_ordered_physicalOpening S c cut D A u) i j =
      ∑ n ∈ A, rareReturn_gapMixedBlock spectator c cut D n i j
        (rareReturn_ordered_physicalSingleCoord S u) := by
  rw [rareReturn_ordered_physicalOpening, sum_apply, rareReturn_ordered_physicalShearCoord,
    map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun n _ => physicalOpeningShell_coord S c cut D n u i j

theorem rareReturn_ordered_physicalOpening_pure (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (A : Finset ℕ) (u : H.E) {m : ℕ} (hm : m ≠ 2) :
    S.wave m (rareReturn_ordered_physicalOpening S c cut D A u) =ᵐ[volume] 0 := by
  let y n := rareReturn_ordered_physicalOpeningShell S c cut D n u
  have hAll := ae_all_iff.mpr (fun n => (rareReturn_ordered_physicalOpeningShell_wave
    S c cut D n u).2 m hm)
  rw [rareReturn_ordered_physicalOpening, sum_apply]
  filter_upwards [wave_sum S A y m, hAll] with k hk ha
  rw [hk, Finset.sum_apply]
  exact Finset.sum_eq_zero fun n _ => ha n

theorem rareReturn_ordered_physicalSingleCoord_of_wave (S : Sectors H) (u : H.E)
    (f : Lp ℂ 2 (volume : Measure Space3))
    (hu : S.wave 1 u =ᵐ[volume] fun k s =>
      if s = (fun _ => sc) then f (k 0) else 0) :
    rareReturn_ordered_physicalSingleCoord S u =
      Lp.compMeasurePreservingₗᵢ ℂ _ unitIncident_fst_preserving f := by
  let g := Lp.compMeasurePreservingₗᵢ ℂ _ unitIncident_fst_preserving f
  have h := (physicalSingle_preserving.symm physicalSingle).quasiMeasurePreserving.ae_eq_comp hu
  apply Lp.ext
  filter_upwards [rareReturn_ordered_physicalSingleCoord_ae S u, h,
    Lp.coeFn_compMeasurePreserving f unitIncident_fst_preserving] with x hcoord hw hg
  change g x = f x.1 at hg
  rw [hcoord, hg]
  exact (congrFun hw (fun _ => sc)).trans (ite_eq_left rfl)

/-- The symmetric Wick normalization cancels against the reverse
adjoint factor. The exact remaining scalar wave is the sum of
matching spin contractions over the two chronological prefixes. -/
theorem rareReturn_ordered_physicalReturn_wave (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (A B : Finset ℕ) {u : H.E}
    (hu : rareReturn_orderedOccupation S 1 u = u)
    (f : Lp ℂ 2 (volume : Measure Space3))
    (hf : rareReturn_ordered_physicalSingleCoord S u =
      Lp.compMeasurePreservingₗᵢ ℂ _ unitIncident_fst_preserving f) :
    let v := rareReturn_orderedRaise S 1 (rareReturn_ordered_physicalOpening S c cut D A) u
    let w := (rareReturn_orderedRaise S 1 (rareReturn_ordered_physicalOpening S c cut D B)).adjoint v
    (S.wave 1 w =ᵐ[volume] fun k s =>
      if s = (fun _ => sc) then rareReturn_ordered_scalarReturn c cut D A B f (k 0,()) else 0) ∧
    ∀ m, m ≠ 1 → S.wave m w =ᵐ[volume] 0 := by
  intro v w
  have hv : v = rareReturn_ordered_physicalOpening S c cut D A u := by
    dsimp only [v]
    rw [orderedRaise_apply, hu]
    exact rareReturn_ordered_physical_pure S 2 (fun _ hm =>
      rareReturn_ordered_physicalOpening_pure S c cut D A u hm)
  have hv₂ : rareReturn_orderedOccupation S 2 v = v := by
    rw [hv]
    exact rareReturn_ordered_physical_pure S 2 (fun _ hm =>
      rareReturn_ordered_physicalOpening_pure S c cut D A u hm)
  obtain ⟨hw,hw₀⟩ := rareReturn_ordered_physicalMerge_wave S c cut D B hv₂
  refine ⟨hw.trans ?_, hw₀⟩
  have h (i j : Axis) := physicalOpening_coord S c cut D A u i j
  let F (i j : Axis) (a b : ℕ) :=
    (rareReturn_gapMixedBlock spectator c cut D b i j).adjoint
      (rareReturn_gapMixedBlock spectator c cut D a i j
        (Lp.compMeasurePreservingₗᵢ ℂ _ unitIncident_fst_preserving f))
  have hEq : (∑ i : Axis, ∑ j : Axis, ∑ n ∈ B,
      (rareReturn_gapMixedBlock spectator c cut D n i j).adjoint
        (rareReturn_ordered_physicalShearCoord S v i j)) =
      rareReturn_ordered_scalarReturn c cut D A B f := by
    simp_rw [hv, h, hf, map_sum]
    unfold rareReturn_ordered_scalarReturn
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact Finset.sum_comm (f := fun b a => F i j a b)
  rw [hEq]

end QG.Scalar.Fields
