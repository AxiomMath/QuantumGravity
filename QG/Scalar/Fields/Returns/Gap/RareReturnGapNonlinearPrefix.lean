import QG.Scalar.Fields.Returns.Gap.RareReturnGapFirstColumn
import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalReturn

/-! Match the physical two-colour first column to the finite canonical filter. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private colourPrefix from QG.Scalar.Fields.Returns.Gap.RareReturnGapColourSum
open private cutDyad from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private tensorScalarSector tensorScalarValue pairMomenta_preserving pairMomenta_apply
  from QG.Scalar.Fields.Returns.Laws.RareFilterGraph
open private orderedPairTest from QG.Scalar.Fields.Returns.Gap.RareReturnBarePair
open private config_total from QG.Boson.Removal.Extension
open private splitIncident_quasiPreserving from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private spectator from QG.Scalar.Fields.Returns.Gap.RareReturnGapScalarDescendant
open private physicalSingle physicalSingle_preserving from
  QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalCoordinates
open private orderedRaise_apply from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedColumns
open private gapFirstColumn_lab_annular gapFirstColumn_integral_scale
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapFirstColumn

variable {H : Hilbert}

private theorem physicalOpeningScalar_coordinate (S : Sectors H) {a : H.E} {g : Amp}
    (ha : S.wave 1 a =ᵐ[volume] rareSingleSector g) :
    rareReturn_ordered_physicalSingleCoord S a =ᵐ[volume.prod spectator] fun x => g x.1 sc := by
  have h := (physicalSingle_preserving.symm physicalSingle).quasiMeasurePreserving.ae_eq_comp ha
  refine (rareReturn_ordered_physicalSingleCoord_ae S a).trans ?_
  filter_upwards [h] with x hx
  exact congrFun hx (fun _ => sc)

private theorem physicalOpeningShell_kernel (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) {a : H.E} {g : Amp}
    (ha : S.wave 1 a =ᵐ[volume] rareSingleSector g) :
    S.wave 2 (rareReturn_ordered_physicalOpeningShell S c cut D n a) =ᵐ[volume]
      rareReturn_openingPairSector c 0 (rareReturn_gapShell cut D n) g := by
  let P := rareReturn_ordered_physicalSingleCoord S a
  let μ : Measure (Space3 × Space3) := volume
  let ι : (Space3 × Space3) → (Space3 × Space3) × Unit := fun z => (z, ())
  have hι : MeasurePreserving ι μ (μ.prod spectator) := by
    exact ⟨measurable_id.prodMk measurable_const, (Measure.prod_dirac ()).symm⟩
  have hInc := hι.quasiMeasurePreserving.ae
    ((splitIncident_quasiPreserving spectator).ae (physicalOpeningScalar_coordinate S ha))
  have hKernel : ∀ᵐ z : Space3 × Space3 ∂volume, ∀ i j : Axis,
      rareReturn_gapMixedCoefficient c cut D n i j z * P (z.1 + z.2, ()) =
        rareReturn_openingPairKernel c 0 (rareReturn_gapShell cut D n) g z i j := by
    filter_upwards [hInc] with z hz i j
    change P (z.1 + z.2, ()) = g (z.1 + z.2) sc at hz
    rw [hz]
    simp only [rareReturn_gapMixedCoefficient, rareReturn_openingPairKernel,
      Pi.zero_apply, Complex.ofReal_zero, zero_mul, zero_add, mul_one]
    ring
  have hswap : MeasurePreserving (Prod.swap : Space3 × Space3 → Space3 × Space3) volume volume :=
    Measure.measurePreserving_swap
  refine (rareReturn_ordered_physicalOpeningShell_wave S c cut D n a).1.trans ?_
  filter_upwards [pairMomenta_preserving.quasiMeasurePreserving.ae hKernel,
    (hswap.comp pairMomenta_preserving).quasiMeasurePreserving.ae hKernel] with k hk hk'
  simp only [pairMomenta_apply, Function.comp_apply] at hk hk'
  funext s
  rcases h₀ : s 0 with ⟨i,j⟩ | v <;> rcases h₁ : s 1 with ⟨l,m⟩ | w
  all_goals simp only [rareReturn_openingPairSector, tensorScalarSector, tensorScalarValue, h₀, h₁]
  · rw [hk i j]
  · rw [hk' l m]

private theorem physicalOpening_laboratory_prefix (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) {L r R : ℝ} (hL : 0 < L) (hr : 0 < r) (hR : 0 < R)
    {g : Amp} (hg : ∀ᵐ k ∂volume, g k sc ≠ 0 → r/L ≤ ‖k‖ ∧ ‖k‖ ≤ R/L)
    (N : ℕ) (hN : L/r ≤ cutDyad D.first N) {a : H.E}
    (ha : S.wave 1 a =ᵐ[volume] rareSingleSector g) :
    let y := rareReturn_ordered_physicalOpening S c cut D (Finset.range N) a
    S.wave 2 y =ᵐ[volume] rareReturn_openingPairSector c 0 (rareGapFilter cut D 1) g := by
  intro y
  let V (n : ℕ) := rareReturn_ordered_physicalOpeningShell S c cut D n a
  have hy : y = ∑ n ∈ Finset.range N, V n := by
    simp only [y, rareReturn_ordered_physicalOpening, sum_apply, V]
  rw [hy]
  have hAll := ae_all_iff.mpr fun n => physicalOpeningShell_kernel S c cut D n ha
  have hPair := ae_all_iff.mpr fun i : Axis => ae_all_iff.mpr fun j : Axis =>
    rareReturn_gapOpening_annular_sum cut D c hL hr hR hg N hN i j
  have hswap : MeasurePreserving (Prod.swap : Space3 × Space3 → Space3 × Space3) volume volume :=
    Measure.measurePreserving_swap
  filter_upwards [wave_sum S (Finset.range N) V 2, hAll,
    pairMomenta_preserving.quasiMeasurePreserving.ae hPair,
    (hswap.comp pairMomenta_preserving).quasiMeasurePreserving.ae hPair] with k hk ha' hp hp'
  simp only [pairMomenta_apply, Function.comp_apply] at hp hp'
  rw [hk]
  funext s
  simp only [Finset.sum_apply, V, ha']
  rcases h₀ : s 0 with ⟨i,j⟩ | v <;> rcases h₁ : s 1 with ⟨l,m⟩ | w
  all_goals simp only [rareReturn_openingPairSector, tensorScalarSector, tensorScalarValue, h₀, h₁]
  · simp
  · rw [← Finset.sum_div, hp i j]
  · change (∑ n ∈ Finset.range N, rareReturn_openingPairKernel c 0
        (rareReturn_gapShell cut D n) g (k 0,k 1).swap l m / (Real.sqrt 2 : ℂ)) = _
    rw [← Finset.sum_div, hp' l m]
  · simp

/-- The sum of the two chronological leading columns, after inverse dilation,
is the exact canonical gap opening for the same annular input and cutoff.
The single passed to the opening blocks already includes its factor `L`. -/
theorem rareReturn_gapNonlinear_prefix_eq (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) {L r R : ℝ} (hL : 0 < L) (hr : 0 < r) (hR : 0 < R)
    {g : Amp} (hg : ∀ᵐ k ∂volume, g k sc ≠ 0 → r ≤ ‖k‖ ∧ ‖k‖ ≤ R)
    (N : ℕ) (hN : L/r ≤ cutDyad D.first N) {a v : H.E}
    (ha : S.wave 1 a =ᵐ[volume] rareSingleSector (L • dilate L g))
    (ha₀ : ∀ n, n ≠ 1 → S.wave n a =ᵐ[volume] 0)
    (hv : S.wave 2 v =ᵐ[volume] rareReturn_openingPairSector c 0 (rareGapFilter cut D L) g)
    (hv₀ : ∀ n, n ≠ 2 → S.wave n v =ᵐ[volume] 0) :
    let P i := rareReturn_orderedRaise S 1
      (rareReturn_ordered_physicalOpening S c cut D (colourPrefix D i N)) a
    (S.scaling L).symm (P 0 + P 1) = v := by
  intro P
  have hOcc : rareReturn_orderedOccupation S 1 a = a :=
    rareReturn_ordered_physical_pure S 1 ha₀
  have hP (i : ℕ) : P i = rareReturn_ordered_physicalOpening S c cut D (colourPrefix D i N) a := by
    dsimp only [P]
    rw [orderedRaise_apply, hOcc]
    exact rareReturn_ordered_physical_pure S 2 fun _ hn =>
      rareReturn_ordered_physicalOpening_pure S c cut D (colourPrefix D i N) a hn
  let V (n : ℕ) := rareReturn_ordered_physicalOpeningShell S c cut D n a
  let y := rareReturn_ordered_physicalOpening S c cut D (Finset.range N) a
  have hsum : P 0 + P 1 = y := by
    simp only [hP, y, rareReturn_ordered_physicalOpening, sum_apply]
    change (∑ n ∈ colourPrefix D 0 N, V n) + (∑ n ∈ colourPrefix D 1 N, V n) = _
    have h (n : ℕ) : rareReturn_gapColour D n = 1 ↔ rareReturn_gapColour D n ≠ 0 := by
      have hn : rareReturn_gapColour D n < 2 := Nat.mod_lt _ (by decide)
      omega
    have hfilter : colourPrefix D 1 N =
        (Finset.range N).filter (fun n => ¬ rareReturn_gapColour D n = 0) := by
      ext n
      simp only [colourPrefix, Finset.mem_filter]
      exact and_congr_right fun _ => h n
    rw [hfilter]
    exact Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun n => rareReturn_gapColour D n = 0) V
  have hy : S.wave 2 y =ᵐ[volume]
      rareReturn_openingPairSector c 0 (rareGapFilter cut D 1) (L • dilate L g) :=
    physicalOpening_laboratory_prefix S c cut D hL hr hR (gapFirstColumn_lab_annular hL hg) N hN ha
  have hy₀ (n : ℕ) (hn : n ≠ 2) : S.wave n y =ᵐ[volume] 0 :=
    rareReturn_ordered_physicalOpening_pure S c cut D (Finset.range N) a hn
  rw [hsum]
  apply eqByTotal (config_total S)
  intro u
  rw [← LinearIsometryEquiv.inner_map_map (S.scaling L), LinearIsometryEquiv.apply_symm_apply,
    S.scalingLaw L hL _ (config_valid u),
    S.expVec_congr (dilate_valid hL (config_valid u)) (config_valid _)
      (dilationFrame_configuration hL u).symm]
  rw [rareReturn_pair_coherent S (config_valid _) _ hy hy₀,
    gapFirstColumn_integral_scale c cut D hL,
    ← rareReturn_pair_coherent S (config_valid u) _ hv hv₀]

end QG.Scalar.Fields
