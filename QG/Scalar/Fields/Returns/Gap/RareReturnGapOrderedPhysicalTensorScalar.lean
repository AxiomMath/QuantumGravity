import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalOpening

/-! The tensor daughter can split into two scalars. Its bounded
occupation row and the composed three-scalar wave have the same
Wick normalization as the weighted descendant estimate. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace
namespace QG.Scalar.Fields
open ScalarModel Boson Recognition
open private SplitPlane splitIncident_quasiPreserving incidentMeasure
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private pairMomenta tensorScalarSector tensorScalarValue
  from QG.Scalar.Fields.Returns.Laws.RareFilterGraph
open private physicalPair_preserving from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalCoordinates
open private scalarOccupationOrdered scalarOccupation_ordered scalarTripleSpin splitToTriple
  pairSpinLp tensorScalarOccupationCoord tensorScalarOccupationCoord_ae
  pairMomenta_symm_preserving tripleSplit_preserving ae_symmetrize_congr
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapOccupation
open private scalarDescendantWave tensorScalarDescendantFactor spectator unitIncident_fst_preserving
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapScalarDescendant

variable {H : Hilbert}

private def physicalTensorScalarCoord (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) : H.E →L[ℂ] SpinWave 3 :=
  (2 * Real.sqrt 3 : ℂ) • ∑ i : Axis, ∑ j : Axis,
    splitToTriple.toContinuousLinearMap.comp
      ((rareReturn_tensorScalarBlock volume c cut D n i j).comp (pairSpinLp S i j))

private theorem physicalTensorScalarCoord_apply (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) (n : ℕ) (v : H.E) :
    physicalTensorScalarCoord S c cut D n v = tensorScalarOccupationCoord S c cut D n v := by
  simp only [physicalTensorScalarCoord, tensorScalarOccupationCoord, smul_apply,
    sum_apply, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]

private def physicalTensorScalarFamily (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (s : Spins 3) : H.E →L[ℂ] SpinWave 3 :=
  if s = scalarTripleSpin then physicalTensorScalarCoord S c cut D n else 0

def rareReturn_ordered_physicalTensorScalarShell (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) : Op H :=
  rareReturn_ordered_physicalLift S (physicalTensorScalarFamily S c cut D n)

set_option maxRecDepth 1024 in
/-- The bounded row on its actual pair input keeps the untouched scalar
momentum and the factor `2√3` before output symmetrization. -/
theorem rareReturn_ordered_physicalTensorScalar_wave (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) (n : ℕ) (v : H.E) :
    let y := rareReturn_ordered_physicalTensorScalarShell S c cut D n v
    (S.wave 3 y =ᵐ[volume] symmetrize (fun k s =>
      if s = scalarTripleSpin then
        (2 * Real.sqrt 3 : ℂ) * ∑ i : Axis, ∑ j : Axis,
          rareReturn_gapVertexCoefficient cut D n (rareReturn_tensorScalarVertex c i j) (k 0, k 1) *
            S.wave 2 v ![k 0+k 1,k 2] ![tt i j,sc]
      else 0)) ∧
    ∀ m, m ≠ 3 → S.wave m y =ᵐ[volume] 0 := by
  intro y
  let F := physicalTensorScalarFamily S c cut D n
  have hF (s : Spins 3) : F s v = scalarOccupationOrdered (tensorScalarOccupationCoord S c cut D n v) s := by
    by_cases hs : s = scalarTripleSpin <;>
      simp [F, physicalTensorScalarFamily, scalarOccupationOrdered, hs, physicalTensorScalarCoord_apply]
  have hOrdered : Ordered (fun k s => F s v k) := by
    simpa only [hF] using scalarOccupation_ordered (tensorScalarOccupationCoord S c cut D n v)
  obtain ⟨hw,h₀⟩ := rareReturn_ordered_physicalLift_wave S F v hOrdered
  have hRow : (fun k s => F s v k) =ᵐ[volume] (fun k s =>
      if s = scalarTripleSpin then
        (2 * Real.sqrt 3 : ℂ) * ∑ i : Axis, ∑ j : Axis,
          rareReturn_gapVertexCoefficient cut D n (rareReturn_tensorScalarVertex c i j) (k 0, k 1) *
            S.wave 2 v ![k 0+k 1,k 2] ![tt i j,sc]
      else 0) := by
    filter_upwards [tensorScalarOccupationCoord_ae S c cut D n v,
      Lp.coeFn_zero ℂ 2 (volume : Measure (Shell 3))] with k hk hz
    funext s
    by_cases hs : s = scalarTripleSpin
    · simp only [hF, scalarOccupationOrdered, ite_eq_left hs, hk]
    · simp only [hF, scalarOccupationOrdered, ite_eq_right hs, hz, Pi.zero_apply]
  have hSym := @ae_symmetrize_congr 3 _ _ hRow
  simpa only [y, rareReturn_ordered_physicalTensorScalarShell, F] using
    (And.intro (hw.trans hSym) h₀)

private theorem physicalTensorPair_qmp :
    Measure.QuasiMeasurePreserving (fun k : Shell 3 => ![k 0+k 1,k 2])
      volume (volume : Measure (Shell 2)) := by
  exact pairMomenta_symm_preserving.quasiMeasurePreserving.comp
    ((splitIncident_quasiPreserving (volume : Measure Space3)).comp
      tripleSplit_preserving.quasiMeasurePreserving)

/-- Exact composition with the first mixed opening gives the unweighted
three-scalar wave used in the tensor-daughter price. -/
theorem rareReturn_ordered_physicalTensorScalarDescendant_wave (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) (a b : ℕ) (u : H.E)
    (f : Lp ℂ 2 (volume : Measure Space3))
    (hf : rareReturn_ordered_physicalSingleCoord S u =
      Lp.compMeasurePreservingₗᵢ ℂ _ unitIncident_fst_preserving f) :
    let v := rareReturn_ordered_physicalOpeningShell S c cut D a u
    let y := rareReturn_ordered_physicalTensorScalarShell S c cut D b v
    (S.wave 3 y =ᵐ[volume] symmetrize (scalarDescendantWave c cut D a b f)) ∧
    ∀ m, m ≠ 3 → S.wave m y =ᵐ[volume] 0 := by
  intro v y
  obtain ⟨hy, hy₀⟩ := rareReturn_ordered_physicalTensorScalar_wave S c cut D b v
  have hv := (rareReturn_ordered_physicalOpeningShell_wave S c cut D a u).1
  rw [hf] at hv
  let P := physicalTensorPair_qmp
  have harg := (Lp.coeFn_compMeasurePreserving f unitIncident_fst_preserving)
  have hmap := (splitIncident_quasiPreserving spectator).comp
    ((physicalPair_preserving.quasiMeasurePreserving).comp P)
  refine ⟨hy.trans (ae_symmetrize_congr ?_), hy₀⟩
  filter_upwards [P.ae_eq_comp hv, hmap.ae harg] with k hk hI
  funext s
  by_cases hs : s = scalarTripleSpin
  · simp only [scalarDescendantWave, ite_eq_left hs, tensorScalarDescendantFactor, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have h := congrFun hk ![tt i j,sc]
    let g := Lp.compMeasurePreservingₗᵢ ℂ _ unitIncident_fst_preserving f
    change S.wave 2 v ![k 0+k 1,k 2] ![tt i j,sc] =
      (rareReturn_gapMixedCoefficient c cut D a i j (k 0+k 1,k 2) *
        g (k 0+k 1+k 2,())) / (Real.sqrt 2 : ℂ) at h
    change g (k 0+k 1+k 2,()) = f (k 0+k 1+k 2) at hI
    rw [h, hI]
    ring
  · simp only [scalarDescendantWave, ite_eq_right hs]

end QG.Scalar.Fields
