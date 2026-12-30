import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationCoordinateCubic

/-! Join the inside pair and the three oriented columns in measured slot order. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal
open private modeMeasure from QG.Boson.Removal.Modes
open private coordinateWeightedColumn from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationCoordinateColumnBounds
open private cubicValue_smul from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPolarizedKernel
open private pairSlot fiveOutput from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiveHS
open private orientedFiveColumn from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOrientedFive

private abbrev IncidentMode := Space3 × Component

private def coordinateFiveSplit : ((Fin 2 → IncidentMode) × (Fin 3 → IncidentMode)) ≃ᵐ
    (Fin 5 → IncidentMode) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 3 => IncidentMode)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => IncidentMode) (finSumFinEquiv : Fin 2 ⊕ Fin 3 ≃ Fin 5))

private theorem coordinate_fiveSplit_preserving : MeasurePreserving coordinateFiveSplit
    ((Measure.pi (fun _ : Fin 2 => modeMeasure)).prod (Measure.pi (fun _ : Fin 3 => modeMeasure)))
    (Measure.pi (fun _ : Fin 5 => modeMeasure)) :=
  (measurePreserving_piCongrLeft (fun _ : Fin 5 => modeMeasure) (finSumFinEquiv : Fin 2 ⊕ Fin 3 ≃ Fin 5)).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin 2 ⊕ Fin 3 => modeMeasure))

private theorem coordinate_fiveSplit_left (z : (Fin 2 → IncidentMode) × (Fin 3 → IncidentMode))
    (i : Fin 2) : coordinateFiveSplit z (Fin.castAdd 3 i) = z.1 i := by
  change coordinateFiveSplit z ((finSumFinEquiv : Fin 2 ⊕ Fin 3 ≃ Fin 5) (.inl i)) = _
  simp [coordinateFiveSplit, MeasurableEquiv.piCongrLeft_apply_apply,
    MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]

private theorem coordinate_fiveSplit_right (z : (Fin 2 → IncidentMode) × (Fin 3 → IncidentMode))
    (i : Fin 3) : coordinateFiveSplit z i.succ.succ = z.2 i := by
  rw [show i.succ.succ = (finSumFinEquiv : Fin 2 ⊕ Fin 3 ≃ Fin 5) (.inr i) from
    Fin.ext (by change i.val + 1 + 1 = 2 + i.val; omega)]
  simp [coordinateFiveSplit, MeasurableEquiv.piCongrLeft_apply_apply,
    MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]

private def coordinateProbe (out : Fin 5 → Bool) (f : Fin 5 → Amp)
    (z : Fin 5 → IncidentMode) (i : Fin 5) : ℂ :=
  if out i then conj (f i (z i).1 (z i).2) else f i (z i).1 (z i).2

/-- The five-mode integral of the original unweighted middle kernel against
its occupation-oriented probes is the localized oriented five-column value. -/
theorem responseCalibration_fiveCoordinate_eq_value
    (c : Constants) (j : ℕ) {ρ μ : ℝ → ℝ} (hρ : Measurable ρ) (hμ : Measurable μ)
    (hρ₁ : ∀ x, |ρ x| ≤ 1) (hμ₁ : ∀ x, |μ x| ≤ 1)
    {g : Space3 → ℝ} (hg : Measurable g) {r t : ℝ} (hr : r ≠ 0) (ht : 0 < t)
    (s : Fin 3 → ℝ) (hs : ∀ i, 0 < s i) (out : Fin 5 → Bool) (h₀ : out 0 = true)
    (h₁ : out 1 = false) (mark : Fin 5 → Option Bool) (b : Space3) (f : Fin 5 → Amp)
    (hf : ∀ i, Amplitude (f i)) :
    let K (z : Fin 5 → IncidentMode) := responseCalibrationOrientedFiveOutput c j ρ μ s out
      (fun i => responseCalibrationLocalColumn c g r (responseCalibrationFiveScales t s i)
        (pairSlot i) (mark i) b (z i).2 (z i).1) * ∏ i, coordinateProbe out f z i
    let ν := Measure.pi (fun _ : Fin 5 => modeMeasure)
    Integrable K ν ∧ (∫ z, K z ∂ν) = responseCalibrationOrientedFiveValue c j ρ μ g b r t s out mark f := by
  intro K ν
  let Y (i : Fin 5) := coordinateWeightedColumn c g r (responseCalibrationFiveScales t s i)
    (pairSlot i) (mark i) b (f i)
  let Z (z : Fin 5 → IncidentMode) := responseCalibrationOrientedFiveOutput c j ρ μ s out (fun i => Y i (z i))
  have hK : K = Z := by
    funext z
    have hProd : (∏ i, coordinateProbe out f z i) = coordinateProbe out f z 0 *
        (coordinateProbe out f z 1 * (coordinateProbe out f z 2 *
          (coordinateProbe out f z 3 * coordinateProbe out f z 4))) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
        Fin.prod_univ_one]
      rfl
    dsimp only [K, Z, responseCalibrationOrientedFiveOutput, fiveOutput, orientedFiveColumn]
    rw [hProd]
    simp only [show pairSlot 0 = true from rfl, show pairSlot 1 = true from rfl,
      show pairSlot 2 = false from rfl, show pairSlot 3 = false from rfl,
      show pairSlot 4 = false from rfl, ite_true, ite_false, Y, coordinateWeightedColumn,
      pair_smul_left, pair_smul_right, responseCalibration_commutingBranch_smul, cubicValue_smul,
      coordinateProbe, h₀, h₁, Bool.false_eq_true]
    ring
  let P (z : Fin 2 → IncidentMode) := pairAmp (Y 0 (z 0)) (Y 1 (z 1))
  let C (z : Fin 3 → IncidentMode) := responseCalibrationCubicValue c j ρ μ s
    (responseCalibrationCommutingBranch (out 2) (Y 2 (z 0)))
    (responseCalibrationCommutingBranch (out 3) (Y 3 (z 1)))
    (responseCalibrationCommutingBranch (out 4) (Y 4 (z 2)))
  have hPair := responseCalibration_coordinate_insidePair c hg hr ht
    (fun i : Fin 2 => mark (Fin.castAdd 3 i)) b (fun i => f (Fin.castAdd 3 i)) (fun i => hf _)
  have hCubic := responseCalibration_coordinate_cubic c j hρ hμ hρ₁ hμ₁ hg hr s hs
    (fun i : Fin 3 => out i.succ.succ) (fun i => mark i.succ.succ) b (fun i => f i.succ.succ) (fun i => hf _)
  have hP : Integrable P (Measure.pi (fun _ : Fin 2 => modeMeasure)) := hPair.1
  have hC : Integrable C (Measure.pi (fun _ : Fin 3 => modeMeasure)) := hCubic.1
  have hSplit (z : (Fin 2 → IncidentMode) × (Fin 3 → IncidentMode)) :
      Z (coordinateFiveSplit z) = P z.1 * C z.2 := by
    have hS₀ : coordinateFiveSplit z 0 = z.1 0 := coordinate_fiveSplit_left z 0
    have hS₁ : coordinateFiveSplit z 1 = z.1 1 := coordinate_fiveSplit_left z 1
    have hS₂ : coordinateFiveSplit z 2 = z.2 0 := coordinate_fiveSplit_right z 0
    have hS₃ : coordinateFiveSplit z 3 = z.2 1 := coordinate_fiveSplit_right z 1
    have hS₄ : coordinateFiveSplit z 4 = z.2 2 := coordinate_fiveSplit_right z 2
    simp only [Z, responseCalibrationOrientedFiveOutput, fiveOutput, orientedFiveColumn, P, C,
      show pairSlot 0 = true from rfl, show pairSlot 1 = true from rfl,
      show pairSlot 2 = false from rfl, show pairSlot 3 = false from rfl,
      show pairSlot 4 = false from rfl, ite_true, Bool.false_eq_true, ite_false, hS₀, hS₁, hS₂, hS₃, hS₄]
  rw [hK]
  refine ⟨(coordinate_fiveSplit_preserving.integrable_comp_emb
    coordinateFiveSplit.measurableEmbedding).mp ((hP.mul_prod hC).congr (ae_of_all _ fun z => (hSplit z).symm)), ?_⟩
  calc
    _ = ∫ z, Z (coordinateFiveSplit z) ∂(Measure.pi (fun _ : Fin 2 => modeMeasure)).prod
        (Measure.pi (fun _ : Fin 3 => modeMeasure)) := (coordinate_fiveSplit_preserving.integral_comp' Z).symm
    _ = (∫ z, P z ∂Measure.pi (fun _ : Fin 2 => modeMeasure)) *
        (∫ z, C z ∂Measure.pi (fun _ : Fin 3 => modeMeasure)) := by
      simp_rw [hSplit]
      exact integral_prod_mul P C
    _ = _ := by
      change (∫ z, P z ∂Measure.pi (fun _ : Fin 2 => modeMeasure)) *
        (∫ z, C z ∂Measure.pi (fun _ : Fin 3 => modeMeasure)) = _
      rw [show (∫ z, P z ∂Measure.pi (fun _ : Fin 2 => modeMeasure)) = _ from hPair.2,
        show (∫ z, C z ∂Measure.pi (fun _ : Fin 3 => modeMeasure)) = _ from hCubic.2]
      rfl

end QG.Scalar.Fields
