import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPolarizedRow

/-! The spectral cut is retained on both exact marked endpoint waves. -/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson Removal Recognition
open private row_modes_out row_modes_in
  from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationRowOperator

variable {k l m : ℕ} {H : Hilbert} (S : Sectors H) (c : Constants)
    (j : ℕ) (ρ μ : ℝ → ℝ) (g : Space3 → ℝ) (r a t D : ℝ)
    (B : Set Space3) (s : Fin 3 → ℝ) (ω : Fin l ⊕ Fin k ≃ Fin 5)

def responseCalibrationPositionMark (place : Option ResponseCalibrationSevenSlots) :
    ResponseCalibrationSevenSlots → Option Bool :=
  match place with
  | none => fun _ => none
  | some i => responseCalibrationSevenMark (responseCalibrationRowSigns ω) i

theorem responseCalibration_rowIntegrand_markedCut
    (place : Option ResponseCalibrationSevenSlots) (x y : H.E) (b : Space3) :
    let P := responseCalibrationRowCut S c r D
    ∀ᵐ p : ResponseCalibrationRowModes k l m ∂responseCalibrationRowMeasure k l m,
      responseCalibrationRowIntegrand (m := m) S c r D ω
        (responseCalibrationPolarizedPositionKernel c j ρ μ g r a t B s ω (fun _ => none))
        place x y b p =
      responseCalibrationPolarizedPositionKernel c j ρ μ g r a t B s ω
        (responseCalibrationPositionMark ω place) b p.1.1 p.1.2 *
        conj (raw (S.wave (1+l+m) (P y)) p.1.1 p.2) *
        raw (S.wave (1+k+m) (P x)) p.1.2 p.2 := by
  intro P
  filter_upwards [(row_modes_out k l m).ae (responseCalibration_rowCut_raw S c r D (1+l) m y),
    (row_modes_in k l m).ae (responseCalibration_rowCut_raw S c r D (1+k) m x)] with p ho hi
  change raw (S.wave (1+l+m) (P y)) p.1.1 p.2 = _ at ho
  change raw (S.wave (1+k+m) (P x)) p.1.2 p.2 = _ at hi
  rw [ho, hi]
  by_cases hy : responseCalibrationEndpointEnergy c r p.1.1 p.2 ∈ Icc 0 D <;>
    by_cases hx : responseCalibrationEndpointEnergy c r p.1.2 p.2 ∈ Icc 0 D
  · simp only [responseCalibrationRowIntegrand, hy, hx, and_self, ite_true]
    cases place with
    | none => simp [responseCalibrationPositionMark]
    | some i =>
      rw [responseCalibrationPositionMark, responseCalibration_polarizedPositionKernel_mark c j ρ μ
        g r a t B s ω (responseCalibrationSevenMark (responseCalibrationRowSigns ω) i) b p]
      ring
  · simp [responseCalibrationRowIntegrand, hy, hx]
  · simp [responseCalibrationRowIntegrand, hy, hx]
  · simp [responseCalibrationRowIntegrand, hy, hx]

end QG.Scalar.Fields
