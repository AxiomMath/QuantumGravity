import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPolarizedKernel

/-! The commutator with the seven multipliers on the explicit localized columns. -/

noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson Removal Recognition

variable {k l m : ℕ} {H : Hilbert} (S : Sectors H) (c : Constants)
    (j : ℕ) (ρ μ : ℝ → ℝ) (g : Space3 → ℝ) (r a t D : ℝ)
    (B : Set Space3) (s : Fin 3 → ℝ) (ω : Fin l ⊕ Fin k ≃ Fin 5)

local notation "K" => responseCalibrationPolarizedPositionKernel c j ρ μ g r a t B s ω

/-- Evaluate the marked Cartesian coefficient on the original capped
sectors. The mark is part of the outside Fourier column or the inside
localized column, before evaluation of the cubic or either pair. -/
def responseCalibrationPolarizedRow (mark : ResponseCalibrationSevenSlots → Option Bool)
    (x y : H.E) : ℂ :=
  responseCalibrationPositionRow (m := m) S c r D ω (K mark) none x y

/-- The marks pulled out of the localized columns agree pointwise with
the incident-energy insertion on the incoming and outgoing sector lists. -/
theorem responseCalibration_polarizedRow_mark (i : ResponseCalibrationSevenSlots) (x y : H.E) :
    responseCalibrationPolarizedRow (m := m) S c j ρ μ g r a t D B s ω
      (responseCalibrationSevenMark (responseCalibrationRowSigns ω) i) x y =
    responseCalibrationPositionRow (m := m) S c r D ω (K (fun _ => none)) (some i) x y := by
  unfold responseCalibrationPolarizedRow responseCalibrationPositionRow
  apply integral_congr_ae
  filter_upwards with b
  apply integral_congr_ae
  filter_upwards with p
  unfold responseCalibrationRowIntegrand
  split
  · rw [responseCalibration_polarizedPositionKernel_mark]
    ring
  · rfl

/-- On one original occupation row, the bounded free-energy commutator
is the sum of the seven explicitly marked matrices. The spectator list is
retained in both waves and both energy caps. -/
theorem responseCalibration_polarizedShell_commutator {C : ℝ}
    (hK : ResponseCalibrationPositionRowBounds (m := m) S c r D ω (K (fun _ => none)) C)
    (hD : 0 ≤ D) (hr : r ≠ 0) (x y : H.E) :
    let E := responseCalibrationRowEnergy S c r D
    let A := responseCalibrationLocalShell S c r D ω (K (fun _ => none)) hK
    ⟪y, (E.comp A - A.comp E) x⟫_ℂ = (r : ℂ) * ∑ i : ResponseCalibrationSevenSlots,
      responseCalibrationPolarizedRow (m := m) S c j ρ μ g r a t D B s ω
        (responseCalibrationSevenMark (responseCalibrationRowSigns ω) i) x y := by
  intro E A
  simp_rw [responseCalibration_polarizedRow_mark]
  exact responseCalibration_localShell_commutator S c r D ω _ hK hD hr x y

/-- To transfer the commutator to a chosen occupation operator, it suffices
to identify its unmarked matrix against the two projected Fock waves. -/
theorem responseCalibration_polarizedShell_commutator_of_matrix {C : ℝ}
    (hK : ResponseCalibrationPositionRowBounds (m := m) S c r D ω (K (fun _ => none)) C)
    (hD : 0 ≤ D) (hr : r ≠ 0) (A : Op H)
    (hMatrix : ∀ x y : H.E,
      let P := responseCalibrationRowCut S c r D
      ⟪y, A x⟫_ℂ = ((r^2 : ℝ) : ℂ) * ∫ b, ∫ p : ResponseCalibrationRowModes k l m,
        K (fun _ => none) b p.1.1 p.1.2 * conj (raw (S.wave (1+l+m) (P y)) p.1.1 p.2) *
          raw (S.wave (1+k+m) (P x)) p.1.2 p.2 ∂responseCalibrationRowMeasure k l m)
    (x y : H.E) :
    let E := responseCalibrationRowEnergy S c r D
    ⟪y, (E.comp A - A.comp E) x⟫_ℂ = (r : ℂ) * ∑ i : ResponseCalibrationSevenSlots,
      responseCalibrationPolarizedRow (m := m) S c j ρ μ g r a t D B s ω
        (responseCalibrationSevenMark (responseCalibrationRowSigns ω) i) x y := by
  have hA : A = responseCalibrationLocalShell S c r D ω (K (fun _ => none)) hK := by
    ext x
    apply ext_inner_left ℂ
    intro y
    rw [responseCalibration_localShell_inner, responseCalibration_positionRow_cut]
    exact hMatrix x y
  subst A
  exact responseCalibration_polarizedShell_commutator S c j ρ μ g r a t D B s ω hK hD hr x y

end QG.Scalar.Fields
