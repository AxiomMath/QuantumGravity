import QG.Scalar.Dynamics.Radiation.Shifts.ShiftConfined

/-! Spectral splitting of columns with a mixed ordinary and retained price. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Canonical QG.Canonical.BodyPlacement QG.Witness
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

open private face_energy_read from QG.Scalar.Dynamics.Radiation.Shifts.ClosingListShiftFaces
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {R : ShiftRows c}

/-- An ordinary spectral cut separates the low faces while preserving the mixed price on the remainder. -/
theorem Enclosed.split_under (hr : R.Enclosed) :
    ∃ D ≥ (1 : ℝ), ∀ {A : ℝ}, 1 ≤ A → ∀ v, R.Under A v →
      ∃ u z, v = u + z ∧ ShiftCap c (D*A) u ∧ R.Under A z ∧
        Supported (base c) z (fun n k σ => ¬ R.low n k σ) ∧ ‖u‖ ≤ ‖v‖ ∧ ‖z‖ ≤ ‖v‖ := by
  obtain ⟨D, hD, hSep⟩ := hr.separation
  refine ⟨D, hD, ?_⟩
  intro A hA v hv
  let E := (base c).F.energy
  let u := E.P (Iic (D*A)) v
  let z := E.P (Ioi (D*A)) v
  have hAUpper : A ≤ D*A := le_mul_of_one_le_left (zero_le_one.trans hA) hD
  have hDUpper : D ≤ D*A := le_mul_of_one_le_right (zero_le_one.trans hD) hA
  have hzSupport : Supported (base c) z (fun n k σ =>
      (∃ i, R.Selected i k σ ∧ r i.2.1 ≤ A) ∧ ¬ R.low n k σ) := by
    intro n
    filter_upwards [face_energy_read (c := c) (measurableSet_Ioi (a := D*A)) v n,
      hv n, hSep v n] with k hRead hUnder hSeparate σ hNZ
    have hHigh : D*A < (freeTotal c.hbar k).1 := by
      by_contra h
      exact hNZ ((hRead σ).trans (ite_eq_right h))
    have hOrig : (base c).F.wave n v k σ ≠ 0 := by
      rwa [show (base c).F.wave n z k σ = (base c).F.wave n v k σ from
        (hRead σ).trans (ite_eq_left hHigh)] at hNZ
    obtain ⟨i, hi, hPrice⟩ := (hUnder σ hOrig).resolve_left (not_le.mpr (hAUpper.trans_lt hHigh))
    exact ⟨⟨i, hi, hPrice⟩, fun hLow => (not_le.mpr hHigh) ((hSeparate σ hOrig hLow i hi).trans hDUpper)⟩
  have hSplit := outer_projection_compl E (measurableSet_Iic (a := D*A)) v
  rw [compl_Iic] at hSplit
  have hu : ShiftCap c (D*A) u := by
    change (E.P (Iic (D*A)) * E.P (Iic (D*A))) v = u
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  refine ⟨u, z, hSplit.symm, hu, ?_, ?_, (fromSpectral E).contract measurableSet_Iic v,
    (fromSpectral E).contract measurableSet_Ioi v⟩
  · intro n
    exact (hzSupport n).mono fun _ hk σ hNZ => Or.inr (hk σ hNZ).1
  · intro n
    exact (hzSupport n).mono fun _ hk σ hNZ => (hk σ hNZ).2

end QG.Scalar.Dynamics.Radiation.ShiftRows
