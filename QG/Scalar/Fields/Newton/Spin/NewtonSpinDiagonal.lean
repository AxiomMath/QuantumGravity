import QG.Scalar.Fields.Newton.Spin.NewtonPairedColumn
import QG.Scalar.Fields.Newton.Spin.NewtonWickJet

/-! The paired shell value on the diagonal of the indicated spin rows. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering
open private dilate_add_amp dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false
set_option maxRecDepth 4096

variable (c : Constants) (j : ℕ) {m n : ℕ} {R C : ℝ}
    {K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
    (hR : 0 ≤ R) (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
    (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
    (hAnn : ∀ d e {z}, K d e z ≠ 0 →
      (∀ i, z.1 i ∈ trialPhysicalAnnulus c j 1) ∧ (∀ i, z.2 i ∈ trialPhysicalAnnulus c j 1))

include hAnn

set_option maxHeartbeats 800000 in
/-- The shell value along a real amplitude line is twice the real part of
the diagonal spin pairing on the physical annulus. -/
theorem newton_spin_diagonal {L r : ℝ} (hu : 0 < L/r) {f : Amp} (hf : Amplitude f)
    {g : Amp} (hg : Amplitude g) (s : ℝ) :
    let X := fun i => newtonSpinProduct i (newton_indicator_amp (trialPhysicalAnnulus_measurable c j 1)
      (amplitude_add (line_valid (dilate_valid hu hf) (L/r))
        (line_valid (dilate_valid hu hg) (s*(L/r)))))
    newtonShellValue (newtonPairedValue c hR hmK hC hK) L r (f+s • g) =
      2 * (⟪X (m+2), newtonSpinRow c hR hmK hC hK (X (n+2))⟫_ℂ).re := by
  intro X
  have hLabel : newtonShellLabel (f+s • g) L r =
      (L/r) • dilate (L/r) f + (s*(L/r)) • dilate (L/r) g := by
    rw [newtonShellLabel, dilate_add_amp, ← Complex.coe_smul s g, dilate_smul_amp,
      Complex.coe_smul, smul_add, smul_smul, mul_comm (L/r) s]
  have hAmp := amplitude_add (line_valid (dilate_valid hu hf) (L/r))
    (line_valid (dilate_valid hu hg) (s*(L/r)))
  have hShell : Amplitude (newtonShellLabel (f+s • g) L r) := hLabel.symm ▸ hAmp
  have hSub : (⟨_, hShell⟩ : {z : Amp // Amplitude z}) = ⟨_, hAmp⟩ := Subtype.ext hLabel
  rw [newtonShellValue, dite_eq_left hShell, hSub]
  simp only [newtonPairedValue, Complex.add_re, Complex.conj_re, X]
  rw [newton_spin_mask c hR hmK hC hK (trialPhysicalAnnulus_measurable c j 1) hAnn hAmp hAmp]
  ring

set_option maxHeartbeats 800000 in
/-- At the centre, the diagonal pairing uses only the dilated and scaled
centre amplitude on the physical annulus. -/
theorem newton_spin_centre {L r : ℝ} (hu : 0 < L/r) {f : Amp} (hf : Amplitude f) :
    let X := fun i => newtonSpinProduct i (newton_indicator_amp (trialPhysicalAnnulus_measurable c j 1)
      (line_valid (dilate_valid hu hf) (L/r)))
    newtonShellValue (newtonPairedValue c hR hmK hC hK) L r f =
      2 * (⟪X (m+2), newtonSpinRow c hR hmK hC hK (X (n+2))⟫_ℂ).re := by
  intro X
  have hAmp := line_valid (dilate_valid hu hf) (L/r)
  have hShell : Amplitude (newtonShellLabel f L r) := hAmp
  rw [newtonShellValue, dite_eq_left hShell]
  simp only [newtonPairedValue, Complex.add_re, Complex.conj_re, newtonShellLabel, X]
  rw [newton_spin_mask c hR hmK hC hK (trialPhysicalAnnulus_measurable c j 1) hAnn hAmp hAmp]
  ring

end QG.Scalar.Fields
