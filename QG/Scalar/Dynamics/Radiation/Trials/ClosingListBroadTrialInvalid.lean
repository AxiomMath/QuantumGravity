import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialEnergy
import QG.Scalar.Fields.Operators.Restart
import QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
import QG.Scalar.Fields.Slices.SliceProbeEnergy
import QG.Scalar.Geometry.Flow.TangentAmplitude

/-! The signed trial correction vanishes along a line with an invalid ordinary amplitude. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral QG.Scalar.Laboratory
open Canonical.CellRegion (scale)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open private amplitude_of_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private toAmp_add from QG.Scalar.Fields.Operators.Restart
open private toAmp_smul_eq from QG.Scalar.Geometry.Flow.TangentAmplitude

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)

/-- Adding an admissible direction leaves an invalid ordinary amplitude invalid,
so the fitted Hamiltonian along the line is exactly the free energy. -/
theorem broad_trial_invalid {l : ℝ} (hl : 0 < l) {y : Amp} (hy : ¬ Amplitude (toAmp c y))
    (v : Amp) (hv : Amplitude v) (r : ℝ) :
    broadTrialEnergy S trial l (y + r • toEnergy c v) = normAmp (y + r • toEnergy c v)^2 := by
  let f := toAmp c (y + r • toEnergy c v)
  have hInvalid : ¬ Amplitude f := by
    intro hValid
    have hDirection : Amplitude (toAmp c (toEnergy c v)) :=
      amplitude_of_ae_eq hv (toAmp_toEnergy c v).symm
    have hSub := amplitude_sub hValid (line_valid hDirection r)
    change Amplitude (toAmp c (y + r • toEnergy c v) - r • toAmp c (toEnergy c v)) at hSub
    rw [toAmp_add, toAmp_smul_eq, add_sub_cancel_right] at hSub
    exact hy hSub
  have hWick (i : ℕ) (q : ℝ) :
      newtonDyadWick S.design S.blocks.a (fun j => bits j) ℓ f l i q = 0 := by
    have hScale : 0 < scale i := by unfold scale; positivity
    let s := l / scale i
    have hs : 0 < s := div_pos hl hScale
    have hShell : ¬ Amplitude (newtonShellLabel f l (scale i)) := by
      intro hLabel
      have hDilate := line_valid hLabel s⁻¹
      change Amplitude (s⁻¹ • (s • dilate s f)) at hDilate
      rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul] at hDilate
      have hRecover : dilate s⁻¹ (dilate s f) = f := by
        simpa only [inv_inv] using dilate_inverse (inv_pos.mpr hs) f
      have h := dilate_valid (inv_pos.mpr hs) hDilate
      rw [hRecover] at h
      exact hInvalid h
    simp only [newtonDyadWick, newtonWickValues, hShell, and_false, dite_false]
  have hRows (i : ℕ) : newtonSignedValue S.design trial.stages f l i = 0 := by
    by_cases hi : S.blocks.trialPower ≤ i
    · have hSaturation := (trial.stages.words
          ⟨S.design.windows.stage (scale i), (trial.stages.onset i hi).choose⟩).saturation_zero
      simp only [newtonSignedValue, newtonDyadValue, physicalReserveData, dite_eq_left hi, newtonGramTerm,
        newtonGramSoftValue, hWick, newtonOrderedCopyValue, newtonBiasedCopyValue,
        newtonCopyValue, Prod.fst_zero, Prod.snd_zero, hSaturation, mul_zero, sub_zero, zero_add]
    · simp only [newtonSignedValue, newtonDyadValue, physicalReserveData]
      exact dite_eq_right hi
  change normAmp (y + r • toEnergy c v)^2 + ∑' i, newtonSignedValue S.design trial.stages f l i = _
  simp only [hRows, tsum_zero, add_zero]

end QG.Scalar.Dynamics.Radiation
