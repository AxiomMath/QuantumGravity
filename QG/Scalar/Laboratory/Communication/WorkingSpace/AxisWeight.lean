import QG.Scalar.Fields.Operators.ShiftPlane
import QG.Boson.LabelBounds

/-! A sharp norm bound for weighted synthesis on one phase-space plane. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Approximation Fields

/-- A real momentum weight can be applied before or after synthesis.
Validity of the two weighted labels suffices, and the absolute norm
constant is one in the phase-space norm used by the Weyl action. -/
theorem axisPlane_weightedAmp (w : Space3 → ℝ) {q p : Amp}
    (hq : Amplitude (weightAmp w q)) (hp : Amplitude (weightAmp w p)) (z : PhaseSpace 1) :
    Amplitude (weightAmp w (planeAmp (fun _ : Fin 1 => q) (fun _ : Fin 1 => p) z)) ∧
      normAmp (weightAmp w (planeAmp (fun _ : Fin 1 => q) (fun _ : Fin 1 => p) z)) ≤
        ‖z‖ * (normAmp (weightAmp w q) + normAmp (weightAmp w p)) := by
  have hPlane : planeAmp (fun _ : Fin 1 => q) (fun _ : Fin 1 => p) z =
      z.fst 0 • q + z.snd 0 • p := by simp [planeAmp]
  have he : weightAmp w (planeAmp (fun _ : Fin 1 => q) (fun _ : Fin 1 => p) z) =
      (z.fst 0 : ℂ) • weightAmp w q + (z.snd 0 : ℂ) • weightAmp w p := by
    rw [hPlane]
    funext k i
    simp only [weightAmp, Pi.smul_apply, Pi.add_apply, Complex.real_smul, smul_eq_mul]
    ring
  rw [he]
  have hq' := amplitude_smul (z.fst 0 : ℂ) hq
  have hp' := amplitude_smul (z.snd 0 : ℂ) hp
  refine ⟨amplitude_add hq' hp', ?_⟩
  rw [← ampLp_norm (amplitude_add hq' hp'), ampLp_add hq' hp', ampLp_smul _ hq, ampLp_smul _ hp]
  have hFirst : ‖z.fst 0‖ ≤ ‖z‖ := (PiLp.norm_apply_le z.fst 0).trans (WithLp.norm_fst_le _ z)
  have hSecond : ‖z.snd 0‖ ≤ ‖z‖ := (PiLp.norm_apply_le z.snd 0).trans (WithLp.norm_snd_le _ z)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, ampLp_norm hq, ampLp_norm hp, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right hFirst (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_right hSecond (Real.sqrt_nonneg _))

end QG.Scalar.Measurements.Laboratory
