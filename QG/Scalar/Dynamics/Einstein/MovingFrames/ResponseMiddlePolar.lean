import QG.Scalar.Dynamics.Einstein.Rotations.MiddleSpeedPrice

/-! The diagonal and weighted support of the finite middle polarization. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering
open private middle_speed_polar_sub middle_speed_zero from QG.Scalar.Dynamics.Einstein.Rotations.MiddleSpeedPrice
open private amplitude_of_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false

variable {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (I : Finset ℕ) {L : ℝ} (hL : 1 ≤ L)

/-- The polarized middle velocity has the original velocity on its diagonal. -/
theorem middle_polar_diagonal {f : Amp} (hf : Amplitude f) :
    middlePolarSpeed C w I hL hf hf =ᵐ[volume] middleSpeed C w I hL hf := by
  refine (middle_speed_polar_sub C w I hL hf zero_amplitude hf hf
    (add_zero f).symm (sub_zero f).symm).trans ?_
  filter_upwards [middle_speed_zero C w I hL] with k hk
  simp only [Pi.sub_apply, hk, Pi.zero_apply, sub_zero]

/-- Polarization preserves all weighted amplitude domains and the same
almost-everywhere support bound as the diagonal velocity. -/
theorem middle_polar_support {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    let P := middlePolarSpeed C w I hL hf hg
    Amplitude P ∧ (∀ m, Amplitude (weightAmp (labelWeight m) P)) ∧
      ∀ᵐ k ∂volume, 6 * L < ‖k‖ → P k = 0 := by
  intro P
  let p := (1/2 : ℝ) • (f + g)
  let q := (1/2 : ℝ) • (f - g)
  have hp : Amplitude p := line_valid (amplitude_add hf hg) _
  have hq : Amplitude q := line_valid (amplitude_sub hf hg) _
  have hHalf (y : Amp) : (1/2 : ℝ) • (y + y) = y := by
    rw [← two_smul ℝ, smul_smul]
    norm_num
  have hPlus : p + q = f := calc
    _ = (1/2 : ℝ) • (f + f) := by
      dsimp only [p, q]
      rw [← smul_add]
      congr 1
      abel
    _ = _ := hHalf f
  have hMinus : p - q = g := calc
    _ = (1/2 : ℝ) • (g + g) := by
      dsimp only [p, q]
      rw [← smul_sub]
      congr 1
      abel
    _ = _ := hHalf g
  let Q := middleSpeed C w I hL hp - middleSpeed C w I hL hq
  have hPolar : P =ᵐ[volume] Q :=
    middle_speed_polar_sub C w I hL hp hq hf hg hPlus.symm hMinus.symm
  obtain ⟨hpA, hpW, hpS⟩ := middle_support C w I hL hp
  obtain ⟨hqA, hqW, hqS⟩ := middle_support C w I hL hq
  refine ⟨amplitude_of_ae_eq (amplitude_sub hpA hqA) hPolar.symm, ?_, ?_⟩
  · intro m
    have hQ : Amplitude (weightAmp (labelWeight m) Q) := by
      dsimp only [Q]
      rw [weightAmp_sub]
      exact amplitude_sub (hpW m) (hqW m)
    have hW : weightAmp (labelWeight m) P =ᵐ[volume] weightAmp (labelWeight m) Q :=
      hPolar.mono fun k hk => by simp only [weightAmp, hk]
    exact amplitude_of_ae_eq hQ hW.symm
  · filter_upwards [hPolar, hpS, hqS] with k hk hpK hqK hLarge
    rw [hk]
    simp only [Q, Pi.sub_apply, hpK hLarge, hqK hLarge, sub_zero]

end QG.Scalar.Dynamics.Einstein
