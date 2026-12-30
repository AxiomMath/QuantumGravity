import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseMiddlePolar

/-! Real bilinearity of the finite middle polarization almost everywhere. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Radiation
open private dilate_add_amp dilate_congr_amp dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false

variable {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (I : Finset ℕ) {L : ℝ} (hL : 1 ≤ L)

private theorem middle_dilate_real_smul (l t : ℝ) (f : Amp) :
    dilate l (t • f) = t • dilate l f :=
  dilate_smul_amp l (t : ℂ) f

theorem middle_polar_add_left {f v g : Amp} (hf : Amplitude f) (hv : Amplitude v) (hg : Amplitude g) :
    middlePolarSpeed C w I hL (amplitude_add hf hv) hg =ᵐ[volume]
      middlePolarSpeed C w I hL hf hg + middlePolarSpeed C w I hL hv hg := by
  have hL₀ := zero_lt_one.trans_le hL
  have hShell (i : ℕ) : middlePolar C w i hL (amplitude_add hf hv) hg =ᵐ[volume]
      middlePolar C w i hL hf hg + middlePolar C w i hL hv hg := by
    let A := newtonCubicBlock C w i
    let X (u : Amp) := dilate L (L • u)
    have hX {u : Amp} (hu : Amplitude u) : Amplitude (X u) := dilate_valid hL₀ (line_valid hu L)
    have hAdd {p : Amp} (hp : Amplitude p) (he : p = X f + X v) :
        idealColourVelocityPolar completedSectors c A hp (hX hg) =ᵐ[volume]
          idealColourVelocityPolar completedSectors c A (hX hf) (hX hg) +
            idealColourVelocityPolar completedSectors c A (hX hv) (hX hg) := by
      subst p
      exact idealColourVelocityPolar_add_left completedSectors c A (hX hf) (hX hv) (hX hg)
    have hPolar := hAdd (hX (amplitude_add hf hv)) (by dsimp only [X]; rw [smul_add, dilate_add_amp])
    have hD := dilate_congr_amp (inv_pos.mpr hL₀) hPolar
    rw [dilate_add_amp] at hD
    exact hD
  filter_upwards [(Finset.eventually_all I).mpr fun i _ => hShell i] with k hk
  simp only [middlePolarSpeed, Pi.add_apply, Finset.sum_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => hk i hi

theorem middle_polar_smul_left {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (t : ℝ) :
    middlePolarSpeed C w I hL (line_valid hf t) hg =ᵐ[volume]
      t • middlePolarSpeed C w I hL hf hg := by
  have hL₀ := zero_lt_one.trans_le hL
  have hShell (i : ℕ) : middlePolar C w i hL (line_valid hf t) hg =ᵐ[volume]
      t • middlePolar C w i hL hf hg := by
    let A := newtonCubicBlock C w i
    let X (u : Amp) := dilate L (L • u)
    have hX {u : Amp} (hu : Amplitude u) : Amplitude (X u) := dilate_valid hL₀ (line_valid hu L)
    have hSmul {p : Amp} (hp : Amplitude p) (he : p = t • X f) :
        idealColourVelocityPolar completedSectors c A hp (hX hg) =ᵐ[volume]
          t • idealColourVelocityPolar completedSectors c A (hX hf) (hX hg) := by
      subst p
      exact idealColourVelocityPolar_real_smul_left completedSectors c A (hX hf) (hX hg) t
    have hPolar := hSmul (hX (line_valid hf t)) (by
      dsimp only [X]
      rw [smul_comm L t, middle_dilate_real_smul])
    have hD := dilate_congr_amp (inv_pos.mpr hL₀) hPolar
    rw [middle_dilate_real_smul] at hD
    exact hD
  filter_upwards [(Finset.eventually_all I).mpr fun i _ => hShell i] with k hk
  simp only [middlePolarSpeed, Finset.smul_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i hi => hk i hi

theorem middle_polar_comm {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    middlePolarSpeed C w I hL hf hg =ᵐ[volume] middlePolarSpeed C w I hL hg hf := by
  have hL₀ := zero_lt_one.trans_le hL
  have hShell (i : ℕ) : middlePolar C w i hL hf hg =ᵐ[volume] middlePolar C w i hL hg hf :=
    dilate_congr_amp (inv_pos.mpr hL₀)
      (idealColourVelocityPolar_comm completedSectors c (newtonCubicBlock C w i)
        (dilate_valid hL₀ (line_valid hf L)) (dilate_valid hL₀ (line_valid hg L)))
  filter_upwards [(Finset.eventually_all I).mpr fun i _ => hShell i] with k hk
  simp only [middlePolarSpeed, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i hi => hk i hi

end QG.Scalar.Dynamics.Einstein
