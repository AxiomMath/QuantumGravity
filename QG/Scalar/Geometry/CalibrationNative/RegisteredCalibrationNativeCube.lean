import QG.Scalar.Geometry.CalibrationNative.RegisteredCalibrationNativeReplacement
import QG.Scalar.Integration.Calibration.SelectedReceiverStoneBudget

/-! Move the comoving iterated bound back to the literal native free spectrum. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Geometry

open QG.Scalar.Integration

open ScalarModel ScalarModel.BH Boson Witness Recognition QG.Spectral QG.Scalar.Fields
open private selectedReceiver_linearLabel selectedReceiver_freeLabel
  from QG.Scalar.Integration.Calibration.SelectedReceiverStoneBudget

set_option autoImplicit false
set_option maxHeartbeats 1100000

/-- A fixed power of the centered native free energy is taken on exactly the
cut Weyl letter applied after the ordinary recentering. The dilation
used to control its graph does not change the returned spectral law. -/
theorem calibrationNativeCenteredPower_of_comovingResidual
    {c : Constants} {x : Realized c} (E : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hF : x.F = S.fock c.hbar) (m : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {g : Amp}, Amplitude g →
      ∀ (s : Amp), let f := selectedCutCenter E L g
      Amplitude f → (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      ∀ {u : x.H.E},
        (hu : selectedCutResidual E S B L g s u ∈ movingEnergyCore (S.fock c.hbar).energy) →
      let b := (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖) f)).re
      ∃ z : x.H.E,
        Graph (x.F.energy.mult fun e => ((e - L * b : ℝ) : ℂ)^m)
          (E.W S B g (x.F.D s u)) z ∧
        ‖z‖ ≤ (K * normAmp (weightAmp (labelWeight (m+1)) f) + 2)^m *
          ‖movingCorePower (S.fock c.hbar).energy m ⟨_, hu⟩‖ := by
  obtain ⟨K, hK, hStone⟩ := selectedReceiver_stoneBudget (c := c) S m
  refine ⟨K, hK, ?_⟩
  intro L hL g hg s f hf hfW u hu b
  let A := x.F.energy
  let y := E.W S B g (x.F.D s u)
  let ω (k : Space3) := c.hbar * ‖k‖
  let d (t : ℝ) := ((t / L - b : ℝ) : ℂ)^m
  let q (t : ℝ) := ((t - L * b : ℝ) : ℂ)^m
  let P := movingCorePower (S.fock c.hbar).energy m ⟨_, hu⟩
  let U := K * normAmp (weightAmp (labelWeight (m+1)) f) + 2
  have hL₀ := zero_lt_one.trans_le hL
  have hLne := hL₀.ne'
  have hU : 0 ≤ U := by exact add_nonneg (mul_nonneg hK (Real.sqrt_nonneg _)) (by norm_num)
  have hω : Amplitude (weightAmp ω f) := selectedReceiver_freeLabel hf (hfW 1)
  have hω₁ : Amplitude (weightAmp ω (weightAmp (labelWeight 1) f)) := by
    have hLin := (selectedReceiver_linearLabel (c := c) hf 1 (hfW 2)).1
    have hEq : (-Complex.I) •
        weightAmp (labelWeight 1) (Complex.I • weightAmp ω f) =
        weightAmp ω (weightAmp (labelWeight 1) f) := by
      funext k i
      simp only [weightAmp, Pi.smul_apply, smul_eq_mul]
      ring_nf
      simp [Complex.I_sq]
    exact hEq ▸ amplitude_smul _ hLin
  obtain ⟨X, T, hX, hT, hTB⟩ := hStone hf hfW
  have hMoment := selectedReceiver_centeredMoment E S B hF hL hg s m
    (mul_nonneg hK (Real.sqrt_nonneg _)) hf (hfW 1) hω hω₁ hX T hT hTB hu
  change Integrable (fun t => ‖d t‖^2) (A.law y) ∧
    (∫ t, ‖d t‖^2 ∂A.law y) ≤ (((U / L)^m) * ‖P‖)^2 at hMoment
  -- q is the scalar multiple of the measurable spectral multiplier d.
  have hd : Measurable d := by fun_prop
  obtain ⟨w, hw⟩ := graphExists.mp ((A.domain d hd y).mpr hMoment.1)
  have he : (L : ℂ)^m • d = q := by
    funext t
    change (L : ℂ)^m * ((t / L - b : ℝ) : ℂ)^m = ((t - L*b : ℝ) : ℂ)^m
    rw [← mul_pow, ← Complex.ofReal_mul]
    congr 2
    field_simp [hLne]
  have hz := graphSmul hd hw ((L : ℂ)^m)
  rw [he] at hz
  refine ⟨_, hz, ?_⟩
  have hwN : ‖w‖ ≤ (U / L)^m * ‖P‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    exact (graphNorm A hd hw).trans_le hMoment.2
  simp only [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hL₀.le]
  calc
    _ ≤ L^m * ((U/L)^m * ‖P‖) := mul_le_mul_of_nonneg_left hwN (by positivity)
    _ = U^m * ‖P‖ := by rw [div_pow]; field_simp [pow_ne_zero m hLne]

/-- The cube of the centered native free energy is taken on exactly the
cut Weyl letter applied after the ordinary recentering. The dilation
used to control its graph does not change the returned spectral law. -/
theorem calibrationNativeCube_of_comovingResidual
    {c : Constants} {x : Realized c} (E : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hF : x.F = S.fock c.hbar) :
    ∃ K ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {g : Amp}, Amplitude g →
      ∀ (s : Amp), let f := selectedCutCenter E L g
      Amplitude f → (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
      ∀ {u : x.H.E},
        (hu : selectedCutResidual E S B L g s u ∈ movingEnergyCore (S.fock c.hbar).energy) →
      let b := (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖) f)).re
      ∃ z : x.H.E,
        Graph (x.F.energy.mult fun e => ((e - L * b : ℝ) : ℂ)^3)
          (E.W S B g (x.F.D s u)) z ∧
        ‖z‖ ≤ (K * normAmp (weightAmp (labelWeight 4) f) + 2)^3 *
          ‖movingCorePower (S.fock c.hbar).energy 3 ⟨_, hu⟩‖ :=
  calibrationNativeCenteredPower_of_comovingResidual E S B hF 3

end QG.Scalar.Geometry
