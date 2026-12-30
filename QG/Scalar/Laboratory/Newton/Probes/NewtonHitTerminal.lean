import QG.Scalar.Laboratory.Newton.Shear.NewtonTurnAmplitude
import QG.Scalar.Laboratory.Newton.Shear.NewtonTurnDrift
import QG.Scalar.Laboratory.Newton.Shear.NewtonTurnPolynomial
import QG.Scalar.Laboratory.Newton.Shear.NewtonTurnTerminal

/-! Uniform incident budgets for the reverse colour endpoint after the
exact fitted correction. -/

noncomputable section

open Filter

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- An order-67 input budget and an entry energy bound suffice for the
high label weight, mean and energy of every fitted reverse endpoint. The
constants precede the scale, load and two colour paths. -/
theorem newton_hit_terminal {c : Constants} (A : Shear c) {Q V : ℝ}
    (hQ : 0 ≤ Q) (hV : 0 ≤ V) :
    ∃ U > (0:ℝ), ∃ R ≥ (1:ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ (hL : 0 < L) {Y : Amp}, X 67 Y → Amplitude (toAmp c Y) →
        xNorm 67 Y ≤ Q → normAmp (toAmp c Y) ≤ Q →
        let y := responseLargeKickCenterLabel A hL (toAmp c Y)
        ∀ {s visible stage K H near b p B D x},
          NewtonColourPair c s visible stage K H near true b L p B D x y →
          normAmp (toEnergy c x)^2 ≤ V →
          Amplitude y ∧ (∀ j, Amplitude (weightAmp (labelWeight j) y)) ∧
            Amplitude (toEnergy c y) ∧ normAmp (weightAmp (labelWeight 65) y) ≤ R * L^(1/4:ℝ) ∧
            (pairAmp y (weightAmp (fun k => c.hbar * ‖k‖ + 1) y)).re + 1 ≤ U ∧
            b ≤ normAmp (toEnergy c y)^2 ∧ normAmp (toEnergy c y)^2 ≤ U := by
  obtain ⟨M, _, amplitudeBound⟩ := newton_turn_amplitude A hQ
  obtain ⟨P, hP, polynomial⟩ := newton_turn_polynomial c hQ
  obtain ⟨R, hR, high⟩ := newton_turn_high hP
  let U := 4*V + M^2 + 1
  have hU : 0 < U := by dsimp only [U]; positivity
  have hVU : 4*V ≤ U := by dsimp only [U]; linarith only [sq_nonneg M]
  refine ⟨U, hU, R, hR, ?_⟩
  filter_upwards [newton_turn_drift A hP, high] with L drift order
  intro hL Y hY hf hSize hNorm y s visible stage K H near b p B D x pair hx
  obtain ⟨hY₆, hLow⟩ := Geometry.lower_X (n := 6) (by decide) hY
  have hy := amplitudeBound hY₆ hf (hLow.trans hSize) hNorm hL
  obtain ⟨hyA, hyW, hyE, hFloor, hy₁₇, hUpper, hMean⟩ :=
    newton_turn_terminal hL pair hx hy
  obtain ⟨hPoly, hPolyN⟩ := polynomial hY hf hSize hNorm
  obtain ⟨hd, hdN⟩ := drift hL hf hPoly hPolyN
  have hy₆₅ := order hf hyA hPoly hPolyN hd hdN (hyW 17) hy₁₇
  exact ⟨hyA, hyW, hyE, hy₆₅, hMean, hFloor, hUpper.trans hVU⟩

end QG.Scalar.Laboratory
