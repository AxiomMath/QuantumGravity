import QG.Scalar.Fields.Newton.Activation.NewtonMassSmooth
import QG.Scalar.Fields.Newton.Readings.NewtonReadExpansion
import QG.Scalar.Fields.Newton.Activation.NewtonReadingEnergy
import QG.Scalar.Fields.Newton.Activation.NewtonJetAlgebra
import QG.Scalar.Laboratory.Newton.Shear.NewtonLabelDerivative
import QG.Scalar.Scattering.RadialRegistration

/-! The signed expansion of the unsubtracted physical mass gate. -/

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical.CellRegion

set_option autoImplicit false

/-- The mass gate has a uniform signed jet at near-shell centres with a
bounded order-322 label norm, using the actual free-energy reading. -/
theorem newton_mass_expansion (c : Constants) {a A : ℝ} (ha : 0 < a) (hA : 0 < A) (R : ℝ) :
    ∃ C ≥ (1 : ℝ), ∀ (i : ℕ) {L : ℝ}, 1 ≤ L → L ≤ A * scale i →
      ∀ {f : Amp}, Amplitude f → (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
      Amplitude (toEnergy c f) → normAmp (weightAmp (labelWeight 322) f) ≤ R →
      L * normAmp (toEnergy c f)^2 / 4 ≤ c.mass * a * scale i →
      NewtonSignedJet completedSectors c L f
        (movingOrderedWaitMassGate (RadialRegistration.base c) i (c.mass * a / 16)
          (cut := fun _ => 0) measurable_const
          (movingOrderedWaitTaylorMassProfile c a) movingOrderedWaitHardCapProfile)
        (fun z => movingOrderedWaitTaylorMassProfile c a
          (L / scale i * normAmp (toEnergy c z)^2)) C := by
  let g (t : Fin 1 → ℝ) := movingOrderedWaitTaylorMassProfile c a (t 0)
  let w (_ : Fin 1) (k : Space3) := c.hbar * ‖k‖
  have hg : ContDiff ℝ ∞ g :=
    (newton_mass_profile_smooth c ha).comp (contDiff_apply ℝ ℝ (0 : Fin 1))
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hσ : 0 < c.mass * a / 16 := by positivity
  obtain ⟨C, hC, expand⟩ := newton_read_expansion c hg
    (K := A) hA (R := 4 * c.mass * a) (by positivity) (B := 2 / a) (by positivity) R
  refine ⟨C, hC, ?_⟩
  intro i L hL hRange f hf hfW hEnergy hSize hNear
  have hr : 0 < scale i := by unfold scale; positivity
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hScale : L / scale i * 1 ≤ A := by
    rw [mul_one]
    exact (div_le_iff₀ hr).mpr hRange
  have hw (j : Fin 1) : Measurable (w j) := by dsimp [w]; fun_prop
  have hW (j : Fin 1) (k : Space3) : |w j k| ≤ 1 * (c.hbar * ‖k‖) := by
    dsimp only [w]
    rw [abs_of_nonneg (mul_nonneg c.quantum.le (norm_nonneg k)), one_mul]
  have hCentre : ‖fun j => newtonReading f L (scale i) (w j)‖ ≤ 4 * c.mass * a := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    rw [Real.norm_eq_abs]
    change |newtonReading f L (scale i) (fun k => c.hbar * ‖k‖)| ≤ _
    rw [newton_reading_energy hEnergy hL₀, abs_of_nonneg (by positivity), div_mul_eq_mul_div]
    exact (div_le_iff₀ hr).mpr (by nlinarith only [hNear])
  let x := RadialRegistration.base c
  let Y := movingOrderedWaitMassGate x i (c.mass * a / 16) (cut := fun _ => 0) measurable_const
    (movingOrderedWaitTaylorMassProfile c a) movingOrderedWaitHardCapProfile
  have hY : ‖Y‖ ≤ 2 / a :=
    (movingOrderedWaitTaylorMassGate_spec x i ha hσ le_rfl measurable_const).2.1
  have hWave (n : ℕ) (v : completedHilbert.E) :
      ∀ᵐ k ∂volume, completedSectors.wave n (Y v) k =
        (g (newtonReadings (scale i) w k) : ℂ) • completedSectors.wave n v k := by
    exact newton_mass_zero_wave (x := x) completedSectors rfl i (c.mass * a / 16) ha v n
  have hJet := expand hL hr zero_le_one hScale w hw hW hf hfW hSize hCentre Y hY
    (fun _ k => movingOrderedWaitTaylorMassProfile_bound c ha (newtonReadings (scale i) w k 0))
    hWave
  refine hJet.congr hf hfW (fun z hz hzW => ?_)
  have hzEnergy := (QG.Scalar.Laboratory.newton_label_lower_amplitudes c hz (hzW 1)).1
  change movingOrderedWaitTaylorMassProfile c a
      (newtonReading z L (scale i) (fun k => c.hbar * ‖k‖)) =
    movingOrderedWaitTaylorMassProfile c a (L / scale i * normAmp (toEnergy c z)^2)
  rw [newton_reading_energy hzEnergy hL₀]

end QG.Scalar.Fields
