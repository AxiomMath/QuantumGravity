import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadFrequencyGrowth
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadTurnFloor
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadTurnScale
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel

/-! Frequency lower bounds imply the broad turn floors and strength thresholds. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Einstein
open Scattering (TrialOnsets)
open Canonical.RadialDelay (Windows)
open QG.Scalar.Laboratory (newton_energy_label)

set_option autoImplicit false

/-- The square of the frequency norm exceeds every fixed multiple of the
inverse-stage threshold eventually. -/
def BroadFrequencyLarge (W : Windows) (L : ℕ → ℝ) (x : ℕ → Amp) : Prop :=
  ∀ K > (0 : ℝ), ∀ᶠ n in atTop,
    K * (W.stage (L n^5) : ℝ)^(-(23/32):ℝ) <
      normAmp (weightAmp (fun k => ‖k‖) (x n))^2

/-- The frequency lower bound supplies both the stage floor and the laboratory
clock floor. -/
theorem BroadFrequencyLarge.floor {c : Constants} {W : Windows} {L b : ℕ → ℝ} {x : ℕ → Amp}
    (h : BroadFrequencyLarge W L x) (hs : SmallSignal L b) (hW : TrialOnsets W)
    (hx : BroadEntry c L b x) :
    ∀ᶠ n in atTop, let E := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage W (L n))^(-(3/2):ℝ) < E ∧ L n^(99/100:ℝ) ≤ L n*E := by
  apply broad_turn_floor hs hW hx c.quantum
  filter_upwards [h 1 zero_lt_one] with n hn
  have hFreq := (broad_frequency_valid (hx.input.valid n) (hx.input.weighted n 1)).1
  have hEnergy := (newton_energy_label c 1 (hx.input.valid n) (hx.input.weighted n 2)).1
  have hSquare := softLabel_squareCenter c hEnergy
  rw [broad_frequency_center hFreq] at hSquare
  have hBound := (le_div_iff₀ c.quantum).1 (hn.le.trans hSquare)
  simpa only [one_mul, mul_comm] using hBound

/-- The entry strength exceeds every fixed multiple of the same squared
threshold. -/
theorem BroadFrequencyLarge.strength {c : Constants} {W : Windows} {L b : ℕ → ℝ} {x : ℕ → Amp}
    (h : BroadFrequencyLarge W L x) (hx : BroadEntry c L b x) :
    ∀ K > (0 : ℝ), ∀ᶠ n in atTop, K * (W.stage (L n^5) : ℝ)^(-(23/32):ℝ) < (b n)^2 := by
  intro K hK
  obtain ⟨D, _, hSize⟩ := hx.input.size 1
  let M := 1 + D^2
  have hM : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg D)
  filter_upwards [h (K*M) (mul_pos hK hM), hSize] with n hn hSize
  have hNorm := (broad_frequency_valid (hx.input.valid n) (hx.input.weighted n 1)).2.trans hSize
  have hSquare := pow_le_pow_left₀ (Real.sqrt_nonneg _) hNorm 2
  rw [mul_pow, sq_abs] at hSquare
  apply lt_of_mul_lt_mul_left _ hM.le
  calc
    M * (K * (W.stage (L n^5) : ℝ)^(-(23/32):ℝ)) =
        (K*M) * (W.stage (L n^5) : ℝ)^(-(23/32):ℝ) := by ring
    _ < normAmp (weightAmp (fun k => ‖k‖) (x n))^2 := hn
    _ ≤ D^2 * (b n)^2 := hSquare
    _ ≤ M * (b n)^2 :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)

/-- The strength bound also holds for the local scale used when the leading
label vanishes. -/
theorem BroadFrequencyLarge.local_strength {c : Constants} {W : Windows} {δ a : ℝ}
    {L b : ℕ → ℝ} {x : ℕ → Amp} {u : Amp} {v : ℕ → Amp}
    (h : BroadFrequencyLarge W L x) (hx : BroadShareExpansion c W δ a L b x u v)
    (hs : SmallSignal L b) (hδ : 0 < δ) (ha : 0 < a) :
    ∀ K > (0 : ℝ), ∀ᶠ n in atTop,
      K * (W.stage (L n^5) : ℝ)^(-(23/32):ℝ) < (broadLocalStrength W δ a L b u n)^2 :=
  h.strength (hx.local_strength hs hδ ha).2.1

end QG.Scalar.Dynamics.Radiation
