import QG.Scalar.Fields.Newton.Readings.HighReadCurve
import QG.Scalar.Fields.Newton.Readings.HighReadPowers

/-! Uniform coordinate prices at any date of a physical reading curve. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable (c : Constants)

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "Ec" => (completedSectors.fock c.hbar).energy
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ (movingEnergyCore Jc)

/-- The same coordinate price works for every pulled weight and every
date. Its cutoff `b` fixes the incident amplitude order before the curve
and the column realizations are chosen. -/
theorem high_read_price (b : ℕ) {K Hf : ℝ} (hK : 0 ≤ K) (hHf : 0 ≤ Hf) :
    ∃ P ≥ (1 : ℝ), ∀ {d : ℕ} {L r κ : ℝ}, 0 < L → 0 < r → L/r*κ ≤ K →
      ∀ {w : Fin d → Space3 → ℝ}, (∀ j, Measurable (w j)) →
      (∀ j k, |w j k| ≤ κ * (c.hbar * ‖k‖)) →
      ∀ {hw' : ∀ j, Measurable (newtonPulledWeight L r (w j))}
        {I : Set ℝ} {f : ℝ → Amp} {A : Fin d → EndJ} {B : Fin d → ℝ → EndJ},
        HighReadCurve c L r w hw' I f K A B →
        ∀ {s : ℝ}, s ∈ I → Amplitude (f s) →
        (∀ q, Amplitude (weightAmp (labelWeight q) (f s))) →
        normAmp (weightAmp (labelWeight (b+2)) (f s)) ≤ Hf →
        (∀ j q, q ≤ b+1 →
          normAmp (weightAmp (labelWeight q) (Complex.I •
            weightAmp (newtonPulledWeight L r (w j)) (f s))) ≤ P) ∧
        ∀ j m, m < b → ∀ (G : Spectrum completedHilbert) (R : ℝ),
          (G = Ec ∧ 1 ≤ R) ∨ (G = Jc ∧ R = 1) →
          ∀ {D : ℝ} (v : movingEnergyCore Jc), HighBall G (m+1) R D v.val →
            HighBall G m R (P * Real.sqrt R * D) (B j s v).val ∧
            HighBall G m R (P * (Real.sqrt R)^2 * D) (A j v).val := by
  obtain ⟨P, hP, hColumn⟩ := high_read_powers c b hK hHf
  refine ⟨P, hP, ?_⟩
  intro d L r κ hL hr hScale w hw hW hw' I f A B hCurve s hs hf hfW hfN
  have hPrice (j : Fin d) (k : Space3) :
      |newtonPulledWeight L r (w j) k| ≤ K * (c.hbar * ‖k‖) :=
    ((newton_pulled_weight (c := c) hL hr (hw j) (hW j)).2.1 k).trans
      (mul_le_mul_of_nonneg_right hScale (mul_nonneg c.quantum.le (norm_nonneg _)))
  have hEach (j : Fin d) := hColumn (hw' j) (hPrice j) hf hfW hfN (A j) (B j s)
    (hCurve.graph j) (hCurve.additiveBound j) (hCurve.line j s hs)
  exact ⟨fun j => (hEach j).1, fun j => (hEach j).2⟩

end QG.Scalar.Fields
