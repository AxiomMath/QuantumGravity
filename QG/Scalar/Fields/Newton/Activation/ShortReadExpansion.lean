import QG.Scalar.Fields.Newton.Readings.ShortReadBounds
import QG.Scalar.Fields.Newton.Readings.ShortReadJoint

/-! Arbitrary-order signed jets for the actual smooth joint readings. -/

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {d : ℕ}

/-- A smooth reading of finitely many additive coordinates supplies a
joint one-step jet on the displaced frame at every prescribed order. -/
theorem short_read_expansion (c : Constants) (m : ℕ) [Nonempty (Fin d)]
    {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g)
    {K R B : ℝ} (hK : 0 < K) (hR : 0 ≤ R) (hB : 0 ≤ B) (A₀ : ℝ) :
    ∃ C ≥ (1 : ℝ), ∀ {L r κ : ℝ}, 1 ≤ L → 0 < r → 0 ≤ κ → L / r * κ ≤ K →
      ∀ (w : Fin d → Space3 → ℝ), (∀ j, Measurable (w j)) →
        (∀ j k, |w j k| ≤ κ * (c.hbar * ‖k‖)) →
      ∀ {f : Amp}, Amplitude f → (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
        normAmp (weightAmp (labelWeight (shortOrder m)) f) ≤ A₀ →
        ‖fun j => newtonReading f L r (w j)‖ ≤ R →
      ∀ Y : Op completedHilbert, ‖Y‖ ≤ B →
        (∀ n (k : Shell n), |g (newtonReadings r w k)| ≤ B) →
        (∀ n (v : completedHilbert.E), ∀ᵐ k ∂volume,
          completedSectors.wave n (Y v) k =
            (g (newtonReadings r w k) : ℂ) • completedSectors.wave n v k) →
        ShortJet (completedSectors.jointEnergy c.hbar 1)
          ((completedSectors.displacement (L • f)).trans (completedSectors.scaling L))
          Y L (g (fun j => newtonReading f L r (w j))) m C := by
  let S := completedSectors
  let J := S.jointEnergy c.hbar 1
  have hJ : J.nonnegative := S.joint_nonnegative c.quantum zero_le_one
  obtain ⟨P, hP, coord⟩ := short_read_joint c m hK A₀
  obtain ⟨C, hC, bounds⟩ := short_read_bounds hJ m hg hR hB hP
  refine ⟨C, hC, ?_⟩
  intro L r κ hL hr hκ hScale w hw hW f hf hfW hSize hx Y hY bounded wave
  have hL₀ := zero_lt_one.trans_le hL
  let V := (S.displacement (L • f)).trans (S.scaling L)
  let x (j : Fin d) := newtonReading f L r (w j)
  choose A U prices action using fun j => coord hL₀ hr hκ hScale (hw j) (hW j) hf hfW hSize
  exact bounds x hx hL S V Y (fun _ k => newtonReadings r w k) A U hY bounded prices action wave

end QG.Scalar.Fields
