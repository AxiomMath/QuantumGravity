import QG.Scalar.Fields.Newton.Readings.HighGradientWeight
import QG.Scalar.Fields.Newton.Evolution.HighTimeSlope
import QG.Scalar.Fields.Newton.Readings.HighScalar
import QG.Scalar.Geometry.Dirichlet.Agreement

/-! The actual energy gradient of the signed scalar. The two singular
half weights cancel in the directional identity. -/

noncomputable section

open Filter Set
open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open QG.Scalar.Geometry (x_add xNorm_add_le)
open private closing_pair_subpower_mul from QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {c : Constants}
local notation "EndJ" => Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))

/-- Recover the gradient on all weighted test labels directly from the
Stone line in the physical expansion. The prices hold at every fixed
smooth order, with the same choice of gradient. -/
theorem HighExpansion.gradient {L : ℕ → ℝ} {y : ℕ → Amp}
    {T : ℕ → Op completedHilbert} {a : ℕ → Amp → ℝ} {U Q : ℕ → ℝ → EndJ}
    (h : HighExpansion c {0} L (fun n _ => y n) T a U Q)
    (hL : Tendsto L atTop atTop) (hy : ∀ᶠ n in atTop, SmoothEnergy (y n))
    (hSize : ∀ m, subpower atTop L (fun n => xNorm m (y n)) 0) :
    ∃ g : ℕ → Amp,
      (∀ᶠ n in atTop, SmoothEnergy (g n) ∧ SmoothEnergy (y n + g n) ∧
        ∀ u : Amp, Amplitude u → (∀ k, Amplitude (weightAmp (labelWeight k) u)) →
          HasDerivAt (fun r : ℝ => a n (toAmp c (y n) + r • u))
            (2 * (pairAmp (g n) (toEnergy c u)).re) 0) ∧
      ∀ m, subpower atTop L (fun n => xNorm m (y n + g n)) 0 := by
  obtain ⟨D,K,hD,hPrice⟩ := h.priced_line
  let g (n : ℕ) := (-Complex.I) • toAmp c (D n)
  have hG : ∀ᶠ n in atTop, ∀ m,
      X m (g n) ∧ xNorm m (g n) ≤ (Real.sqrt c.hbar)⁻¹ * normAmp (weightAmp (labelWeight m) (D n)) :=
    hD.mono fun _ hn m => high_gradient_weight c m hn.valid (hn.weighted m)
  refine ⟨g,?_,fun m => ?_⟩
  · filter_upwards [hD,hG,hy] with n hn hg hSmooth
    refine ⟨fun m => (hg m).1,fun m => x_add (hSmooth m) (hg m).1,?_⟩
    intro u hu hw
    have he : pairAmp (QG.Scalar.Laboratory.newtonSignedLabel c (g n)) u = pairAmp (D n) u := by
      unfold pairAmp
      apply integral_congr_ae
      filter_upwards [high_gradient_label c (D n)] with k hk
      dsimp only [g]
      rw [hk]
    rw [← QG.Scalar.Laboratory.newton_signed_label_pair,he]
    exact hn.deriv u hu hw
  · have hB := closing_pair_subpower_mul hL (high_subpower_const hL (Real.sqrt c.hbar)⁻¹)
      (high_subpower_log hL (hPrice m))
    refine high_subpower_mono (high_subpower_add hL (hSize m) hB) ?_
    filter_upwards [hy,hG] with n hn hg
    rw [abs_of_nonneg (show 0 ≤ xNorm m (y n + g n) from Real.sqrt_nonneg _)]
    exact (xNorm_add_le (hn m) (hg m).1).trans (add_le_add le_rfl (hg m).2)

end QG.Scalar.Fields
