import QG.Scalar.Fields.Newton.Activation.ShortJets
import QG.Scalar.Fields.Newton.Activation.ShortReadExpansion
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedVelocity

/-! A common price for the smooth reading jets up to a fixed joint order. -/

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {d : ℕ}

/-- The label bound at the top order pays each lower order with one price
chosen before the coordinates, scale and label. -/
theorem short_read_jets (c : Constants) (q : ℕ) [Nonempty (Fin d)]
    {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g)
    {K R B : ℝ} (hK : 0 < K) (hR : 0 ≤ R) (hB : 0 ≤ B) (A₀ : ℝ) :
    ∃ C ≥ (1 : ℝ), ∀ {L r κ : ℝ}, 1 ≤ L → 0 < r → 0 ≤ κ → L / r * κ ≤ K →
      ∀ (w : Fin d → Space3 → ℝ), (∀ j, Measurable (w j)) →
        (∀ j k, |w j k| ≤ κ * (c.hbar * ‖k‖)) →
      ∀ {f : Amp}, Amplitude f → (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
        normAmp (weightAmp (labelWeight (shortOrder q)) f) ≤ A₀ →
        ‖fun j => newtonReading f L r (w j)‖ ≤ R →
      ∀ Y : Op completedHilbert, ‖Y‖ ≤ B →
        (∀ n (k : Shell n), |g (newtonReadings r w k)| ≤ B) →
        (∀ n (v : completedHilbert.E), ∀ᵐ k ∂volume,
          completedSectors.wave n (Y v) k =
            (g (newtonReadings r w k) : ℂ) • completedSectors.wave n v k) →
        ShortJets q completedSectors c L f Y (fun z => g (fun j => newtonReading z L r (w j))) C := by
  let price (m : ℕ) := (short_read_expansion c m hg hK hR hB A₀).choose
  have hPrice (m : ℕ) : 1 ≤ price m :=
    (short_read_expansion c m hg hK hR hB A₀).choose_spec.1
  let C := ∑ m ∈ Finset.range (q+1), price m
  have hCost (m : ℕ) (hm : m ≤ q) : price m ≤ C :=
    Finset.single_le_sum (f := price) (fun i _ => zero_le_one.trans (hPrice i))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  refine ⟨C, (hPrice 0).trans (hCost 0 (Nat.zero_le q)), ?_⟩
  intro L r κ hL hr hκ hScale w hw hW f hf hfW hSize hx Y hY bounded wave
  refine ⟨hL, fun m hm => ?_⟩
  have hOrder : shortOrder m ≤ shortOrder q := by unfold shortOrder; omega
  have hSize' := ((QG.Scalar.Laboratory.newton_lower_label hOrder hf (hfW (shortOrder q))).2).trans hSize
  have hJet := (short_read_expansion c m hg hK hR hB A₀).choose_spec.2
    hL hr hκ hScale w hw hW hf hfW hSize' hx Y hY bounded wave
  exact hJet.mono hL (hCost m hm)

end QG.Scalar.Fields
