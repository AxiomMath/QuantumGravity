import QG.Scalar.Fields.Newton.Angular.HighPriceReading
import QG.Scalar.Fields.Newton.Readings.HighPhaseCut
import QG.Scalar.Fields.Newton.Activation.HighReadingSupport

/-! Strong phase forms of the seven activation and five ordered-copy readings. -/

noncomputable section

open Filter MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet Canonical.CellRegion Canonical.RadialDelay

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

/-- The signed laboratory reading of an exterior activation coordinate. -/
def highPhaseActivation {c : Constants} {M : UpperMesh} (d : Design c M)
    (F : Profiles) (i : ℕ) {L : ℝ} (hL : 0 < L) (p : Fin 7) : E → ℝ :=
  newtonStrongReading hL (show 0 < scale i by unfold scale; positivity)
    (show 0 ≤ max 1 (newtonTaperPrice (d.windows.stage (scale i)) / c.mass) from
      zero_le_one.trans (le_max_left _ _))
    ((high_exterior_read_legs d F i).1 p.succ) ((high_exterior_read_legs d F i).2 p.succ)

/-- The signed laboratory reading of an additive coordinate for an ordered copy. -/
def highPhaseOrdered (c : Constants) (F : Profiles) (j : ℕ) (q : ℝ)
    {r L h : ℝ} (hr : 0 < r) (hL : 0 < L) (_hh : 1 ≤ h) (p : Fin 5) : E → ℝ :=
  newtonStrongReading hL hr
    (show 0 ≤ 1 / c.mass from div_nonneg zero_le_one (Real.sqrt_nonneg _))
    (newtonOrderedLeg_measurable c F j q r h p) (abs_newtonOrderedLeg_le c F j q r h p)

private theorem high_phase_leg {c : Constants} {L r κ : ℝ} {w : Space3 → ℝ}
    (hL : 0 < L) (hr : 0 < r) (hκ : 0 ≤ κ) (hw : Measurable w)
    (hW : ∀ k, |w k| ≤ κ * (c.hbar * ‖k‖))
    (hSupport : ∃ R : ℝ, ∀ k, w k ≠ 0 → ‖k‖ ≤ R) :
    let f := newtonStrongReading hL hr hκ hw hW
    HighPhasePrice {z : E | ‖z‖ ≤ 1} f ∧
      (∀ v z, f (newtonTranslate v z) = f z) ∧
      (∀ᶠ N : ℕ in atTop, ∀ z, f (newtonCut N z) = f z) ∧
      ∀ {u : Amp} (hu : X 2 (toEnergy c u)), f (trialStrongPoint hu) = newtonReading u L r w := by
  intro f
  exact ⟨high_price_reading hL hr hκ hw hW,
    high_phase_reading_translate hL hr hκ hw hW, high_phase_reading_cut hL hr hκ hw hW hSupport,
    fun hu => newtonStrongReading_physical hL hr hκ hw hW hu⟩

/-- Each activation reading has a smooth physical gradient, is translation
invariant, and is exactly recovered by every sufficiently large finite band. -/
theorem high_phase_activation {c : Constants} {M : UpperMesh} (d : Design c M)
    (F : Profiles) (i : ℕ) (hj : 3 ≤ d.windows.stage (scale i))
    {L : ℝ} (hL : 0 < L) (p : Fin 7) :
    let f := highPhaseActivation d F i hL p
    let w := highExteriorReadLeg d F i p.succ
    HighPhasePrice {z : E | ‖z‖ ≤ 1} f ∧
      (∀ v z, f (newtonTranslate v z) = f z) ∧
      (∀ᶠ N : ℕ in atTop, ∀ z, f (newtonCut N z) = f z) ∧
      ∀ {u : Amp} (hu : X 2 (toEnergy c u)),
        f (trialStrongPoint hu) = newtonReading u L (scale i) w :=
  high_phase_leg _ _ _ _ _ (high_exterior_support d F i hj p)

/-- Each ordered-copy reading has the same strong phase properties and equals
the laboratory reading of the corresponding additive leg. -/
theorem high_phase_ordered (c : Constants) (F : Profiles) {j : ℕ} (hj : 3 ≤ j) (q : ℝ)
    {r L h : ℝ} (hr : 0 < r) (hL : 0 < L) (hh : 1 ≤ h) (p : Fin 5) :
    let f := highPhaseOrdered c F j q hr hL hh p
    let w := newtonOrderedLeg c F j q r h p
    HighPhasePrice {z : E | ‖z‖ ≤ 1} f ∧
      (∀ v z, f (newtonTranslate v z) = f z) ∧
      (∀ᶠ N : ℕ in atTop, ∀ z, f (newtonCut N z) = f z) ∧
      ∀ {u : Amp} (hu : X 2 (toEnergy c u)),
        f (trialStrongPoint hu) = newtonReading u L r w :=
  high_phase_leg _ _ _ _ _ (high_ordered_support c F hj hr (zero_lt_one.trans_le hh) p)

end QG.Scalar.Fields
