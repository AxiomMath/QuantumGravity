import QG.Scalar.Fields.Newton.Activation.NewtonEnergyCopy

/-! The applied energy estimate for the actual selected Gram copy. -/

noncomputable section
open Set
open scoped Polynomial
namespace QG.Scalar.Fields

open ScalarModel Scattering Canonical.CellRegion
open private trialOrderedHeight trialOrderedGuard from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick
open private trialOrderedOneGram trialOrderedReserveGram
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramWord

set_option autoImplicit false
set_option maxRecDepth 4096

/-- Single-copy output in physical energy units. -/
def newtonOrderedCopyValue (c : Constants) (a : ℝ) (j : ℕ) (b : ℝ)
    (p H : ℝ[X]) (z w : ℝ × ℝ × ℝ) : ℝ :=
  c.mass⁻¹ ^ 2 * newtonBiasedCopyValue c a j b p H z w

set_option maxHeartbeats 1600000 in
/-- The two constants are chosen before the stage, physical radius and
polynomials. One factor of the height pays for the slack gate. -/
theorem newton_ordered_copy {c : Constants} (x : Realized c) {a b₀ C₀ : ℝ}
    (ha : 0 < a) (hb₀ : 0 < b₀) (hSize : b₀*a^3 ≤ 1)
    (hMargin : c.mass⁻¹ ^ 3 * (2*(b₀*a^3)) + (16*a)^2*(33*a) ≤ C₀) :
    ∃ C ≥ (1:ℝ), ∃ D ≥ (1:ℝ), ∀ (F : Profiles) (j : ℕ) (hj : 3 ≤ j)
      {b ℓ r q : ℝ} (hb : 0 < b) (hbj : b ≤ (j:ℝ)^18), 1 ≤ b →
      ∀ (hℓ : 0 < ℓ) (ps : List TrialRealTaylorTerm)
        (W : TrialOrderedGramStageData x F ha C₀ b₀ (c.mass/4800) hj hb hbj hℓ ps)
        (hr : 1 ≤ r) (hq : 1 ≤ q),
        let h := trialOrderedHeight b
        let T := trialStagePhysicalTaylorWick x F j hj ha hq hr ℓ hℓ (trialOrderedGuard a j) ps
        let E₀ := trialOrderedOneGram x F j hj ha hr ℓ hℓ hq
        let Eν := trialOrderedReserveGram x F j hj ha hr hb hbj ℓ hℓ hq
        (∃ B ≥ b₀*a^3, ‖T‖ ≤ B ∧ ∀ s ∈ Icc (-B) B, |W.saturation.eval s| ≤ 2*(b₀*a^3)) →
        (∀ s ∈ Icc (-C₀) C₀, W.slack.eval s ∈ Icc (0:ℝ) 1) →
        ∀ (z w : ℝ × ℝ × ℝ) (u : x.H.E) (δ : ℝ), ‖z‖ ≤ 16*a → |w.1| ≤ (b₀*a^3)/2 →
          ‖T u - w.1 • u‖ ≤ δ → ‖E₀ u - w.2.1 • u‖ ≤ δ → ‖Eν u - w.2.2 • u‖ ≤ δ →
          let test := fun (g : ℝ × ℝ × ℝ → ℝ) (B : ℝ) =>
            ‖trialOrderedRead x F j q r h g B u - g z • u‖ ≤ δ
          test (trialOrderedSineSymbol a) 1 → test (trialOrderedCosineSymbol a) 1 →
          test (trialOrderedDefectSymbol a h) 1 → test (trialOrderedSubtractionSymbol a) 1 →
          test (trialOrderedLengthSymbol a h) (trialOrderedLengthBound h a) →
          let Y := trialOrderedGramCopy x F j hj ha hr hb hbj W.saturation W.slack ℓ hℓ ps hq
          let t := newtonOrderedCopyValue c a j b W.saturation W.slack z w
          ‖Y‖ ≤ C ∧ ‖Y u - t • u‖ ≤ C * ((6 + D*h*11)*δ) :=
  newton_energy_copy x ha hb₀ hSize hMargin

end QG.Scalar.Fields
