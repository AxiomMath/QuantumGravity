import QG.Scalar.Fields.Newton.Activation.ShortJets
import QG.Scalar.Fields.Newton.Spin.NewtonShellDilation
import QG.Scalar.Fields.Newton.Spin.NewtonWickCost
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramWord
import QG.Scalar.Scattering.RadialRegistration

/-! The six raw inputs of the two physical edges at each short weight. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical.CellRegion
open private trialOrderedGuard from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick
open private trialOrderedOneGram trialOrderedReserveGram
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramWord

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

/-- The six physical inputs to the signed middle. The raw Taylor and
Gram scalar reads use the same moving label on each physical edge. -/
def ShortRawJets (q : ℕ) (c : Constants) (F : Profiles) {a b r ℓ : ℝ} {j : ℕ} (hj : 3 ≤ j)
    (ha : 0 < a) (hb : 0 < b) (hbj : b ≤ (j:ℝ)^18) (hℓ : 0 < ℓ)
    (ps : List TrialRealTaylorTerm) (hr : 1 ≤ r) (L : ℝ) (f : Amp)
    (w : Amp → ℝ → ℝ × ℝ × ℝ) (C : ℝ) : Prop :=
  let x := RadialRegistration.base c
  let jet := ShortJets q completedSectors c L f
  ∀ edge : ℝ, edge = 1 ∨ edge = 2 → ∀ hq : 1 ≤ edge,
    jet (trialStagePhysicalTaylorWick x F j hj ha hq hr ℓ hℓ (trialOrderedGuard a j) ps)
      (fun y => (w y edge).1) C ∧
    jet (trialOrderedOneGram x F j hj ha hr ℓ hℓ hq) (fun y => (w y edge).2.1) C ∧
    jet (trialOrderedReserveGram x F j hj ha hr hb hbj ℓ hℓ hq) (fun y => (w y edge).2.2) C

/-- The two Taylor and four Gram tests at a fixed stage on the
original profiles, with the physical shell dilation on their values. -/
def ShortRawStage (q : ℕ) (c : Constants) (a : ℝ) (b : ℕ → ℕ) (ℓ : ℕ → ℝ)
    (j : ℕ) (L r : ℝ) (f : Amp) (C : ℝ) : Prop :=
  ∀ (hj : 3 ≤ j) (ha : 0 < a) (hb : 0 < (b j : ℝ)) (hbj : (b j : ℝ) ≤ (j : ℝ)^18)
    (hℓ : 0 < ℓ j) (hr : 1 ≤ r),
    ShortRawJets q c trialProfiles hj ha hb hbj hℓ (trialOrderedEinsteinTerms c j) hr L f
      (fun y => newtonWickValues c a (fun k => b k) ℓ j (newtonShellLabel y L r)) C

end QG.Scalar.Fields
