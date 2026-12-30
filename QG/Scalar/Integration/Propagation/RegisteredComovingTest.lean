import QG.Scalar.Integration.Propagation.RegisteredComovingScale

/-! Volume V · Comparison. Contract the normalized comoving label twice in the actual
installed shear. The test direction carries the full label weight, including its infrared
factor. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredQuiet

open ScalarModel Boson

set_option autoImplicit false

def poly (m : ℕ) (k : Space3) := (1 + ‖k‖)^m

def ContractionPrice {c : Constants} (E : Shear c) (m : ℕ) (w : Space3 → ℝ)
    (cost : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ {L : ℝ} (hL : 0 < L) {f : Amp}, Amplitude f →
    Amplitude (weightAmp w f) →
    ∀ u d : realFrameSpace,
    frameRep d =ᵐ[volume] weightAmp (labelWeight m) (frameRep u) →
    let v := shift (dilate L f)
    |E.A v v (dilationFrame hL d)| ≤
      C * cost L / L * normAmp (weightAmp w f) ^ 2 * ‖u‖

def ShearPrice {c : Constants} (E : Shear c) (m : ℕ) : ℝ → Prop :=
  ContractionPrice E m (poly (m+2)) (fun L => scaleCost L ^ (m+3))

end QG.Scalar.Integration.RegisteredQuiet
