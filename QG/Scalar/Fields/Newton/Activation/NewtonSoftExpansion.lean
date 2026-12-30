import QG.Scalar.Fields.Newton.Activation.NewtonCopyExpansion
import QG.Scalar.Fields.Newton.Activation.NewtonGramSoft

/-! The two physical copies, including the signed difference between
them and the two ordered occurrences of the first-edge sine. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical.CellRegion
open private trialOrderedHeight trialOrderedGuard from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick
open private trialOrderedOneGram trialOrderedReserveGram
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramWord

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

/-- The six physical inputs to the signed middle. The raw Taylor and
Gram values are functions of the moving label, so the same expansion
also specifies their first variations. -/
def NewtonRawJets (c : Constants) (F : Profiles) {a b r ℓ : ℝ} {j : ℕ} (hj : 3 ≤ j)
    (ha : 0 < a) (hb : 0 < b) (hbj : b ≤ (j:ℝ)^18) (hℓ : 0 < ℓ)
    (ps : List TrialRealTaylorTerm) (hr : 1 ≤ r) (L : ℝ) (f : Amp)
    (w : Amp → ℝ → ℝ × ℝ × ℝ) (C : ℝ) : Prop :=
  let x := RadialRegistration.base c
  let jet := NewtonSignedJet completedSectors c L f
  ∀ q : ℝ, q = 1 ∨ q = 2 → ∀ hq : 1 ≤ q,
    jet (trialStagePhysicalTaylorWick x F j hj ha hq hr ℓ hℓ (trialOrderedGuard a j) ps)
      (fun y => (w y q).1) C ∧
    jet (trialOrderedOneGram x F j hj ha hr ℓ hℓ hq) (fun y => (w y q).2.1) C ∧
    jet (trialOrderedReserveGram x F j hj ha hr hb hbj ℓ hℓ hq) (fun y => (w y q).2.2) C

/-- Choose the price before the polynomial selection, the onset and the
physical radius. The same three raw readings are used on both edges. -/
theorem newton_soft_expansion (c : Constants) {a A b₀ C₀ : ℝ} (ha : 0 < a) (hA : 0 < A)
    (hb₀ : 0 < b₀) (hC₀ : 0 < C₀) (j : ℕ) (hj : 3 ≤ j) (hj₄ : 4 ≤ j)
    {b : ℝ} (hb : 0 < b) (hbj : b ≤ (j : ℝ)^18) (C R : ℝ) :
    ∃ D ≥ (1 : ℝ), ∀ (σ : Comparison completedHilbert) (F : Profiles) {r ℓ L : ℝ} (hr : 1 ≤ r) (hℓ : 0 < ℓ)
      (ps : List TrialRealTaylorTerm)
      (W : TrialOrderedGramStageData (RadialRegistration.before c σ) F ha C₀ b₀ (c.mass/4800)
        hj hb hbj hℓ ps), W.controls → W.onset ≤ r → 1 ≤ L → L ≤ A*r →
      ∀ {f : Amp}, Amplitude f → (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
      Amplitude (toEnergy c f) → normAmp (weightAmp (labelWeight 322) f) ≤ R →
      L * normAmp (toEnergy c f)^2 / 4 ≤ c.mass * a * r →
      ∀ w : Amp → ℝ → ℝ × ℝ × ℝ, (∀ q, q = 1 ∨ q = 2 → |(w f q).1| ≤ (b₀*a^3)/2) →
      NewtonRawJets c F hj ha hb hbj hℓ ps hr L f w C →
      NewtonSignedJet completedSectors c L f (trialOrderedGramSoft (RadialRegistration.before c σ)
          F j hj ha hr hb hbj W.saturation W.slack ℓ hℓ ps)
        (fun y => newtonGramSoftValue W y L r (w y)) D := by
  let K := newtonJetFactor completedSectors c
  obtain ⟨B,_,copy⟩ := newton_copy_expansion c ha hA hb₀ hC₀ j hj hj₄ hb hbj C R
  let price := B + |(1/7:ℝ)| * (K * (K*B*(B+B)) * B)
  refine ⟨max 1 price, le_max_left _ _, ?_⟩
  intro σ F r ℓ L hr hℓ ps W hW paid hL hLo f hf hw he hR hNear w margin raw
  let z := fun (q : ℝ) (y : Amp) => newtonOrderedCenter c F j q r (trialOrderedHeight b) y L
  let t := fun (q : ℝ) (y : Amp) => newtonOrderedCopyValue c a j b W.saturation W.slack (z q y) (w y q)
  let sine := fun y => trialOrderedSineSymbol a (z 1 y)
  have edge (q : ℝ) (h : q = 1 ∨ q = 2) (hq : 1 ≤ q) :=
    copy σ F hq hr hℓ ps W hW paid h hL hLo hf hw he hR hNear (fun y => w y q)
      (margin q h) (raw q h hq).1 (raw q h hq).2.1 (raw q h hq).2.2
  obtain ⟨first,read⟩ := edge 1 (.inl rfl) le_rfl
  have second := (edge 2 (.inr rfl) (by norm_num)).1
  have diff := ((read.mul (first.sub second) hL).mul read hL).smul (1/7)
  have scalar : (fun y => newtonGramSoftValue W y L r (w y)) =
      t 1 + (1/7:ℝ) • (sine * (t 1 - t 2) * sine) := by
    funext y
    change t 1 y + (1/7:ℝ) * sine y ^ 2 * (t 1 y - t 2 y) = _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.sub_apply]
    ring
  rw [scalar]
  exact (first.add diff).mono (le_max_right _ _)

end QG.Scalar.Fields
