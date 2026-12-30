import QG.Scalar.Fields.Newton.Spin.HighRawJet
import QG.Scalar.Fields.Newton.Spin.NewtonWickCost
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramWord

/-! Common prices for the six physical raw jets at the two lower edges. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical.CellRegion
open private trialOrderedGuard from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick
open private trialOrderedOneGram trialOrderedReserveGram
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramWord

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

private theorem high_raw_band_mono {H : Hilbert} {S : Sectors H} {c : Constants} {q : ℕ}
    {d d' K K' : ℝ} {A : ℝ → Module.End ℂ (movingEnergyCore (S.jointEnergy c.hbar 1))}
    (h : HighSpinBand S c q d K A) (hd : d ≤ d') (hK : K ≤ K') :
    HighSpinBand S c q d' K' A := by
  refine ⟨h.continuous, h.symmetric, ?_⟩
  intro s G hG b hb v hv
  obtain ⟨hP, hN⟩ := h.cap s G hG b hb v hv
  refine ⟨high_cap_mono (add_le_add_right hd b) hP, hN.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg _)) (norm_nonneg _)

/-- Increasing every price also enlarges the common transfer width at order zero. -/
theorem HighRawJet.mono {c : Constants} {a L r : ℝ} {f : ℝ → Amp}
    {T : Op completedHilbert} {t : Amp → ℝ} {B B' : ℕ → ℝ}
    (h : HighRawJet c a L r f T t B) (hB : ∀ p, B p ≤ B' p) :
    HighRawJet c a L r f T t B' := by
  obtain ⟨N, hN, Z, hZ, hT, A, hA, hVar, hSecond, hZero, hAt⟩ := h
  refine ⟨N, hN.trans (hB 0), Z, hZ.trans (hB 0), hT, A,
    fun q => high_raw_band_mono (hA q) (hB 0) (hB 0), hVar, hSecond, hZero, ?_⟩
  intro s V
  obtain ⟨hValue, h₀, ⟨D, hLine, hD⟩, hAct⟩ := hAt s
  exact ⟨hValue.trans (hB 0), h₀, ⟨D, hLine.mono (hB 321),
    fun p => (hD p).trans (hB p)⟩, hAct⟩

/-- At each of the two physical edges the Taylor operator, unit Gram and
reserve Gram have jets for the same moving curve and the same prices. -/
def HighRawJets (c : Constants) (F : Profiles) {a b r ℓ : ℝ} {j : ℕ} (hj : 3 ≤ j)
    (ha : 0 < a) (hb : 0 < b) (hbj : b ≤ (j:ℝ)^18) (hℓ : 0 < ℓ)
    (ps : List TrialRealTaylorTerm) (hr : 1 ≤ r) (L : ℝ) (f : ℝ → Amp)
    (w : Amp → ℝ → ℝ × ℝ × ℝ) (B : ℕ → ℝ) : Prop :=
  let x := RadialRegistration.base c
  let jet := HighRawJet c a L r f
  ∀ edge : ℝ, edge = 1 ∨ edge = 2 → ∀ hq : 1 ≤ edge,
    jet (trialStagePhysicalTaylorWick x F j hj ha hq hr ℓ hℓ (trialOrderedGuard a j) ps)
      (fun y => (w y edge).1) B ∧
    jet (trialOrderedOneGram x F j hj ha hr ℓ hℓ hq) (fun y => (w y edge).2.1) B ∧
    jet (trialOrderedReserveGram x F j hj ha hr hb hbj ℓ hℓ hq) (fun y => (w y edge).2.2) B

/-- The six jets for the installed profiles at a fixed stage, with the
physical shell dilation applied to every scalar value. -/
def HighRawStage (c : Constants) (a : ℝ) (b : ℕ → ℕ) (ℓ : ℕ → ℝ)
    (j : ℕ) (L r : ℝ) (f : ℝ → Amp) (B : ℕ → ℝ) : Prop :=
  ∀ (hj : 3 ≤ j) (ha : 0 < a) (hb : 0 < (b j : ℝ)) (hbj : (b j : ℝ) ≤ (j:ℝ)^18)
    (hℓ : 0 < ℓ j) (hr : 1 ≤ r),
    HighRawJets c trialProfiles hj ha hb hbj hℓ (trialOrderedEinsteinTerms c j) hr L f
      (fun y => newtonWickValues c a (fun k => b k) ℓ j (newtonShellLabel y L r)) B

end QG.Scalar.Fields
