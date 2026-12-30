import QG.Scalar.Fields.Newton.Activation.ShortGateExpansion
import QG.Scalar.Fields.Newton.Activation.ShortJetSoftCopy
import QG.Scalar.Fields.Newton.Activation.NewtonOrderedCopy
import QG.Scalar.Fields.Newton.Activation.NewtonSlackSpectral

/-! The weighted Taylor estimate through the two polynomials of a
single physical copy, including the Planck conversion factors. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical.CellRegion
open private trialOrderedHeight trialOrderedBiasCorrection trialOrderedDamping trialOrderedGuard
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick
open private trialOrderedOneGram trialOrderedReserveGram
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramWord

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

/-- The raw Taylor and both raw Gram expansions suffice for the biased,
saturated copy and the sine used outside it. The price is selected before
the dyadic radius, the lower edge and the column. -/
theorem short_copy_expansion (k : ℕ) (c : Constants) {a A b₀ C₀ : ℝ} (ha : 0 < a) (hA : 0 < A)
    (hb₀ : 0 < b₀) (hC₀ : 0 < C₀) (j : ℕ) (hj : 3 ≤ j) (hk : k+1 ≤ j)
    {b : ℝ} (hb : 0 < b) (hbj : b ≤ (j : ℝ)^18) (C R : ℝ) :
    ∃ D ≥ (1 : ℝ), ∀ (σ : Comparison completedHilbert) (F : Profiles) {q r ℓ L : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r) (hℓ : 0 < ℓ)
      (ps : List TrialRealTaylorTerm)
      (W : TrialOrderedGramStageData (RadialRegistration.before c σ) F ha C₀ b₀ (c.mass/4800)
        hj hb hbj hℓ ps), W.controls → W.onset ≤ r → (q = 1 ∨ q = 2) →
      1 ≤ L → L ≤ A*r → ∀ {f : Amp}, Amplitude f →
      (∀ k, Amplitude (weightAmp (labelWeight k) f)) → Amplitude (toEnergy c f) →
      normAmp (weightAmp (labelWeight (shortOrder k)) f) ≤ R →
      L * normAmp (toEnergy c f)^2 / 4 ≤ c.mass * a * r →
      ∀ w : Amp → ℝ × ℝ × ℝ, |(w f).1| ≤ (b₀*a^3)/2 →
      let p := W.saturation
      let H := W.slack
      let x := RadialRegistration.before c σ
      let h := trialOrderedHeight b
      let z := fun y => newtonOrderedCenter c F j q r h y L
      let jet := ShortJets k completedSectors c L f
      jet (trialStagePhysicalTaylorWick x F j hj ha hq hr ℓ hℓ (trialOrderedGuard a j) ps)
        (fun y => (w y).1) C →
      jet (trialOrderedOneGram x F j hj ha hr ℓ hℓ hq) (fun y => (w y).2.1) C →
      jet (trialOrderedReserveGram x F j hj ha hr hb hbj ℓ hℓ hq) (fun y => (w y).2.2) C →
      jet (trialOrderedGramCopy x F j hj ha hr hb hbj p H ℓ hℓ ps hq)
        (fun y => newtonOrderedCopyValue c a j b p H (z y) (w y)) D ∧
      jet (trialOrderedRead x F j q r h (trialOrderedSineSymbol a) 1)
        (fun y => trialOrderedSineSymbol a (z y)) D := by
  let S := completedSectors
  let α := 1 - 3 * Real.exp (-(j : ℝ))
  let ht := trialOrderedHeight b
  have hHeight : 1 ≤ ht := (by norm_num : (1 : ℝ) ≤ 4).trans (le_max_left _ _)
  obtain ⟨B,hB,read⟩ := short_ordered_expansion c k ha hA hHeight R
  let d := b₀*a^3
  have hd : 0 < d := mul_pos hb₀ (pow_pos ha _)
  obtain ⟨M,hM,budget⟩ := short_polynomial_budget (k+1) id contDiff_id d
  obtain ⟨P,_,saturate⟩ := short_jet_taylor k S c hd (by linarith : 0 ≤ M) C
  let N := |α| * P
  obtain ⟨G,_,gate⟩ := short_gate_expansion k c a ht hC₀ (|c.mass⁻¹ ^ 3| * N) B
  let U := max (max N G) (max B C)
  have hN : N ≤ U := (le_max_left _ _).trans (le_max_left _ _)
  have hG : G ≤ U := (le_max_right _ _).trans (le_max_left _ _)
  have hBU : B ≤ U := (le_max_left _ _).trans (le_max_right _ _)
  have hC : C ≤ U := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Z,_,copy⟩ := short_jet_softCopy k S c (trialOrderedBiasCorrection j)
    (trialOrderedDamping j) (trialOrderedGuard a j) U
  refine ⟨max B (|c.mass⁻¹ ^ 2| * Z), hB.trans (le_max_left _ _), ?_⟩
  intro σ F q r ℓ L hq hr hℓ ps W hW paid edge hL hScale f hf hw he hR hNear w hVal
    p H x h z jet hT h₀ hν
  obtain ⟨sine,cosine,defect,sub,len⟩ :=
    read F j q (zero_lt_one.trans_le hr) hL hScale hf hw he hR hNear
  obtain ⟨_,_,measured⟩ := newton_ordered_value (x := x) S rfl ha
  have hv := movingCorePower_graph (S.fock c.hbar).energy 1 0
  rw [Nat.cast_one] at hv
  have hZ : ‖z f‖ ≤ 16*a := (measured F j q r h (zero_lt_one.trans_le hr) hHeight
    hL hf hw he hNear hv).1
  obtain ⟨hAdj,hNorm,hScalar⟩ := newton_slack_spectral W hW hC₀ hb₀ edge hq paid hZ hVal
  obtain ⟨⟨hSize,_⟩,_,slackRange,D,_,hSat,hWick⟩ := hW
  have hEx : Real.exp (-8*(j:ℝ)^4)*b₀*a^3 ≤ 1 := by
    rw [mul_assoc]
    exact (mul_le_of_le_one_left hd.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)))).trans hSize
  have sat := saturate p hL hT
    (trialStagePhysicalTaylorWick_spec x F j hj ha hq hr ℓ hℓ (trialOrderedGuard a j) ps
      (trialPhysicalLogCutoff c)).1
    (hWick q edge hq r paid) (hVal.trans (half_le_self hd.le)) (.inr hVal)
    (fun s hs => (hSat s hs).trans (by linarith only [hM, hSize]))
    (budget p j hk fun k hk t ht => (W.saturation_jets k hk t ht).trans hEx)
  have mass := sat.smul α
  have slack := gate F j q r H hk hL (mass.smul (c.mass⁻¹ ^ 3))
    hAdj hNorm hScalar slackRange W.slack_jets sine cosine defect len
  have value := copy hL (mass.mono hN) (slack.mono hG) (sub.mono hBU) (h₀.mono hC) (hν.mono hC)
  refine ⟨?_, sine.mono (le_max_left _ _)⟩
  rw [trialOrderedGramCopy, trialOrderedEnergyCopy_eq]
  exact (value.smul (c.mass⁻¹ ^ 2)).mono (le_max_right _ _)

end QG.Scalar.Fields
