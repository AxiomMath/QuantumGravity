import QG.Scalar.Measurements.NullFaces.Flux.FaceMasterRegularCurrent
import QG.Scalar.Measurements.NullFaces.Operators.FaceGreenInfraredAssembly
import QG.Scalar.Measurements.Area.Modular.AreaFlux
import QG.Scalar.Fields.Returns.Laws.ClosingPulse

/-! The original localized Ward row consumes the regular master form
bound and square-summed probe estimates on the same support ball. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null

open private annular_screen_everywhere from QG.Scalar.Measurements.Area.Modular.AreaFlux

/-- The canonical signed Ward row on the original label, under the
localized master lift's slotwise radial and angular bounds. -/
theorem faceWard_continuousWeight_of_master_envelopes
    {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
    {b C : ℝ} {z : Label} {D : Diamond e b z} {H : Harmonics} {positive : Bool}
    (V : Inverse H D positive C) (J : Source) (hJ : completeIn D J)
    (Z : Source → FaceMasterCauchy) (label : FaceMasterCauchy) {B R L : ℝ}
    (hR : 0 ≤ R) (hL : 0 ≤ L) (χ : ℝ → ℝ)
    (hs : ∀ j r, r ∈ Ioi (0 : ℝ) \ Ioo 0 B → label.1 j r = 0 ∧ label.2 j r = 0)
    (hχ : ∀ j r, label.1 j r ≠ 0 ∨ label.2 j r ≠ 0 → χ r = 1)
    (hGreen : ∀ v : Label, sourcePair D.g J (faceWardVariation D v) =
      c.hbar * faceMasterCauchySigma B (Z (faceWardVariation D v)) label)
    (hq : MemLp (faceMasterProfile label.1) 2 faceMasterRadialMeasure)
    (hp : MemLp (faceMasterProfile label.2) 2 faceMasterRadialMeasure)
    (a : ModeIndex → ℝ) (ha : Summable (fun j => (a j)^2)) (ha₀ : ∀ j, 0 ≤ a j)
    (hLift : ∀ v : Label, Annular (amplitude c.hbar v) →
      (∃ T : ℝ, T < 1 ∧ ∀ k, T ≤ c.hbar * ‖k‖ → amplitude c.hbar v k = 0) →
      let y := faceMasterCauchyCut χ (Z (faceWardVariation D v))
      let E := L * normAmp (toEnergy c (amplitude c.hbar v))
      (∀ j, Measurable (y.1 j)) ∧ (∀ j, Measurable (faceMasterRadialDerivative y.1 j)) ∧
      (∀ j, Measurable (y.2 j)) ∧
      (∀ j r, 0 < r →
        let d := E * (Ioo (0 : ℝ) R).indicator (fun _ => a j) r
        |y.1 j r| ≤ d ∧ |faceMasterRadialDerivative y.1 j r| ≤ d ∧
          |faceMasterCentrifugal positive y.1 j r| ≤ d ∧ |y.2 j r| ≤ d) ∧
      (∀ h : FaceMasterFormDomain positive y.1,
        faceMasterFormCoordinates h ∈ faceMasterRegularForm positive)) :
    let f := V.f (V.read J)
    let W := fun k : Space3 => 1 + (Real.sqrt (c.hbar * ‖k‖))⁻¹
    let S := Real.sqrt (‖hq.toLp _‖ ^ 2 + ‖faceMasterMomentumDual positive (hp.toLp _)‖ ^ 2)
    Amplitude (weightAmp W f) ∧
      normAmp (weightAmp W f) ≤ 2 * normAmp f + (Real.sqrt (R * ∑' j, (a j)^2) * L) * S := by
  let f := V.f (V.read J)
  let P := Real.sqrt (R * ∑' j, (a j)^2) * L
  let S := Real.sqrt (‖hq.toLp _‖ ^ 2 + ‖faceMasterMomentumDual positive (hp.toLp _)‖ ^ 2)
  have hf : Amplitude f := (V.norm (V.read J) (V.trace J hJ).1.1).1
  have hPS : 0 ≤ P * S := by dsimp [P, S]; positivity
  have hLow := faceGreen_lowWeight_of_smooth_tests c.quantum hf hPS ?_
  · exact faceGreen_continuousWeight_of_low hf hLow
  · intro u hu hUpper
    obtain ⟨v,hv⟩ := QG.Scalar.Fields.annularAmplitude_exists_label c.quantum hu (annular_screen_everywhere hu)
    let E := L * normAmp (toEnergy c u)
    let y := faceMasterCauchyCut χ (Z (faceWardVariation D v))
    have hLiftV := hLift v (hv.symm ▸ hu) (hv.symm ▸ hUpper)
    change (∀ j, Measurable (y.1 j)) ∧ (∀ j, Measurable (faceMasterRadialDerivative y.1 j)) ∧
      (∀ j, Measurable (y.2 j)) ∧ _ at hLiftV
    rw [hv] at hLiftV
    obtain ⟨hy,hdy,hpy,hEnv,hReg⟩ := hLiftV
    have hE : 0 ≤ E := mul_nonneg hL (Real.sqrt_nonneg _)
    obtain ⟨hY,hpY,hYN⟩ := faceMasterOrderOne_of_envelopes positive y hR hE a ha ha₀ hy hdy hpy hEnv
    have hCurrent := faceMasterCauchySigma_orderOne hY (hReg hY) hpY hq hp hs
    have hRow := faceWard_localizedGreen V J hJ v (Filter.EventuallyEq.of_eq hv)
      B χ (Z (faceWardVariation D v)) label hχ (hGreen v)
    have hFinal := hCurrent.trans (mul_le_mul_of_nonneg_right hYN (Real.sqrt_nonneg _))
    change |faceMasterCauchySigma B y label| ≤ (2 * Real.sqrt (R * ∑' j, (a j)^2)) * E * S at hFinal
    rw [show faceMasterCauchySigma B y label = 2 * (pairAmp u f).im from hRow.symm,
      abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at hFinal
    change |(pairAmp u f).im| ≤ P * S * normAmp (toEnergy c u)
    dsimp only [E, P] at hFinal ⊢
    nlinarith only [hFinal]

end QG.Scalar.Laboratory
