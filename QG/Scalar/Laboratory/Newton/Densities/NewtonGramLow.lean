import QG.Scalar.Laboratory.Newton.Densities.NewtonGramLowIntegral
import QG.Scalar.Laboratory.Newton.Densities.NewtonScaledEdge

/-! The integrated low-frequency first variation for the installed lower edge. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Boson Scattering Fields Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open private edgeTaper_measurable edgePrimeTaper_measurable edgeTaper_zero from
  QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- The weighted Gram's first variation at the installed edge gains the square
root of the test cutoff, uniformly on a strong ball and over the edge parameters. -/
theorem newton_gram_low (c : Constants) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ (F : Profiles) (j : ℕ) (hj : 3 ≤ j) {q : ℝ} (hq : 1 ≤ q)
        (ℓ : ℝ) (hℓ : 0 < ℓ), 1 ≤ ℓ →
      let L := newtonEdgeOperators c F j hj hq ℓ hℓ
      ∀ {u : ℝ}, u ∈ Ioc (0 : ℝ) 1 → ∀ {y v : Amp}, X 2 y →
        Amplitude (weightAmp newtonInverseFrequency y) →
        X 2 v → (∀ k, u ≤ ‖k‖ → v k = 0) →
      ‖newtonPoint y‖ ≤ r → ∀ {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hwC : ∀ k, |w k| ≤ M),
        |fderiv ℝ (newtonCenterGram L hw hwC) (newtonPoint y) (newtonPoint v)| ≤
          C * M * normAmp (weightAmp newtonInverseFrequency y) * Real.sqrt u * normAmp v := by
  obtain ⟨r, J, hr, _, hJ, hEdge⟩ := newton_scaled_edge c (s := 1) zero_lt_one
  obtain ⟨K, hK, hIntegral⟩ := newton_gram_low_integral
  refine ⟨r, K * J, hr, mul_pos hK (zero_lt_one.trans_le hJ), ?_⟩
  intro F j hj q hq ℓ hℓ hℓ₁ L u hu y v hy hyW hv hSupport hyBall w M hw hwC
  obtain ⟨hyWeak, hz, _, hGram⟩ := hEdge F j hj hq ℓ hℓ hℓ₁ hy hyBall
  obtain ⟨hd₁, hd₂, hd⟩ := hGram hw hwC
  exact hIntegral L hℓ₁ (edgeTaper_measurable c F j)
    (fun k => trialThetaAtLowerEdge_range F j q (omega c 1 k)) (edgeTaper_zero c F j hj hq)
    (edgePrimeTaper_measurable c j) (fun k => trialPrimeThetaAtLowerEdge_range j q (omega c 1 k))
    hJ hu hy hyWeak hyW hv hSupport (fun b => (hz b).1) hw hwC hd₁ hd₂ hd

end QG.Scalar.Laboratory
