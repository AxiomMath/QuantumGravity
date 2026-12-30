import QG.Scalar.Fields.Newton.Angular.HighDirectionalLinear
import QG.Scalar.Fields.Newton.Angular.HighLowCenterGram
import QG.Scalar.Fields.Newton.Angular.HighLowGram
import QG.Scalar.Fields.Newton.Angular.HighLowLine
import QG.Scalar.Fields.Newton.Angular.HighWindowOperators
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalEdge

/-! Low-frequency line jets for both removal Grams of the physical edge. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Laboratory Scattering Canonical.CellRegion Geometry.Dirichlet
open private weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private positionBump_abs_le_one positionBump_compactSupport
  from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
open private pullback_measurable from QG.Scalar.Fields.Newton.Angular.HighWindowOperators

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private abbrev E := ↥freeSpace

/-- Along an infrared direction at the undilated base point, the two Gram
values and their derivatives have the same weak sextic budget. The reserve
component retains its reciprocal height. -/
theorem high_low_edge_gram (c : Constants) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a : ℝ} {j : ℕ} (hj : 3 ≤ j) {b : ℝ} (hb : 0 < b) (hbj : b ≤ (j : ℝ)^18)
        {ℓ : ℝ} (hℓ : 0 < ℓ) {q : ℝ}, 1 ≤ q →
      ∀ {s : ℝ} (hs : 1 ≤ s), s ≤ ℓ →
      ∀ {y v : Amp} {d t u α : ℝ}, X 2 y → 0 < d → weakNorm (newtonPoint y) ≤ d →
        Amplitude (weightAmp newtonInverseFrequency y) →
        normAmp (weightAmp newtonInverseFrequency y) ≤ t →
        u ∈ Ioc (0 : ℝ) 1 → X 2 v → (∀ k : Space3, u ≤ ‖k‖ → v k = 0) → 0 ≤ α →
        α * t * Real.sqrt u * normAmp v ≤ d ^ 2 →
        let e := fun z => newtonPhysicalEdge c a hj hb hbj hℓ
          (newtonPhaseDilation (zero_lt_one.trans_le hs) z) q
        HighDirectionalJets 1 (0 : ℝ) (highLowDirection (α • newtonPoint v)) 0
          (fun z => (e (newtonPoint y + z)).2.1) (C * (s*d^2)^3) ∧
        HighDirectionalJets 1 (0 : ℝ) (highLowDirection (α • newtonPoint v)) 0
          (fun z => (e (newtonPoint y + z)).2.2) (C * (s*d^2)^3 * b⁻¹) := by
  obtain ⟨G, hG, hGram⟩ := high_gram_weak
  obtain ⟨J, hJ, hPosition⟩ := high_low_gram
  obtain ⟨K, hK, hCenter⟩ := high_low_center_gram
  obtain ⟨_, _, hWindow⟩ := high_low_window
  let C := max G (K * (1 + J))
  refine ⟨C, hG.trans_le (le_max_left _ _), ?_⟩
  intro a j hj b hb hbj ℓ hℓ q hq s hs hsℓ y v d t u α hy hd hyWeak hyW ht
    hu hv hSupport hα hBudget e
  let hs₀ := zero_lt_one.trans_le hs
  have hWidth := (one_le_div hs₀).mpr hsℓ
  let Z := highWindowOperators c trialProfiles j hj hq ℓ hℓ hs₀
  let Z₀ := newtonEdgeOperators c trialProfiles j hj hq ℓ hℓ
  let x := newtonPoint y
  let wv := α • newtonPoint v
  obtain ⟨hθ, hθ₁, hθR, hθ', hθ'₁, _⟩ :=
    high_window_taper_hypotheses c trialProfiles j hj hq hs₀
  obtain ⟨_, _, _, _, hLoc⟩ := hWindow Z hWidth hθ hθ₁ hθR hθ' hθ'₁ hy
  have hWeak (p : Space3) : weakNorm (Z.localize p x) ≤ d :=
    (hLoc p).2.1.trans hyWeak
  have hvNorm : 0 ≤ normAmp v := Real.sqrt_nonneg _
  have hD : 0 ≤ normAmp (weightAmp newtonInverseFrequency y) := Real.sqrt_nonneg _
  have hGramBudget : 0 ≤ d ^ 6 := by positivity
  have gram {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hW : ∀ k, |w k| ≤ M) :
      HighDirectionalJets 1 (0 : ℝ) (highLowDirection wv) 0
        (fun z => newtonCenterGram Z₀ hw hW (newtonPhaseDilation hs₀ (x + z)))
        (C * (s*d^2)^3 * M) := by
    have hM := (abs_nonneg _).trans (hW 0)
    have hm := pullback_measurable s hw
    have hm' (k : Space3) := hW (s⁻¹ • k)
    let g := newtonCenterGram Z hm hm'
    obtain ⟨hf, hf₁, hJet, hLocal⟩ :=
      hPosition Z hWidth hθ hθ₁ hθR hθ' hθ'₁ hm hm' hy hd hyWeak
    have hDerivative := hCenter Z hWidth hθ hθ₁ hθR hθ' hθ'₁
      hJ hu hd hy hyWeak hyW hv hSupport hWeak hm hm' hf hf₁ hJet hLocal
    have hSmooth : ContDiff ℝ ∞ g :=
      contDiff_iff_contDiffAt.mpr fun p =>
        (newtonCenterGram_analyticAt Z hm hm' (trialPositionBump_contDiff 2)
          positionBump_compactSupport positionBump_abs_le_one
          hWidth hθ hθ₁ hθR hθ' hθ'₁ p).contDiffAt
    have hValue : |g x| ≤ C * M * d ^ 6 :=
      (hGram Z hWidth hθ hθ₁ hθR hθ' hθ'₁ hm hm' x hyWeak).1.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hM) hGramBudget)
    have hSlope : |fderiv ℝ g x wv| ≤ C * M * d ^ 6 := by
      dsimp only [wv]
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg hα]
      calc
        _ ≤ α * (K * (1 + J) * M * d ^ 4 *
            normAmp (weightAmp newtonInverseFrequency y) * Real.sqrt u * normAmp v) :=
          mul_le_mul_of_nonneg_left hDerivative hα
        _ = K * (1 + J) * M * d ^ 4 *
            (α * normAmp (weightAmp newtonInverseFrequency y) * Real.sqrt u * normAmp v) := by ring
        _ ≤ K * (1 + J) * M * d ^ 4 * (α * t * Real.sqrt u * normAmp v) := by gcongr
        _ ≤ K * (1 + J) * M * d ^ 4 * d ^ 2 :=
          mul_le_mul_of_nonneg_left hBudget (by positivity)
        _ = K * (1 + J) * M * d ^ 6 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hM) hGramBudget
    have hJets : HighDirectionalJets 1 (0 : ℝ) (highLowDirection wv) 0
        (fun z => g (x + z)) (C * M * d ^ 6) :=
      high_low_line.mpr ⟨hSmooth, hValue, hSlope⟩
    have hDilate : (fun z : E => newtonCenterGram Z₀ hw hW (newtonPhaseDilation hs₀ (x + z))) =
        fun z => s ^ 3 * g (x + z) :=
      funext fun z => high_window_center_gram_dilation c trialProfiles j hj hq ℓ hℓ hs₀ hw hW (x + z)
    rw [hDilate]
    exact (hJets.const_mul (s ^ 3)).mono (le_of_eq (by
      rw [abs_of_nonneg (by positivity : 0 ≤ s ^ 3)]
      ring))
  simp only [e, newtonPhysicalEdge, dite_eq_left hq]
  refine ⟨?_, gram _ _⟩
  simpa only [mul_one] using
    gram (w := fun _ => 1) (M := 1) measurable_const (fun _ => abs_one.le)

end QG.Scalar.Fields
