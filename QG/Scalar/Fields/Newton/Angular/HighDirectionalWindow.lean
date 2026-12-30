import QG.Scalar.Fields.Newton.Angular.HighCenterWeak
import QG.Scalar.Fields.Newton.Angular.HighGramWeak
import QG.Scalar.Fields.Newton.Angular.HighDirectionalSeries
import QG.Scalar.Fields.Newton.Angular.HighDirectionalLinear
import QG.Scalar.Fields.Newton.Angular.HighWindowOperators
import QG.Scalar.Laboratory.Newton.Flow.NewtonMassIncrements
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalEdge

/-! The two weak tests of the normalized centre mass and both Grams.
The estimates retain the weak radius before undoing the dilation.
The constant is independent of the displacement, height and width. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory Scattering Canonical.CellRegion Geometry.Dirichlet
open private weakNorm weakNorm_nonneg from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private positionBump_abs_le_one positionBump_compactSupport
  from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
open private center_increments from QG.Scalar.Laboratory.Newton.Flow.NewtonMassIncrements
open private pullback_measurable from QG.Scalar.Fields.Newton.Angular.HighWindowOperators
open private trialOmega_continuous from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicTaylor

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private abbrev E := ↥freeSpace

variable (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- On either selected lower edge the biased Taylor mass gains the
strong radius and the removal Gram gains the reciprocal reserve index. -/
theorem high_directional_window (c : Constants) (k : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ {a : ℝ} {j : ℕ} (hj : 3 ≤ j) {b : ℝ} (hb : 0 < b) (hbj : b ≤ (j : ℝ)^18)
        {ℓ : ℝ} (hℓ : 0 < ℓ) {q : ℝ}, 1 ≤ q →
      ∀ {s : ℝ} (hs : 1 ≤ s), s ≤ ℓ →
      ∀ (T : P →L[ℝ] E) {d t : ℝ}, trialOrderedStageBeta a j ≤ t → t ≤ r →
        (∀ z, ‖z‖ ≤ 12 → weakNorm (T z) ≤ d) →
        (∀ z, ‖z‖ ≤ 12 → ‖T z‖ ≤ t) →
      ∀ u, ‖u‖ ≤ 1 →
        let e := fun z => newtonPhysicalEdge c a hj hb hbj hℓ
          (newtonPhaseDilation (zero_lt_one.trans_le hs) z) q
        HighDirectionalJets k u T d (fun z => (e z).1) (C * (s*d^2)^3 * t) ∧
        HighDirectionalJets k u T d (fun z => (e z).2.1) (C * (s*d^2)^3) ∧
        HighDirectionalJets k u T d (fun z => (e z).2.2) (C * (s*d^2)^3 * b⁻¹) := by
  obtain ⟨J,hJ,hSeries⟩ := high_directional_series P k
  obtain ⟨r,H,hr,hH,hMass⟩ := high_center_weak c
  obtain ⟨G,hG,hGram⟩ := high_gram_weak
  let C := J * max H G
  refine ⟨r,C,hr,mul_pos hJ (hH.trans_le (le_max_left _ _)),?_⟩
  intro a j hj b hb hbj ℓ hℓ q hq s hs hWidth T d t hβ ht hD hT u hu e
  let β := trialOrderedStageBeta a j
  have hβ₀ : 0 ≤ β := mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  have ht₀ := hβ₀.trans hβ
  have hs₀ := zero_lt_one.trans_le hs
  have hA := (one_le_div hs₀).mpr hWidth
  let Z := highWindowOperators c trialProfiles j hj hq ℓ hℓ hs₀
  let Z₀ := newtonEdgeOperators c trialProfiles j hj hq ℓ hℓ
  obtain ⟨hθ,hθ₁,hθR,hθ',hθ'₁,_⟩ :=
    high_window_taper_hypotheses c trialProfiles j hj hq hs₀
  have hCoef := center_increments Z c β (trialPositionBump_contDiff 2)
    positionBump_compactSupport positionBump_abs_le_one hA hθ hθ₁ hθR hθ' hθ'₁
  have hTaylor := hSeries hCoef T (C := H*t*d^4) (by positivity) hD
    (fun n z hz => hMass Z hA hθ hθ₁ hθR hθ' hθ'₁ n (T z)
      hβ₀ hβ (hT z hz) ht (hD z hz)) (j^4-2) u hu
  have hScale {K M : ℝ} (hK : K ≤ max H G) (hM : 0 ≤ M) :
      |s^3| * (J * (K * M * d^4 * d^2)) ≤ C * (s*d^2)^3 * M := by
    rw [abs_of_pos (by positivity : 0 < s^3)]
    calc
      _ = J * K * (s*d^2)^3 * M := by ring
      _ ≤ _ := by unfold C; gcongr
  have gram {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hW : ∀ k, |w k| ≤ M) :
      HighDirectionalJets k u T d (fun z => newtonCenterGram Z₀ hw hW
        (newtonPhaseDilation hs₀ z)) (C * (s*d^2)^3 * M) := by
    have hM := (abs_nonneg _).trans (hW 0)
    have hm := pullback_measurable s hw
    have hm' (k : Space3) := hW (s⁻¹ • k)
    have hI := high_gram_increments Z hA hθ hθ₁ hθR hθ' hθ'₁ hm hm'
    have hg := hSeries hI T (C := G*M*d^4) (by positivity) hD
      (fun _ z hz => (hGram Z hA hθ hθ₁ hθR hθ' hθ'₁ hm hm' (T z) (hD z hz)).2)
      0 u hu
    rw [funext (high_window_center_gram_dilation c trialProfiles j hj hq ℓ hℓ hs₀ hw hW)]
    exact (hg.const_mul (s^3)).mono (hScale (le_max_right _ _) hM)
  simp only [e,newtonPhysicalEdge,dite_eq_left hq]
  refine ⟨?_,?_,gram _ _⟩
  · rw [funext (high_window_center_mass_dilation c trialProfiles j hj hq ℓ hℓ hs (j^4-2) β)]
    exact (hTaylor.const_mul (s^3)).mono (hScale (le_max_left _ _) ht₀)
  · simpa only [mul_one] using gram (w := fun _ => 1) (M := 1) measurable_const
      (fun _ => abs_one.le)

end QG.Scalar.Fields
