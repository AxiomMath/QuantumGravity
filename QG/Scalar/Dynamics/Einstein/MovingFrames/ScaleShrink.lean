import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseCentres
import QG.Scalar.Dynamics.Einstein.Opening.OpeningRadius
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSoft

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Dynamics.Einstein (openingRadius opening_radius_pos opening_radius_slow)
open private soft_stage from QG.Scalar.Dynamics.Einstein.Opening.OpeningSoft

set_option autoImplicit false

/-- Restrict the centre radii to the opening radii for a prescribed
coefficient bound, retaining the subpower reciprocal radius. -/
theorem response_shrink_radius {L r : ℕ → ℝ}
    (hr : ∀ᶠ n in atTop, 0 < r n) (shrinks : Tendsto r atTop (𝓝 0))
    (slow : subpower atTop L (fun n => (r n)⁻¹) 0) (hL : Tendsto L atTop atTop)
    (win : Canonical.RadialDelay.Windows) {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ r' : ℕ → ℝ, (∀ᶠ n in atTop, 0 < r' n) ∧ Tendsto r' atTop (𝓝 0) ∧
      subpower atTop L (fun n => (r' n)⁻¹) 0 ∧ (∀ n, r' n ≤ r n) ∧
      ∀ n, ∀ u : ℝ, |u| ≤ r' n → ∀ z : Amp, X 2 z → xNorm 2 z ≤ K * |u| →
        xNorm 1 z ^ 2 * (1 + (win.stage ((L n)^5) : ℝ)) ≤ ε := by
  let ρ := Real.sqrt ε / (1 + K)
  let cap (n : ℕ) := openingRadius win ρ (L n)
  let r' (n : ℕ) := min (r n) (cap n)
  have hρ : 0 < ρ := div_pos (Real.sqrt_pos.mpr hε) (by positivity)
  have hUpper (n : ℕ) : r' n ≤ r n := min_le_left _ _
  have hCap (n : ℕ) : r' n ≤ cap n := min_le_right _ _
  have hPos : ∀ᶠ n in atTop, 0 < r' n :=
    hr.mono fun n hn => lt_min hn (opening_radius_pos win hρ (L n))
  have hShrink : Tendsto r' atTop (𝓝 0) :=
    squeeze_zero' (hPos.mono fun _ hn => hn.le) (.of_forall hUpper) shrinks
  have hCapSlow : subpower atTop L (fun n => (cap n)⁻¹) 0 :=
    opening_radius_slow win hρ hL
  have hSlow : subpower atTop L (fun n => (r' n)⁻¹) 0 := by
    intro δ hδ
    filter_upwards [slow δ hδ, hCapSlow δ hδ] with n hr hc
    rcases le_total (r n) (cap n) with hrc | hcr
    · simpa only [r', min_eq_left hrc] using hr
    · simpa only [r', min_eq_right hcr] using hc
  refine ⟨r', hPos, hShrink, hSlow, hUpper, ?_⟩
  intro n u hu z hz hSize
  exact soft_stage (win := win) hε hK hz hSize (hu.trans (hCap n)) le_rfl

theorem ResponseJetBall.restrict {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {a : TestsAtMarks} {L r r' : ℕ → ℝ}
    {Y : ℕ → History → ℝ → Amp} (h : ResponseJetBall e a L r Y)
    (hPos : ∀ᶠ n in atTop, 0 < r' n) (hShrink : Tendsto r' atTop (𝓝 0))
    (hSlow : subpower atTop L (fun n => (r' n)⁻¹) 0) (hUpper : ∀ n, r' n ≤ r n) :
    ResponseJetBall e a L r' Y := by
  have hInterval (n : ℕ) : Icc (-r' n) (r' n) ⊆ Icc (-r n) (r n) :=
    Icc_subset_Icc (neg_le_neg (hUpper n)) (hUpper n)
  refine ⟨hPos, hShrink, hSlow, ?_⟩
  intro mark hm
  obtain ⟨hSmooth, hExact, hSecond, C, hThird, hCost⟩ := h.smooth mark hm
  refine ⟨?_, hExact, hSecond, C, ?_, ?_⟩
  · filter_upwards [hSmooth] with n hn u hu
    exact hn u (hInterval n hu)
  · filter_upwards [hThird] with n hn u hu
    exact hn u (hInterval n hu)
  · apply squeeze_zero_norm' ?_ (by simpa only [norm_zero] using hCost.norm)
    filter_upwards [hPos] with n hn
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hn.le,
      Real.norm_of_nonneg (hn.le.trans (hUpper n))]
    exact mul_le_mul_of_nonneg_left (hUpper n) (norm_nonneg _)

theorem ResponseJetBall.shrink {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {a : TestsAtMarks} {L r : ℕ → ℝ}
    {Y : ℕ → History → ℝ → Amp}
    (h : ResponseJetBall e a L r Y) (hL : Tendsto L atTop atTop)
    (win : Canonical.RadialDelay.Windows) {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ r' : ℕ → ℝ, ResponseJetBall e a L r' Y ∧ (∀ n, r' n ≤ r n) ∧
      ∀ n, ∀ u : ℝ, |u| ≤ r' n → ∀ z : Amp, X 2 z → xNorm 2 z ≤ K * |u| →
        xNorm 1 z ^ 2 * (1 + (win.stage ((L n)^5) : ℝ)) ≤ ε := by
  obtain ⟨q,hq,hq₀,hSlow,hqr,hStage⟩ :=
    response_shrink_radius h.positive h.shrinks h.slow hL win hK hε
  exact ⟨q,h.restrict hq hq₀ hSlow hqr,hqr,hStage⟩

theorem ResponseCentres.shrink {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {a : TestsAtMarks} {L r : ℕ → ℝ}
    {Y : ℕ → History → ℝ → Amp}
    (h : ResponseCentres w e a L r Y) (hL : Tendsto L atTop atTop)
    (win : Canonical.RadialDelay.Windows) {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ r' : ℕ → ℝ, ResponseCentres w e a L r' Y ∧ (∀ n, r' n ≤ r n) ∧
      ∀ n, ∀ u : ℝ, |u| ≤ r' n → ∀ z : Amp, X 2 z → xNorm 2 z ≤ K * |u| →
        xNorm 1 z ^ 2 * (1 + (win.stage ((L n)^5) : ℝ)) ≤ ε := by
  obtain ⟨q,hq,hqr,hStage⟩ := h.toResponseJetBall.shrink hL win hK hε
  exact ⟨q,⟨hq,h.quadratic,h.flight⟩,hqr,hStage⟩

end QG.Scalar.Fields
