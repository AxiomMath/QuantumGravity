import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramShell

/-! The stage selects both ordered polynomials and then the physical
onset at which their full energy transfer fits under the cut headroom. -/

noncomputable section
open Set QG.Recognition
open scoped Polynomial

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open private trialOrderedHeight trialOrderedBiasCorrection trialOrderedDamping trialOrderedGuard
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

variable {c : Constants} (x : Realized c) (F : Profiles) (j : ℕ) (hj : 3 ≤ j)
  {a : ℝ} (ha : 0 < a) {b : ℝ} (hb : 0 < b) (hb' : b ≤ (j : ℝ)^18)
  (L : ℝ) (hL : 0 < L) (ps : List TrialRealTaylorTerm)

set_option maxHeartbeats 1400000 in
/-- For each selected stage one onset provides all larger radii with
both scalar jet bounds, the exact norm budget, and transfer at most one
physical unit. That unit fits strictly inside the free headroom of the
stage at every such radius. -/
theorem exists_trialOrderedGramStage_transferBudget (C₀ : ℝ) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (ϑ : Canonical.LogMass.Cutoff) (N : ℕ) (hN : ∀ p ∈ ps, p.degree ≤ N) :
    ∃ (p H : ℝ[X]) (R₀ : ℝ) (h₀ : 1 ≤ R₀), p.eval 0 = 0 ∧
      (∀ k ≤ j, ∀ t ∈ Icc (-(b₀*a^3)) (b₀*a^3),
        |iteratedDeriv k p.eval t - iteratedDeriv k id t| ≤ Real.exp (-8*(j : ℝ)^4)*b₀*a^3) ∧
      (∀ k ≤ j, ∀ t ∈ Icc (-C₀) C₀,
        |iteratedDeriv k H.eval t -
          iteratedDeriv k (fun u => Real.smoothTransition (trialOrderedHeight b*u/a^3-1)) t| ≤
            Real.exp (-8*(j : ℝ)^4)) ∧
      ∀ r : ℝ, ∀ hr : R₀ ≤ r,
        let T := trialOrderedGramSoft x F j hj ha (h₀.trans hr) hb hb' p H L hL ps
        IsSelfAdjoint T ∧ decaysOnFree x T ∧
          (∀ V : Set Space3, MeasurableSet V → Commute T (x.F.charge.P (Prod.snd ⁻¹' V))) ∧
          ‖T‖ ≤ c.mass⁻¹ ^ 2 * ((9/7 : ℝ) * ((1+|trialOrderedBiasCorrection j|+|trialOrderedDamping j|)*(2*b₀*a^3) +
            |trialOrderedGuard a j| * (4*c.mass*a)^3 + b⁻¹ * (4*c.mass*a)^3)) ∧
          TrialTransferUp x.F.energy T 1 ∧ 1 < c.mass*a*r/4 := by
  obtain ⟨p, H, hp₀, hp, hH, hspec⟩ :=
    exists_trialOrderedGramStage x F j hj ha hb hb' L hL ps C₀ hb₀ ϑ
  obtain ⟨R, hR, htransfer⟩ :=
    exists_trialOrderedGramSoft_transferThreshold x F j hj ha hb hb' p H L hL ps N hN
  let C := c.mass*a
  have hc : 0 < C := mul_pos (Real.sqrt_pos.2 (div_pos c.quantum c.gravity)) ha
  let R₀ := max R (8/C)
  have h₀ : 1 ≤ R₀ := hR.trans (le_max_left _ _)
  refine ⟨p, H, R₀, h₀, hp₀, hp, hH, ?_⟩
  intro r hr
  have h₁ := h₀.trans hr
  obtain ⟨hs, hd, hQ, hn⟩ := hspec r h₁
  refine ⟨hs, hd, hQ, hn, htransfer r h₁ ((le_max_left _ _).trans hr), ?_⟩
  have h := mul_le_mul_of_nonneg_left ((le_max_right R (8/C)).trans hr) hc.le
  rw [mul_div_cancel₀ _ hc.ne'] at h
  change 1 < C*r/4
  linarith

end QG.Scalar.Scattering
