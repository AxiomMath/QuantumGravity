import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramSelection

/-! Retain the saturation and slack controls on the selected physical Gram stages. -/

noncomputable section
open Filter Set QG.Recognition
open scoped Polynomial Topology

namespace QG.Scalar.Scattering

open ScalarModel Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open QG.Scalar.Fields
open private trialOrderedHeight trialOrderedGuard
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

/-- Scalar range and physical Wick norm controls for the polynomials
stored in one ordered Gram stage. -/
def TrialOrderedGramStageData.controls {c : Constants} {x : Realized c}
    {F : Profiles} {a : ℝ} {ha : 0 < a} {C₀ b₀ ε : ℝ}
    {j : ℕ} {hj : 3 ≤ j} {b : ℝ} {hb : 0 < b} {hbj : b ≤ (j : ℝ)^18}
    {L : ℝ} {hL : 0 < L} {ps : List TrialRealTaylorTerm}
    (S : TrialOrderedGramStageData x F ha C₀ b₀ ε hj hb hbj hL ps) : Prop :=
  (b₀*a^3 ≤ 1 ∧ b₀ = c.mass^2 * ε / 48) ∧
    (0 < C₀ → c.mass⁻¹ ^ 3 * (2*(b₀*a^3)) + (16*a)^2*(33*a) ≤ C₀) ∧
    (∀ t ∈ Icc (-C₀) C₀, S.slack.eval t ∈ Icc (0 : ℝ) 1) ∧
    ∃ C : ℝ, b₀*a^3 ≤ C ∧
      (∀ t ∈ Icc (-C) C, |S.saturation.eval t| ≤ 2*(b₀*a^3)) ∧
      (∀ q : ℝ, (q = 1 ∨ q = 2) → ∀ hq : 1 ≤ q, ∀ r : ℝ, ∀ hr : S.onset ≤ r,
        ‖trialStagePhysicalTaylorWick x F j hj ha hq (S.onset_le.trans hr) L hL
          (trialOrderedGuard a j) ps‖ ≤ C)

set_option maxHeartbeats 1400000 in
/-- Choose the stage family with controls for its actual polynomials,
uniformly over every subsequent radius of each stage. -/
theorem exists_controlledGramStageFamily {c : Constants} (x : Realized c)
    (F : Profiles) (C₀ : ℝ) (ϑ : Canonical.LogMass.Cutoff) {ε : ℝ} (hε : 0 < ε) :
    ∃ b₀ > 0, ∃ a₀ > 0, ∃ bmin > 0,
      ∀ {a : ℝ} (ha : 0 < a), a ≤ a₀ →
      ∀ (b L : ℕ → ℝ) (ps : ℕ → List TrialRealTaylorTerm) (J : ℕ),
      ∀ (hJ : 3 ≤ J) (hb : ∀ j ≥ J, 0 < b j) (_hmin : ∀ j ≥ J, bmin ≤ b j)
        (hbj : ∀ j ≥ J, b j ≤ (j : ℝ)^18) (hL : ∀ j ≥ J, 0 < L j),
      ∃ S : (∀ j : {j : ℕ // J ≤ j},
        TrialOrderedGramStageData x F ha C₀ b₀ ε (hJ.trans j.property)
          (hb j j.property) (hbj j j.property) (hL j j.property) (ps j)),
        ∀ j, (S j).controls := by
  obtain ⟨b₀, hb₀, a₀, ha₀, bmin, hbmin, hbfix, hbudget⟩ :=
    exists_trialOrderedEnergy_smallBudget c hε
  have hmass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  let cost (a : ℝ) := 2*(b₀*a^3) + c.mass⁻¹ ^ 3 * (2*(b₀*a^3)) + (16*a)^2*(33*a)
  let cap := if 0 < C₀ then min 1 C₀ else 1
  have hcap : 0 < cap := by
    by_cases h : 0 < C₀ <;> simp [cap, h]
  have hcont : Continuous cost := by unfold cost; fun_prop
  have hzero : cost 0 < cap := by simpa [cost] using hcap
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp
    (hcont.continuousAt.eventually (gt_mem_nhds hzero))
  refine ⟨b₀, hb₀, min a₀ (δ/2), lt_min ha₀ (half_pos hδ), bmin, hbmin, ?_⟩
  intro a ha ha' b L ps J hJ hb hmin hbj hL
  have hsmall : cost a ≤ cap := by
    apply le_of_lt (hnear ?_)
    rw [Real.dist_eq, sub_zero, abs_of_pos ha]
    exact (ha'.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
  have hcap_le : cap ≤ 1 := by
    by_cases h : 0 < C₀ <;> simp [cap, h]
  have hD : b₀*a^3 ≤ 1 := by
    have h := hsmall.trans hcap_le
    have hrem : 0 ≤ (16*a)^2*(33*a) := by positivity
    have hna : 0 ≤ b₀*a^3 := by positivity
    have hu : 0 ≤ c.mass⁻¹ ^ 3 * (2*(b₀*a^3)) := by positivity
    dsimp only [cost] at h
    linarith only [h, hna, hu, hrem]
  have hcap_fit (h : 0 < C₀) :
      c.mass⁻¹ ^ 3 * (2*(b₀*a^3)) + (16*a)^2*(33*a) ≤ C₀ :=
    (add_le_add (le_add_of_nonneg_left (by positivity : 0 ≤ 2*(b₀*a^3))) le_rfl).trans
      (hsmall.trans (by simp [cap, h]))
  classical
  have hStage (j : {j : ℕ // J ≤ j}) :
      ∃ S : TrialOrderedGramStageData x F ha C₀ b₀ ε (hJ.trans j.property)
        (hb j j.property) (hbj j j.property) (hL j j.property) (ps j), S.controls := by
    have hj := hJ.trans j.property
    obtain ⟨C, p, hC, hp₀, hp, hpJet, hRow⟩ :=
      exists_trialOrderedMass_saturation x F j hj ha (L j) (hL j j.property)
        (trialOrderedGuard a j) (ps j) hb₀
    let D := 2*b₀*a^3
    let B := max C₀ (c.mass⁻¹ ^ 3 * D + trialOrderedLengthBound (trialOrderedHeight (b j)) a)
    have hD₀ : 0 ≤ D := by dsimp only [D]; positivity
    have hDB : c.mass⁻¹ ^ 3 * D + trialOrderedLengthBound (trialOrderedHeight (b j)) a ≤ B :=
      le_max_right _ _
    have hB : 0 ≤ B := by
      unfold trialOrderedLengthBound at hDB
      exact (add_nonneg (mul_nonneg (by positivity) hD₀) (by positivity)).trans hDB
    have hBand : Icc (-C₀) C₀ ⊆ Icc (-B) B :=
      Icc_subset_Icc (neg_le_neg (le_max_left _ _)) (le_max_left _ _)
    obtain ⟨H, hH, hHJet⟩ :=
      @movingOrderedWait_exists_slack_polynomial j B _ a (trialOrderedHeight (b j))
        hB (Real.exp_pos (-8*(j : ℝ)^4))
    let N := ((ps j).map TrialRealTaylorTerm.degree).sum
    have hN (t : TrialRealTaylorTerm) (ht : t ∈ ps j) : t.degree ≤ N :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨t, ht, rfl⟩)
    obtain ⟨R, hR, htransfer⟩ :=
      exists_trialOrderedGramSoft_transferThreshold x F j hj ha (hb j j.property)
        (hbj j j.property) p H (L j) (hL j j.property) (ps j) N hN
    let m := c.mass*a
    have hm : 0 < m := mul_pos (Real.sqrt_pos.2 (div_pos c.quantum c.gravity)) ha
    let R₀ := max R (8/m)
    have h₀ : 1 ≤ R₀ := hR.trans (le_max_left _ _)
    refine ⟨⟨p, H, R₀, h₀, hp₀, hpJet, ?_, ?_⟩, ?_⟩
    · exact fun k hk t ht => hHJet k hk t (hBand ht)
    · intro r hr
      have hr₁ := h₀.trans hr
      obtain ⟨hs, hf, hQ, hn⟩ :=
        trialOrderedGramSoft_spec x F j hj ha hr₁ (hb j j.property) (hbj j j.property)
          p H (L j) (hL j j.property) (ps j) hp₀ ϑ hD₀ hDB
          (fun q hq hq₁ => hRow q hq hq₁ r hr₁) hp hH
      refine ⟨hs, hf, hQ, hn.trans (hbudget ha (ha'.trans (min_le_left _ _))
        (hmin j j.property) hj), htransfer r hr₁ ((le_max_left _ _).trans hr), ?_⟩
      have h := mul_le_mul_of_nonneg_left ((le_max_right R (8/m)).trans hr) hm.le
      rw [mul_div_cancel₀ _ hm.ne'] at h
      change 1 < m*r/4
      linarith
    · refine ⟨⟨hD,hbfix⟩, hcap_fit, (fun t ht => hH t (hBand ht)),
        C, hD.trans hC, ?_, fun q hq hq₁ r hr => hRow q hq hq₁ r (h₀.trans hr)⟩
      intro t ht
      simpa only [mul_assoc] using hp t ht
  choose S hS using hStage
  exact ⟨S, hS⟩

end QG.Scalar.Scattering
