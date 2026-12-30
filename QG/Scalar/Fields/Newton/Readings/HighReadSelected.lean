import QG.Scalar.Fields.Newton.Readings.HighReadExpansion

/-! Fixed-order stage prices for smooth functions of physical readings. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- The reading cost at the stage radius, together with the endpoint budget. -/
def highReadStagePrice (c : Constants) {d : ℕ} [Nonempty (Fin d)]
    (g : (Fin d → ℝ) → ℝ) (K r₀ B : ℝ) (j p : ℕ) : ℝ :=
  if h : ContDiff ℝ ∞ g ∧ 0 ≤ K ∧ 0 ≤ r₀ ∧ 0 ≤ B then
    (high_read_cost c p h.1 h.2.1 (Hf := (j:ℝ)+1) (by positivity) h.2.2.1 h.2.2.2).choose + B
  else 1

variable {c : Constants}
local notation "J" => completedSectors.jointEnergy c.hbar 1
local notation "EndJ" => Module.End ℂ (movingEnergyCore J)

/-- One coordinate realization supplies all orders. Each fixed order eventually
uses the stage price, and compactness supplies a bound at each remaining order. -/
theorem high_read_selected {d : ℕ} [Nonempty (Fin d)] {I : Set ℝ}
    {stage : ℕ → ℕ} {L r κ K r₀ B : ℕ → ℝ} {y : ℕ → ℝ → Amp} {T : ℕ → Op completedHilbert}
    {g : ℕ → (Fin d → ℝ) → ℝ} {w : ℕ → Fin d → Space3 → ℝ}
    (hI : IsCompact I) (hL : Tendsto L atTop atTop)
    (hPay : ∀ p, subpower atTop (Real.log ∘ L)
      (fun n => highReadStagePrice c (g n) (K n) (r₀ n) (B n) (stage n) p) 0)
    (hRadius : ∀ m, ∀ᶠ n in atTop, ∀ s ∈ I,
      normAmp (weightAmp (labelWeight m) (toAmp c (y n s))) ≤ (stage n:ℝ)+1)
    (hSplit : ∀ᶠ n in atTop, ∃ ρ : Fin d → ℝ, ∀ j,
      (ρ j = 0 ∧ ∃ M : ℝ, ∀ k, newtonPulledWeight (L n) (r n) (w n j) k ≠ 0 → ‖k‖ ≤ M) ∨
      (∀ k, newtonPulledWeight (L n) (r n) (w n j) k = ρ j * (c.hbar * ‖k‖)))
    (hData : ∀ᶠ n in atTop,
      0 < r n ∧ 0 ≤ κ n ∧ L n / r n * κ n ≤ K n ∧ 0 ≤ r₀ n ∧ 0 ≤ B n ∧ ‖T n‖ ≤ B n ∧
      ContDiff ℝ ∞ (g n) ∧
      (∀ m k, |g n (newtonReadings (r n) (w n) (n := m) k)| ≤ B n) ∧
      (∀ (z : completedHilbert.E) m, ∀ᵐ k ∂volume,
        completedSectors.wave m (T n z) k =
          (g n (newtonReadings (r n) (w n) k) : ℂ) • completedSectors.wave m z k) ∧
      (∀ j, Measurable (w n j)) ∧ (∀ j k, |w n j k| ≤ κ n * (c.hbar * ‖k‖)) ∧
      (∀ s, Amplitude (toAmp c (y n s))) ∧
      (∀ s m, Amplitude (weightAmp (labelWeight m) (toAmp c (y n s)))) ∧
      ContinuousOn (fun s => ampLp (toAmp c (y n s))) I ∧
      (∀ m, ContinuousOn (fun s => ampLp (weightAmp (labelWeight m) (toAmp c (y n s)))) I) ∧
      (∀ s ∈ I, ‖fun j => newtonReading (toAmp c (y n s)) (L n) (r n) (w n j)‖ ≤ r₀ n)) :
    HighJet c I L y T
      (fun n a => g n (fun j => newtonReading a (L n) (r n) (w n j))) := by
  let f (n : ℕ) (s : ℝ) := toAmp c (y n s)
  let price (n p : ℕ) := highReadStagePrice c (g n) (K n) (r₀ n) (B n) (stage n) p
  let AtRadius (n p : ℕ) : Prop := ∀ s ∈ I,
    normAmp (weightAmp (labelWeight (2*p+324)) (f n s)) ≤ (stage n:ℝ)+1
  let Good (n : ℕ) (A : Fin d → EndJ) (U : Fin d → ℝ → EndJ) (C : ℕ → ℝ) : Prop :=
    (∀ p, 1 ≤ C p) ∧
    (∃ hw', HighReadCurve c (L n) (r n) (w n) hw' I (f n) (K n) A U) ∧
    (∀ s ∈ I, ∀ p, HighReadCost c (g n) (L n) (r n) (w n) (f n s) A (fun j => U j s) p (B n) (C p)) ∧
    (∀ p, AtRadius n p → C p ≤ price n p) ∧ B n ≤ price n 0
  have hWitness : ∀ᶠ n in atTop, ∃ A U C, Good n A U C := by
    filter_upwards [hL.eventually_ge_atTop 1, hData] with n hl hn
    obtain ⟨hr, hκ, hK, hr₀, hB, _, hg, _, _, hw, hW, hf, hfW, hc, hcW, hCentre⟩ := hn
    have hl₀ := zero_lt_one.trans_le hl
    have hK₀ := (mul_nonneg (div_nonneg hl₀.le hr.le) hκ).trans hK
    obtain ⟨A, U, hCurve⟩ := high_read_curve c hl₀ hr hκ hK (w n) hw hW hI hf hfW hc hcW
    have hCosts (p : ℕ) : ∃ C ≥ (1 : ℝ),
        (∀ s ∈ I, HighReadCost c (g n) (L n) (r n) (w n) (f n s) A (fun j => U j s) p (B n) C) ∧
        (AtRadius n p → C ≤ price n p) := by
      by_cases hStage : AtRadius n p
      · let cost := high_read_cost c p hg hK₀ (Hf := (stage n:ℝ)+1) (by positivity) hr₀ hB
        refine ⟨cost.choose, cost.choose_spec.1, ?_, fun _ => ?_⟩
        · intro s hs
          exact cost.choose_spec.2 hl hr hκ hK hw hW hCurve hs (hf s) (hfW s) (hStage s hs) (hCentre s hs)
        · change cost.choose ≤ highReadStagePrice c (g n) (K n) (r₀ n) (B n) (stage n) p
          rw [highReadStagePrice, dite_eq_left ⟨hg, hK₀, hr₀, hB⟩]
          exact le_add_of_nonneg_right hB
      · obtain ⟨H, hH⟩ := hI.exists_bound_of_continuousOn (hcW (2*p+324))
        let cost := high_read_cost c p hg hK₀ (le_max_left 0 H) hr₀ hB
        refine ⟨cost.choose, cost.choose_spec.1, ?_, fun h => (hStage h).elim⟩
        intro s hs
        have hRadius : normAmp (weightAmp (labelWeight (2*p+324)) (f n s)) ≤ max 0 H := by
          rw [← ampLp_norm (hfW s (2*p+324))]
          exact (hH s hs).trans (le_max_right 0 H)
        exact cost.choose_spec.2 hl hr hκ hK hw hW hCurve hs (hf s) (hfW s) hRadius (hCentre s hs)
    choose C hC hCost hCompare using hCosts
    refine ⟨A, U, C, hC, ⟨_, hCurve⟩, fun s hs p => hCost p s hs, hCompare, ?_⟩
    change B n ≤ highReadStagePrice c (g n) (K n) (r₀ n) (B n) (stage n) 0
    rw [highReadStagePrice, dite_eq_left ⟨hg, hK₀, hr₀, hB⟩]
    exact le_add_of_nonneg_left (zero_le_one.trans
      (high_read_cost c 0 hg hK₀ (Hf := (stage n:ℝ)+1) (by positivity) hr₀ hB).choose_spec.1)
  have hTotal (n : ℕ) : ∃ A U C, (∀ p, 1 ≤ C p) ∧
      ((∃ A U C, Good n A U C) → Good n A U C) := by
    by_cases h : ∃ A U C, Good n A U C
    · obtain ⟨A, U, C, hGood⟩ := h
      exact ⟨A, U, C, hGood.1, fun _ => hGood⟩
    · exact ⟨0, 0, fun _ => 1, fun _ => le_rfl, fun h' => (h h').elim⟩
  choose A U C hC hGood using hTotal
  have hSelected : ∀ᶠ n in atTop, Good n (A n) (U n) (C n) :=
    hWitness.mono fun n hn => hGood n hn
  have hCpay (p : ℕ) : subpower atTop (Real.log ∘ L) (fun n => C n p) 0 := by
    intro ξ hξ
    filter_upwards [hSelected, hRadius (2*p+324), hPay p ξ hξ] with n hn hRadius hPrice
    rw [abs_of_nonneg (zero_le_one.trans (hC n p))]
    exact (hn.2.2.2.1 p hRadius).trans ((le_abs_self _).trans hPrice)
  have hOp : subpower atTop L (fun n => ‖T n‖) 0 := by
    intro ξ hξ
    filter_upwards [hData, hSelected, high_log_price hL (hPay 0) hξ] with n hd hn hPrice
    rw [abs_of_nonneg (norm_nonneg _), zero_add]
    exact hd.2.2.2.2.2.1.trans (hn.2.2.2.2.trans hPrice)
  refine high_read_expansion (K := K) hI hL hOp ?_ hC hCpay (hSelected.mono fun _ hn => hn.2.2.1)
  filter_upwards [hL.eventually_gt_atTop 0, hData, hSelected, hSplit] with n hl hd hn hSupp
  obtain ⟨hr, hκ, _, _, _, _, hg, hEndpoint, hWave, hw, hW, hf, hfW, hc, hcW, _⟩ := hd
  exact ⟨hg, hEndpoint, hWave, hn.2.1, ⟨fun s _ => hf s, fun s _ => hfW s, hc, hcW⟩,
    ⟨_, mul_nonneg (div_nonneg hl.le hr.le) hκ, fun j =>
      (newton_pulled_weight hl hr (hw j) (hW j)).2.1⟩, hSupp⟩

end QG.Scalar.Fields
