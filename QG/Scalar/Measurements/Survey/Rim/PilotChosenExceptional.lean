import QG.Scalar.Measurements.Survey.Rim.PilotRimUniformBound
import QG.Scalar.Measurements.Survey.Estimation.PilotRecordTransferEffects

/-! Rapid exceptional mass at the three fitted error scales. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical QG.Canonical.Stations Filter
open QG.ScalarModel.Stations (Record)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H}

/-- A single rapid bound covers every event contained in the union of the
three fitted-error tails. The occupied law pays one record-distance charge. -/
theorem pilotChosenExceptional (B₀ B₁ B₂ : ℕ → ℝ)
    (hB : ∀ p, 0 < p → 0 ≤ B₀ p ∧ 0 ≤ B₁ p ∧ 0 ≤ B₂ p) :
    ∃ δ : ℕ → ℝ, (∀ N, 0 < δ N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) δ ∧
    ∀ᶠ N : ℕ in atTop, ∀ {L C : ℝ} (T : PilotPlan w P N L C)
      (β : P.box) (W : PilotCyclicKernel T),
    let weight := pilotCyclicWeight W
    (∀ p, 0 < p →
      recordMoment T.records weight (refinementError T 0 β) p ≤ B₀ p * (pilotDecay N (23/8))^p ∧
      recordMoment T.records weight (refinementError T 1 β) p ≤ B₁ p * (pilotDecay N (30/8))^p ∧
      recordMoment T.records weight (refinementError T 2 β) p ≤ B₂ p * (pilotDecay N 4)^p) →
    ∀ bad : Record → Prop,
      (∀ r ∈ T.records, bad r →
        pilotDecay N (22/8) < refinementError T 0 β r ∨
        pilotDecay N (29/8) < refinementError T 1 β r ∨
        pilotDecay N (31/8) < refinementError T 2 β r) →
      recordMass T.records weight bad ≤ δ N ∧
      ∀ σ : State x.H, recordMass T.records (T.probability σ) bad ≤
        δ N + pilotRecordDistance T (T.probability σ) weight := by
  let good (N : ℕ) (bound : ℝ) : Prop :=
    ∀ {L C : ℝ} (T : PilotPlan w P N L C) (β : P.box) (W : PilotCyclicKernel T),
    let weight := pilotCyclicWeight W
    (∀ p, 0 < p →
      recordMoment T.records weight (refinementError T 0 β) p ≤ B₀ p * (pilotDecay N (23/8))^p ∧
      recordMoment T.records weight (refinementError T 1 β) p ≤ B₁ p * (pilotDecay N (30/8))^p ∧
      recordMoment T.records weight (refinementError T 2 β) p ≤ B₂ p * (pilotDecay N 4)^p) →
    recordMass T.records weight (fun r =>
      pilotDecay N (22/8) < refinementError T 0 β r ∨
      pilotDecay N (29/8) < refinementError T 1 β r ∨
      pilotDecay N (31/8) < refinementError T 2 β r) ≤ bound
  have hMono : ∀ {N a b}, good N a → a ≤ b → good N b := by
    intro N a b ha hab L C T β W _ hMoment
    exact (ha T β W hMoment).trans hab
  have hRates (m : ℕ) : ∃ K ≥ 0, ∀ᶠ N : ℕ in atTop, good N (K / (N:ℝ)^m) := by
    let q := 8*(m+1)
    have hq : 0 < q := by dsimp [q]; omega
    obtain ⟨hB₀, hB₁, hB₂⟩ := hB q hq
    refine ⟨B₀ q + B₁ q + B₂ q, by positivity, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    intro L C T β W weight hMoment
    let miss₀ r := pilotDecay N (22/8) < refinementError T 0 β r
    let miss₁ r := pilotDecay N (29/8) < refinementError T 1 β r
    let miss₂ r := pilotDecay N (31/8) < refinementError T 2 β r
    have hWeight : ∀ r ∈ T.records, 0 ≤ weight r := pilot_prefixWeight_nonneg W 6
    have hExponent (α γ : ℝ) (h : α - γ = 1/8) : (1:ℝ)*m ≤ (α-γ)*q := by
      rw [h, show (q:ℝ) = 8*((m:ℝ)+1) by simp [q]]
      linarith
    obtain ⟨h₀, h₁, h₂⟩ := hMoment q hq
    have t₀ := recordMass_le_decay (event := miss₀) hWeight
      (fun r _ => refinementError_nonneg T 0 β r) hN (a := 1) zero_lt_one hB₀
      (α := 23/8) (γ := 22/8) (β := 1) m q (hExponent _ _ (by norm_num))
      (fun _ _ hr => by simpa only [one_mul] using LT.lt.le hr) h₀
    have t₁ := recordMass_le_decay (event := miss₁) hWeight
      (fun r _ => refinementError_nonneg T 1 β r) hN (a := 1) zero_lt_one hB₁
      (α := 30/8) (γ := 29/8) (β := 1) m q (hExponent _ _ (by norm_num))
      (fun _ _ hr => by simpa only [one_mul] using LT.lt.le hr) h₁
    have t₂ := recordMass_le_decay (event := miss₂) hWeight
      (fun r _ => refinementError_nonneg T 2 β r) hN (a := 1) zero_lt_one hB₂
      (α := 4) (γ := 31/8) (β := 1) m q (hExponent _ _ (by norm_num))
      (fun _ _ hr => by simpa only [one_mul] using LT.lt.le hr) h₂
    calc
      _ ≤ recordMass T.records weight miss₀ + recordMass T.records weight miss₁ +
          recordMass T.records weight miss₂ :=
        recordMass_union₃_le T.records weight miss₀ miss₁ miss₂ hWeight
      _ ≤ (B₀ q / 1^q) * (pilotDecay N 1)^m + (B₁ q / 1^q) * (pilotDecay N 1)^m +
          (B₂ q / 1^q) * (pilotDecay N 1)^m := add_le_add (add_le_add t₀ t₁) t₂
      _ = _ := by
        have hUnitDecay : pilotDecay N 1 = (N:ℝ)⁻¹ := by
          simpa only [Nat.cast_one, zpow_neg, zpow_one] using pilotDecay_nat N 1
        simp only [hUnitDecay, inv_pow, one_pow, div_eq_mul_inv, inv_one, mul_one, add_mul]
  obtain ⟨δ, hδ, hRapid, hBound⟩ := pilotRim_choose_rapid_bound good hMono hRates
  refine ⟨δ, hδ, hRapid, ?_⟩
  filter_upwards [hBound] with N hN
  intro L C T β W _ hMoment bad hBad
  have hIdeal : recordMass T.records (pilotCyclicWeight W) bad ≤ δ N := by
    refine le_trans ?_ (hN T β W hMoment)
    unfold recordMass
    apply Finset.sum_le_sum
    intro r hr
    by_cases hb : bad r
    · simp only [ite_eq_left hb, ite_eq_left (hBad r hr hb)]
      exact le_rfl
    · rw [ite_eq_right hb]
      split
      · exact pilot_prefixWeight_nonneg W 6 r hr
      · exact le_rfl
  refine ⟨hIdeal, fun σ => ?_⟩
  exact (pilot_record_mass_transfer σ W bad le_rfl).trans (add_le_add hIdeal le_rfl)

end QG.Scalar.Measurements.Stations
