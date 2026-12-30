import QG.Scalar.Measurements.Survey.Estimation.PilotRecordTransferOccupied
import QG.Scalar.Measurements.Survey.Estimation.PilotRiskPlacement
import QG.Scalar.Measurements.Survey.Estimation.PilotIdealRates

/-! Transfer of bounded fitted moments and placement tails to the occupied law. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical QG.Canonical.Stations
open QG.ScalarModel.Stations (Record)
open private pilotPlacement_probability_nonneg from QG.Scalar.Measurements.Survey.Apparatus.PilotPlacementLoss

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}
  {S : History → Tangent} {T : PilotPlan w P N L C}

theorem pilot_record_observable_le (u v f : Record → ℝ) {M : ℝ}
    (hF : ∀ r ∈ T.records, |f r| ≤ M) :
    (∑ r ∈ T.records, u r * f r) ≤
      (∑ r ∈ T.records, v r * f r) + M * pilotRecordDistance T u v := by
  unfold pilotRecordDistance
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r hr
  have h : (u r - v r) * f r ≤ M * |u r - v r| := by
    calc
      _ ≤ |(u r - v r) * f r| := le_abs_self _
      _ = |f r| * |u r - v r| := by rw [abs_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hF r hr) (abs_nonneg _)
  nlinarith only [h]

/-- A fitted moment on the ideal law transfers to the literal state
probabilities with the prior diameter raised to the same moment order. -/
theorem pilot_refinement_moment_transfer (σ : State x.H) (W : PilotCyclicKernel T)
    (β : P.box) (l : Fin 3) (p : ℕ) {ε B : ℝ}
    (hDist : pilotRecordDistance T (T.probability σ) (pilotCyclicWeight W) ≤ ε)
    (hIdeal : recordMoment T.records (pilotCyclicWeight W) (refinementError T l β) p ≤ B) :
    recordMoment T.records (T.probability σ) (refinementError T l β) p ≤
      B + (2*P.radius)^p * ε := by
  have hBound (r : Record) (_ : r ∈ T.records) :
      |refinementError T l β r ^ p| ≤ (2*P.radius)^p := by
    have h₀ := refinementError_nonneg T l β r
    rw [abs_of_nonneg (pow_nonneg h₀ _)]
    exact pow_le_pow_left₀ h₀ (refinementError_diameter T l β r) _
  have h := pilot_record_observable_le (T := T) (T.probability σ) (pilotCyclicWeight W)
    (fun r => refinementError T l β r ^ p) hBound
  exact h.trans (add_le_add hIdeal
    (mul_le_mul_of_nonneg_left hDist (by positivity [P.positive.1])))

/-- The literal probability of any record event differs from its ideal
upper bound by at most the unhalved record distance. -/
theorem pilot_record_mass_transfer (σ : State x.H) (W : PilotCyclicKernel T)
    (event : Record → Prop) {ε : ℝ}
    (hDist : pilotRecordDistance T (T.probability σ) (pilotCyclicWeight W) ≤ ε) :
    recordMass T.records (T.probability σ) event ≤
      recordMass T.records (pilotCyclicWeight W) event + ε := by
  let f (r : Record) : ℝ := if event r then 1 else 0
  have hF (r : Record) (_ : r ∈ T.records) : |f r| ≤ 1 := by
    by_cases h : event r <;> simp [f, h]
  have h := (pilot_record_observable_le (T := T) (T.probability σ) (pilotCyclicWeight W) f hF).trans
    (add_le_add le_rfl (by simpa only [one_mul] using hDist))
  simpa only [f, mul_ite, mul_one, mul_zero, recordMass] using h

/-- Use the ideal refinement tails directly in the occupied placement
bound. The union of all three failed fits incurs one record-distance
charge, with any reader veto charged on the occupied law. -/
theorem occupied_placement_le_ideal_moments {k : Scale N} {A : Slots P k}
    (D : Reader w S A T) (β : P.box) (M : Mask) (σ : State x.H) (W : PilotCyclicKernel T)
    (hN : 0 < N) {a B₀ B₁ B₂ ε : ℝ} (ha : 0 < a) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hB₂ : 0 ≤ B₂) (p : ℕ)
    (hDist : pilotRecordDistance T (T.probability σ) (pilotCyclicWeight W) ≤ ε)
    (h₀ : recordMoment T.records (pilotCyclicWeight W) (refinementError T 0 β) p ≤
      B₀ * (pilotDecay N (23/8))^p)
    (h₁ : recordMoment T.records (pilotCyclicWeight W) (refinementError T 1 β) p ≤
      B₁ * (pilotDecay N (30/8))^p)
    (h₂ : recordMoment T.records (pilotCyclicWeight W) (refinementError T 2 β) p ≤
      B₂ * (pilotDecay N 4)^p)
    (hGood : let τ := a * pilotDecay N 1
      ∀ r ∈ T.records, 0 < T.probability σ r → ¬D.vetoed M r →
        refinementError T 0 β r ≤ τ → refinementError T 1 β r ≤ τ → refinementError T 2 β r ≤ τ →
          T.supported β r ∧ ∀ i, rowEnabled T D.date D.allow M r i → D.rowSupported β r i) :
    D.placementLoss β M σ ≤ recordMass T.records (T.probability σ) (D.vetoed M) +
      (((B₀+B₁+B₂)/a^p) * (pilotDecay N 1)^p + ε) := by
  let τ := a * pilotDecay N 1
  let miss (r : Record) := τ < refinementError T 0 β r ∨
    τ < refinementError T 1 β r ∨ τ < refinementError T 2 β r
  have hIdeal := refinement_placement_mass hN β (pilotCyclicWeight W) (pilot_prefixWeight_nonneg W 6)
    ha hB₀ hB₁ hB₂ p h₀ h₁ h₂
  refine le_trans ?_ (add_le_add le_rfl
    ((pilot_record_mass_transfer σ W miss hDist).trans (add_le_add hIdeal le_rfl)))
  unfold Reader.placementLoss recordMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r hr
  have hw := pilotPlacement_probability_nonneg (T := T) σ r
  by_cases hv : D.vetoed M r
  · by_cases hm : miss r
    · simp only [ite_eq_left hv, ite_eq_left hm, ite_eq_left (show D.badPlacement β M r from Or.inl hv)]
      exact le_add_of_nonneg_right hw
    · simp only [ite_eq_left hv, ite_eq_right hm,
        ite_eq_left (show D.badPlacement β M r from Or.inl hv), add_zero, le_rfl]
  · by_cases hm : miss r
    · simp only [ite_eq_right hv, ite_eq_left hm, zero_add]
      split
      · exact le_rfl
      · exact hw
    · rcases hw.eq_or_lt with hZero | hPos
      · simp [← hZero]
      · have h := hGood r hr hPos hv
          (le_of_not_gt fun h => hm (Or.inl h))
          (le_of_not_gt fun h => hm (Or.inr (Or.inl h)))
          (le_of_not_gt fun h => hm (Or.inr (Or.inr h)))
        have hb : ¬D.badPlacement β M r := by
          rintro (hVeto | hFlight | ⟨i, hi, hRow⟩)
          · exact hv hVeto
          · exact hFlight h.1
          · exact hRow (h.2 i hi)
        simp only [ite_eq_right hv, ite_eq_right hm, ite_eq_right hb, add_zero, le_rfl]

end QG.Scalar.Measurements.Stations
