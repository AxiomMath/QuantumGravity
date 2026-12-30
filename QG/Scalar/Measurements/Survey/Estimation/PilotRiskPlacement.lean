import QG.Scalar.Measurements.Survey.Estimation.PilotRefinementMoments
import QG.Scalar.Measurements.Survey.Apparatus.PilotPlacementLoss

/-! Arbitrary polynomial placement tails and their application to the occupied law. -/

noncomputable section

open scoped BigOperators Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations
open QG.ScalarModel.Stations (Record)
open QG.Scalar.Laboratory (reader_placementLoss_le_recordTail)
open private pilotPlacement_probability_nonneg from QG.Scalar.Measurements.Survey.Apparatus.PilotPlacementLoss

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}
  {S : History → Tangent} {T : PilotPlan w P N L C}

/-- The three exceptional tests use the two grazing predictions and the
terminal estimate. The initial fixed rim prediction needs no accuracy tail. -/
theorem refinement_placement_mass (hN : 0 < N) (β : P.box) (weight : Record → ℝ)
    (hWeight : ∀ r ∈ T.records, 0 ≤ weight r) {a B₀ B₁ B₂ : ℝ} (ha : 0 < a)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (p : ℕ)
    (h₀ : recordMoment T.records weight (refinementError T 0 β) p ≤ B₀ * (pilotDecay N (23/8))^p)
    (h₁ : recordMoment T.records weight (refinementError T 1 β) p ≤ B₁ * (pilotDecay N (30/8))^p)
    (h₂ : recordMoment T.records weight (refinementError T 2 β) p ≤ B₂ * (pilotDecay N 4)^p) :
    let τ := a * pilotDecay N 1
    recordMass T.records weight (fun r => τ < refinementError T 0 β r ∨
      τ < refinementError T 1 β r ∨ τ < refinementError T 2 β r) ≤
        ((B₀+B₁+B₂)/a^p) * (pilotDecay N 1)^p := by
  let τ := a * pilotDecay N 1
  let v₀ r := τ < refinementError T 0 β r
  let v₁ r := τ < refinementError T 1 β r
  let v₂ r := τ < refinementError T 2 β r
  have t₀ := recordMass_le_decay (event := v₀) hWeight (fun r _ => refinementError_nonneg T 0 β r)
    hN ha hB₀ (α := 23/8) (γ := 1) (β := 1) p p
    (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg p)) (fun _ _ h => LT.lt.le h) h₀
  have t₁ := recordMass_le_decay (event := v₁) hWeight (fun r _ => refinementError_nonneg T 1 β r)
    hN ha hB₁ (α := 30/8) (γ := 1) (β := 1) p p
    (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg p)) (fun _ _ h => LT.lt.le h) h₁
  have t₂ := recordMass_le_decay (event := v₂) hWeight (fun r _ => refinementError_nonneg T 2 β r)
    hN ha hB₂ (α := 4) (γ := 1) (β := 1) p p
    (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg p)) (fun _ _ h => LT.lt.le h) h₂
  calc
    _ ≤ recordMass T.records weight v₀ + recordMass T.records weight v₁ + recordMass T.records weight v₂ :=
      recordMass_union₃_le _ _ _ _ _ hWeight
    _ ≤ (B₀/a^p) * (pilotDecay N 1)^p + (B₁/a^p) * (pilotDecay N 1)^p +
        (B₂/a^p) * (pilotDecay N 1)^p := add_le_add (add_le_add t₀ t₁) t₂
    _ = _ := by ring

/-- Apply the three moment tails through the canonical placement-loss
bound. Any reader veto is charged separately on the same occupied law. -/
theorem occupied_placement_le_refinement_moments {k : Scale N} {A : Slots P k}
    (D : Reader w S A T) (β : P.box) (M : Mask) (σ : State x.H)
    (hN : 0 < N) {a B₀ B₁ B₂ : ℝ} (ha : 0 < a) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (p : ℕ)
    (h₀ : recordMoment T.records (T.probability σ) (refinementError T 0 β) p ≤ B₀ * (pilotDecay N (23/8))^p)
    (h₁ : recordMoment T.records (T.probability σ) (refinementError T 1 β) p ≤ B₁ * (pilotDecay N (30/8))^p)
    (h₂ : recordMoment T.records (T.probability σ) (refinementError T 2 β) p ≤ B₂ * (pilotDecay N 4)^p)
    (hGood : let τ := a * pilotDecay N 1
      ∀ r ∈ T.records, 0 < T.probability σ r → ¬D.vetoed M r →
        refinementError T 0 β r ≤ τ → refinementError T 1 β r ≤ τ → refinementError T 2 β r ≤ τ →
          T.supported β r ∧ ∀ i, rowEnabled T D.date D.allow M r i → D.rowSupported β r i) :
    D.placementLoss β M σ ≤ recordMass T.records (T.probability σ) (D.vetoed M) +
      ((B₀+B₁+B₂)/a^p) * (pilotDecay N 1)^p := by
  let τ := a * pilotDecay N 1
  let ex r := τ < refinementError T 0 β r ∨ τ < refinementError T 1 β r
  have hWeight r (_ : r ∈ T.records) := pilotPlacement_probability_nonneg (T := T) σ r
  have hPlacement := reader_placementLoss_le_recordTail D β M σ ex τ (fun r hr hw hv he ht =>
    hGood r hr hw hv (le_of_not_gt fun h => he (Or.inl h)) (le_of_not_gt fun h => he (Or.inr h)) ht)
  refine hPlacement.trans (le_trans ?_ (add_le_add le_rfl
    (refinement_placement_mass hN β (T.probability σ) hWeight ha hB₀ hB₁ hB₂ p h₀ h₁ h₂)))
  unfold recordMass
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r hr
  have hw := hWeight r hr
  have hTerminal : refinementError T 2 β r = ‖(T.estimate r).val - β.val‖ := rfl
  have hJoint :
      (a * pilotDecay N 1 < refinementError T 0 β r ∨
        a * pilotDecay N 1 < refinementError T 1 β r ∨
        a * pilotDecay N 1 < refinementError T 2 β r) ↔ (ex r ∨ τ < ‖(T.estimate r).val - β.val‖) := by
    rw [hTerminal]
    exact or_assoc.symm
  simp only [hJoint]
  by_cases hv : D.vetoed M r <;> by_cases he : ex r <;>
    by_cases ht : τ < ‖(T.estimate r).val - β.val‖ <;> simp [hv, he, ht] <;> exact hw

end QG.Scalar.Measurements.Stations
