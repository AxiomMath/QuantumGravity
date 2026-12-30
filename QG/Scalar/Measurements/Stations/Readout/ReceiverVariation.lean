import QG.Scalar.Measurements.Survey.Apparatus.NativeReaderWork
import QG.Scalar.Measurements.Survey.Estimation.SurveyAccuracy

/-! Bound the receiver work at arbitrary record stops by the full drive variation. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null ScalarModel.Shares Canonical Canonical.Stations Recognition Witness
open ScalarModel.Stations (Record)
open QG.Scalar.Laboratory.NativeReaderAdmission

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H}
  {N : ℕ} {L C : ℝ} {k : Scale N} {A : Slots P k} {T : PilotPlan w P N L C}
  {C₅ : Encoder} {E : Code k C₅} {β : P.box}

private theorem pilotRecordMass (pilot : State x.H) (r : Record) :
    HasSum (fun n => ‖T.outcome r (pilot.vec n)‖ ^ 2) (T.probability pilot r) := by
  let V := T.outcome r
  have hOne : sandwich V (1 : Op x.H) = V.adjoint * V := by
    apply ContinuousLinearMap.ext
    intro v
    rfl
  simpa only [PilotPlan.probability, one_apply_eq_self, inner_self_eq_norm_sq,
    ← RCLike.re_to_complex, hOne, V] using
      Complex.hasSum_re (sandwichSum pilot V (1 : Op x.H))

/-- Every bounded reading of a zero-probability pilot record vanishes. -/
theorem pilotOutcome_read_eq_zero (pilot : State x.H) (r : Record)
    (hZero : T.probability pilot r = 0) (B : Op x.H) :
    pilot.read (oneKraus (T.outcome r) B) = 0 := by
  have hMass := pilotRecordMass (T := T) pilot r
  have hColumn (n : ℕ) : T.outcome r (pilot.vec n) = 0 := by
    have hBound : ‖T.outcome r (pilot.vec n)‖ ^ 2 ≤ T.probability pilot r :=
      (hMass.summable.le_tsum n (fun _ _ => sq_nonneg _)).trans_eq hMass.tsum_eq
    rw [hZero] at hBound
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (T.outcome r (pilot.vec n))])
  change pilot.read (sandwich (T.outcome r) B) = 0
  rw [← (sandwichSum pilot (T.outcome r) B).tsum_eq]
  simp only [hColumn, inner_zero_left, tsum_zero]

private theorem pilotRecordMass_sum (pilot : State x.H) :
    ∑ r ∈ T.records, ENNReal.ofReal (T.probability pilot r) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg
    (fun r _ => (pilotRecordMass (T := T) pilot r).nonneg fun _ => sq_nonneg _)]
  rw [pilot_probability_sum T pilot, ENNReal.ofReal_one]

/-- On the actual pilot marginal, each record contributes at most its original
probability times the full variation of that record's receiver drive. -/
theorem receivePowerBill_le_weightedVariation (D : Reader w S A T)
    (W : Writer w S P A E β L C) (M : Mask) (ρ : State k.Message)
    {pilot : State x.H} (hPilot : Reduced (atPilot T W) ρ pilot) (stop : Record → ℝ) :
    receivePowerBill D W M ρ stop ≤
      ∑ r ∈ T.records, ENNReal.ofReal (T.probability pilot r) *
        switchVariation (receiveDrive D M r) (L * T.finish) (L * P.time) (L * P.time) := by
  unfold receivePowerBill
  apply Finset.sum_le_sum
  intro r _
  by_cases hp : 0 < T.probability pilot r
  · obtain ⟨stock, hStock⟩ := reached_stock hp
    rw [ReaderAdmission.actualReceiverWeight D W ρ hPilot hStock M (stop r)]
    refine mul_le_mul' le_rfl ((reader_work_le_variation D M r stock (stop r)).trans ?_)
    unfold switchVariation
    rw [min_self]
    exact lintegral_mono_set (Icc_subset_Icc_right (min_le_left _ _))
  · have hZero := le_antisymm (le_of_not_gt hp)
        ((pilotRecordMass (T := T) pilot r).nonneg fun _ => sq_nonneg _)
    change billedWork (receiveDrive D M r)
      (fun s => atPilot T W ∘ (oneKraus (T.outcome r) ∘ ReaderAdmission.readerPrefix D M r s))
      ρ _ _ _ ≤ _
    rw [billedWork_reduced _ _ _ _ _ hPilot]
    have hRead (s : ℝ) (B : Op D.lab.H) :
        pilot.read ((oneKraus (T.outcome r) ∘ ReaderAdmission.readerPrefix D M r s) B) = 0 :=
      pilotOutcome_read_eq_zero pilot r hZero _
    simp only [billedWork, inputWork, operatorInputWork, inputPower, operatorInputPower,
      hRead, Complex.zero_re, max_self, ENNReal.ofReal_zero, lintegral_zero, zero_le]

/-- A uniform bound on the full physical variation of the masked drive
prices the weighted receiver bill for every input and every family of stops. -/
theorem receivePowerBill_le_fullVariation (D : Reader w S A T)
    (W : Writer w S P A E β L C) (M : Mask) {budget : ℝ}
    (variation : ∀ r ∈ T.records,
      (∫⁻ t in Icc (L * T.finish) (L * P.time), ENNReal.ofReal ‖deriv (receiveDrive D M r) t‖) ≤
        ENNReal.ofReal budget)
    (ρ : State k.Message) (stop : Record → ℝ) :
    receivePowerBill D W M ρ stop ≤ ENNReal.ofReal budget := by
  obtain ⟨pilot, hPilot⟩ := exists_atPilot (T := T) W ρ
  refine (receivePowerBill_le_weightedVariation D W M ρ hPilot stop).trans ?_
  calc
    _ ≤ ∑ r ∈ T.records, ENNReal.ofReal (T.probability pilot r) * ENNReal.ofReal budget := by
      apply Finset.sum_le_sum
      intro r hr
      refine mul_le_mul' le_rfl ?_
      simpa only [switchVariation, min_self] using variation r hr
    _ = _ := by rw [← Finset.sum_mul, pilotRecordMass_sum (T := T) pilot, one_mul]

end QG.Scalar.Measurements.Stations
