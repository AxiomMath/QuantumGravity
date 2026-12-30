import QG.Scalar.Measurements.Stations.Readout.ReceiverMixture

/-! Assemble the receiver price on the actual masked trajectory. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null ScalarModel.Shares Canonical Canonical.Stations Recognition
open QG.Scalar.Laboratory.NativeReaderAdmission
open ScalarModel.Stations (Record)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H}
  {N : ℕ} {L C : ℝ} {k : Scale N} {A : Slots P k} {T : PilotPlan w P N L C}
  {C₅ : Encoder} {E : Code k C₅} {β : P.box}

/-- Price the occupied masked receiver on every physical prefix. The
remaining energy input is the weighted sum of the two conditional free
means, measured at that prefix with coefficient one on the writer blank. -/
theorem receiverCost_of_variation_peak_partial_means (D : Reader w S A T)
    (W : Writer w S P A E β L C) (hL : 0 < L)
    (stock : MeanBound D.stock D.lab.A (C * c.hbar * (N : ℝ) ^ 4 / (L * b)))
    (variation : ∀ M : Mask, T.disk ∈ M → ∀ r ∈ T.records,
      (∫⁻ t in Icc (L * T.finish) (L * P.time), ENNReal.ofReal ‖deriv (receiveDrive D M r) t‖) ≤
        ENNReal.ofReal (C * c.hbar * (N : ℝ) ^ 4 / (L * b)))
    (peak : ∀ M : Mask, T.disk ∈ M → ∀ r ∈ T.records, ∀ t ∈ Icc (L * T.finish) (L * P.time),
      ‖receiveDrive D M r t‖ ≤ C * c.hbar * (N : ℝ) ^ 4 / (L * b))
    (energy : ∀ M : Mask, T.disk ∈ M → ∀ (ρ : State k.Message) (pilot : State x.H),
      Reduced (atPilot T W) ρ pilot → ∀ t ∈ Icc (L * T.finish) (L * P.time),
        let σ := fun r => prefixStock D M r (receiverRecordStock T pilot r) t
        ∃ (field : Record → State x.H) (equipment : Record → State D.lab.equipment),
          (∀ r ∈ T.records, Reduced D.lab.split.left.pull (σ r) (field r) ∧
            Reduced D.lab.split.right.pull (σ r) (equipment r)) ∧
          (∑ r ∈ T.records, ENNReal.ofReal (T.probability pilot r) *
              ((field r).mean x.D.energy + (equipment r).mean D.lab.A)) ≤
            ENNReal.ofReal (stateMean W.field x.D.energy + C * c.hbar * (N : ℝ) ^ 4 / (L * b))) :
    ReceiverCost D W := by
  let work := C * c.hbar * (N : ℝ) ^ 4 / (L * b)
  refine ⟨stock, fun M hM => ⟨fun r hr => receivePowerTrace D W hL M ⟨r, hr⟩,
    receivePowerBill_le_fullVariation D W M (variation M hM)⟩, ?_⟩
  intro M hM ρ t ht
  obtain ⟨pilot, hPilot⟩ := exists_atPilot (T := T) W ρ
  let σ := fun r => prefixStock D M r (receiverRecordStock T pilot r) t
  let p := T.probability pilot
  have hWeight (r : Record) : (ρ.read (receivePowerPrefix D W M r t 1)).re = p r :=
    receivePowerPrefix_weight D W M ρ hPilot r t
  have hp (r : Record) : 0 ≤ p r := receiverRecordWeight_nonneg pilot r
  have hMass : ∑ r ∈ T.records, p r = 1 := pilot_probability_sum T pilot
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro r _ B
    change ρ.read (receivePowerPrefix D W M r t B) =
      (ρ.read (receivePowerPrefix D W M r t 1)).re • (σ r).read B
    rw [hWeight]
    exact receivePowerPrefix_read D W M ρ hPilot r t B
  · calc
      _ ≤ ∑ r ∈ T.records, p r * work := by
        apply Finset.sum_le_sum
        intro r hr
        change (ρ.read (receivePowerPrefix D W M r t 1)).re *
          |((σ r).read (receiveDrive D M r t)).re| ≤ p r * work
        rw [hWeight]
        exact mul_le_mul_of_nonneg_left
          ((Complex.abs_re_le_norm _).trans ((readBound _ _).trans (peak M hM r hr t ht))) (hp r)
      _ = work := by rw [← Finset.sum_mul, hMass, one_mul]
  · obtain ⟨field, equipment, hMarginals, hEnergy⟩ := energy M hM ρ pilot hPilot t ht
    have hPriceNonneg : 0 ≤ stateMean W.field x.D.energy + work :=
      add_nonneg ENNReal.toReal_nonneg stock.2
    obtain ⟨τ, hRead, hPrice⟩ :=
      receiverMixture_of_partial_means D σ p (fun r _ => hp r) hMass field equipment hMarginals
        hPriceNonneg hEnergy
    refine ⟨τ, ?_, hPrice⟩
    intro B
    simpa only [hWeight] using hRead B

end QG.Scalar.Measurements.Stations
