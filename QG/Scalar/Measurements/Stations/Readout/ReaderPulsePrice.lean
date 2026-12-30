import QG.Scalar.Measurements.Stations.Writing.PulseEnvelope
import QG.Scalar.Measurements.Stations.Readout.ReaderDrive

/-! The masked reader pays only for the installed pulses, bounded by the total number of groups. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal Interval

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null ScalarModel.Shares Canonical Canonical.Stations Recognition
open ScalarModel.Stations (Record envelope)
open QG.Scalar.Laboratory.NativeReaderAdmission

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H}
  {N : ℕ} {L C : ℝ} {k : Scale N} {A : Slots P k} {T : PilotPlan w P N L C}

private theorem programOffset_norm (D : Reader w S A T) (M : Mask)
    (r : Record) (hr : r ∈ T.records) (i : StationRows.Group k A.layout.rows) :
    ‖1 + D.programV M r i‖ ≤ 2 := by
  let U := (D.retune M r i).tune
  have hU : ‖unitaryOp U‖ ≤ 1 := U.toLinearIsometry.norm_toContinuousLinearMap_le
  have hU' : ‖unitaryOp U.symm‖ ≤ 1 := U.symm.toLinearIsometry.norm_toContinuousLinearMap_le
  have hCon := (D.setup r hr i).2.2.2.2.1
  have hProgram : ‖D.programV M r i‖ ≤ 1 := by
    rw [(D.retune M r i).cutLaw]
    change ‖unitaryOp U * D.V r i * unitaryOp U.symm‖ ≤ 1
    exact (norm_mul_le _ _).trans <| (mul_le_of_le_one_right (norm_nonneg _) hU').trans <|
      (norm_mul_le _ _).trans <| (mul_le_of_le_one_left (norm_nonneg _) hU).trans hCon
  have hOne : ‖(1 : Op D.lab.H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  exact (norm_add_le _ _).trans (by linarith only [hOne, hProgram])

/-- The declared group count bounds both actual masked prices at every record.
The second bound uses the original Lebesgue integral consumed by `ReceiverCost`. -/
theorem readerPulsePrice (D : Reader w S A T) (hL : 0 < L) {R : ℝ}
    (bounds : StationPulseBounds D.h D.σ R) (M : Mask) (r : Record) (hr : r ∈ T.records) :
    (∀ t, ‖receiveDrive D M r t‖ ≤ 2 * ((k.s : ℝ) * 5 * A.layout.rows) * c.hbar * R / (L * D.σ)) ∧
      (∫⁻ t in Icc (L * T.finish) (L * P.time), ENNReal.ofReal ‖deriv (receiveDrive D M r) t‖) ≤
        ENNReal.ofReal (2 * ((k.s : ℝ) * 5 * A.layout.rows) * c.hbar * R / (L * D.σ)) := by
  let G := StationRows.Group k A.layout.rows
  let a := L * T.finish
  let b := L * P.time
  let unitPrice := 2 * c.hbar * R / (L * D.σ)
  have hPrice : 0 ≤ unitPrice := by
    have hR := (abs_nonneg _).trans (bounds.1 0)
    exact (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (div_nonneg c.quantum.le hL.le)) hR).trans_eq (by ring)
  let row (i : G) (t : ℝ) : Op D.lab.H :=
    if rowEnabled T D.date D.allow M r i then
      envelope c L (D.date r i) D.σ D.h (1 + D.programV M r i) t else 0
  have hSmooth (i : G) : ContDiff ℝ 2 (row i) := by
    by_cases hi : rowEnabled T D.date D.allow M r i
    · simpa only [row, ite_eq_left hi] using
        stationEnvelope_smooth D.pulseLaw L (D.date r i) (1 + D.programV M r i)
    · simpa only [row, ite_eq_right hi] using (contDiff_const : ContDiff ℝ 2 (fun _ : ℝ => (0 : Op D.lab.H)))
  have hRowPeak (i : G) (t : ℝ) : ‖row i t‖ ≤ unitPrice := by
    by_cases hi : rowEnabled T D.date D.allow M r i
    · simpa only [row, ite_eq_left hi] using
        stationEnvelope_peak D.pulseLaw hL bounds (D.date r i) _ (programOffset_norm D M r hr i) t
    · simpa only [row, ite_eq_right hi, norm_zero] using hPrice
  have trace := (reader_powerTrace D hL M ⟨r, hr⟩).switch
  have hab : a ≤ b := trace.ordered
  have hRowVar (i : G) : (∫ t in a..b, ‖deriv (row i) t‖) ≤ unitPrice := by
    by_cases hi : rowEnabled T D.date D.allow M r i
    · have hEq : row i = envelope c L (D.date r i) D.σ D.h (1 + D.programV M r i) :=
        funext fun _ => ite_eq_left hi
      rw [hEq]
      exact stationEnvelope_variation D.pulseLaw hL bounds (D.date r i) _ (programOffset_norm D M r hr i) hab
    · have hEq : row i = fun _ => 0 := funext fun _ => ite_eq_right hi
      simpa only [hEq, deriv_const, norm_zero, intervalIntegral.integral_zero] using hPrice
  have hCount : (∑ _ : G, unitPrice) = 2 * ((k.s : ℝ) * 5 * A.layout.rows) * c.hbar * R / (L * D.σ) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, G, StationRows.Group,
      Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, unitPrice]
    ring
  have hEq : receiveDrive D M r = fun t => ∑ i : G, row i t := rfl
  refine ⟨fun t => ?_, ?_⟩
  · rw [hEq]
    exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hRowPeak i t)).trans_eq hCount
  · have hStop : b ∈ Icc a b := ⟨hab, le_rfl⟩
    have hVar : (∫ t in a..b, ‖deriv (receiveDrive D M r) t‖) ≤ ∑ _ : G, unitPrice := by
      have hInt (i : G) : IntervalIntegrable (fun t => ‖deriv (row i) t‖) volume a b :=
        ((hSmooth i).deriv' (n := 1)).continuous.norm.intervalIntegrable a b
      calc
        _ ≤ ∫ t in a..b, ∑ i : G, ‖deriv (row i) t‖ := by
          apply intervalIntegral.integral_mono_on hab trace.finite.norm
            ((continuous_finsetSum _ fun i _ => ((hSmooth i).deriv' (n := 1)).continuous.norm).intervalIntegrable a b)
          intro t _
          rw [hEq, deriv_fun_sum (fun i _ => (hSmooth i).differentiable (by norm_num) t)]
          exact norm_sum_le _ _
        _ = ∑ i : G, ∫ t in a..b, ‖deriv (row i) t‖ :=
          intervalIntegral.integral_finsetSum fun i _ => hInt i
        _ ≤ _ := Finset.sum_le_sum fun i _ => hRowVar i
    simpa only [switchVariation, min_self, a, b] using
      (stationSwitchVariation_eq_integral trace hStop).trans_le (ENNReal.ofReal_le_ofReal (hVar.trans_eq hCount))

end QG.Scalar.Measurements.Stations
