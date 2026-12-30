import QG.Scalar.Measurements.Stations.Readout.StationCalibratedReader
import QG.Scalar.Measurements.Stations.Pulses.StationIncoming

/-! Match the installed flag levels to both predicted means and expose the
physical incoming stock price. -/

noncomputable section
open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Boson QG.Canonical.Stations
open QG.ScalarModel.Stations (Record)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : QG.Canonical.Background x} {χ : Test} {b : ℝ} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ}
    {A : Slots P k} {E : Code k C₅} {T : PilotPlan w P N L C}

local notation "Row" => QG.Canonical.StationRows.Group k A.layout.rows

variable (ref : Reader w S A T) (W : ∀ θ : P.box, Writer w S P A E θ L C)
    (a : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary sectors basis) (hL : 0 < L)
    (e₀ : ℝ) (he : 0 ≤ e₀)
    (bound : ∀ M r, r ∈ T.records → ∀ i, stationReferenceReaderGap ref W M r i ≤ e₀)

local notation "Installed" => stationCalibratedReader ref W a sectors basis hx hL e₀ he bound
local notation "Charge" => readerBatteryData T.records e₀ he (stationReferenceReaderGap ref W) bound

/-- The computed reference difference is exactly the drop in installed flag
energy. The two installed means use the original chronological list. -/
theorem stationCalibratedReader_predicted (M : Mask) (r : Record) (hr : r ∈ T.records) (i : Row) :
    predictedBattery (Installed) (W (T.estimate r)) M r i := by
  have hs : x.F = sectors.fock c.hbar := by
    unfold Realized.F
    rw [hx]
    rfl
  apply stationPredictionReader_of_gap (Installed) (W (T.estimate r)) sectors hs hL M r hr i
  rw [stationCalibratedReader_incoming, stationCalibratedReader_outgoing ref W a sectors basis
    hx hL e₀ he bound M r hr i, sub_sub_cancel, stationCalibratedReader_earlier,
    stationCalibratedReader_mean, stationCalibratedReader_mean]
  exact stationReferenceReaderGap_mem ref W M r hr i

/-- Every all-true group enters at the common cap. This is the resulting
physical stock energy, including groups omitted by a later mask. -/
def stationCalibratedReaderIncomingCap (c : Constants) (A : QG.Canonical.StationRows.Layout k)
    (L e₀ : ℝ) : ℝ :=
  c.hbar / L * ((Fintype.card (QG.Canonical.StationRows.Group k A.rows) : ℝ) * e₀)

theorem stationCalibratedReader_stockMean :
    (Installed).stock.mean (Installed).lab.A =
      ENNReal.ofReal (stationCalibratedReaderIncomingCap c A.layout L e₀) := by
  rw [readerStock_mean (Installed) (stationBatteryIncoming_idle (ι := A.layout.Ports)
    x (Charge) (stationReaderFlagKey A.layout) hL)]
  simp only [stationCalibratedReader_incoming, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    stationCalibratedReaderIncomingCap]

theorem stationCalibratedReader_stockBound :
    MeanBound (Installed).stock (Installed).lab.A
      (stationCalibratedReaderIncomingCap c A.layout L e₀) :=
  ⟨(stationCalibratedReader_stockMean ref W a sectors basis hx hL e₀ he bound).le,
    mul_nonneg (div_nonneg c.quantum.le hL.le) (mul_nonneg (Nat.cast_nonneg _) he)⟩

end QG.Scalar.Measurements.Stations
