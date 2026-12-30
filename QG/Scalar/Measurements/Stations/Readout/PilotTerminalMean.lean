import QG.Scalar.Measurements.Survey.Estimation.PilotTerminalRead
import QG.Scalar.Measurements.Stations.Readout.ReceiverMixture
import QG.Scalar.Measurements.Survey.Apparatus.PilotSwitchPrice

/-! The actual terminal pilot weights give the free first moment received on the field. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical Canonical.Stations Recognition Witness
open ScalarModel.Stations (Record prefixRecord)
open QG.Scalar.Laboratory.NativePilotAdmission
open private finiteNormalMixture from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateDomination
open private mean_of_weighted_readings from QG.Scalar.Measurements.Stations.Readout.ReceiverMixture
open private sectorMean sectorMean_le_full from QG.Scalar.Measurements.Survey.Apparatus.PilotPriceEnergy
open private pilotFraction_mem from QG.Scalar.Measurements.Survey.Apparatus.PilotSwitchPrice

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b H} {N : ℕ} {L C : ℝ} {T : PilotPlan w P N L C}

/-- The weighted energy of the actual normalized outcomes equals the energy
of the final phase mixture, including all zero-weight records and vetoes. -/
theorem pilotTerminal_mean_eq (T : PilotPlan w P N L C) (pilot : State x.H) :
    (∑ r ∈ T.records, ENNReal.ofReal (T.probability pilot r) *
      (receiverRecordStock T pilot r).mean x.D.energy) =
        sectorMean T pilot 5 (fun r => L * (T.arms 5 r).stop) := by
  let p := T.probability pilot
  let stocks := receiverRecordStock T pilot
  have hMass : ∑ r : ↥T.records, p r.val = 1 :=
    (Finset.sum_coe_sort T.records p).trans (pilot_probability_sum T pilot)
  obtain ⟨τ, hτ⟩ := finiteNormalMixture (fun r : ↥T.records => stocks r.val)
    (fun r => p r.val) (fun r => receiverRecordWeight_nonneg pilot r.val) hMass
  have hRead (B : Op x.H) : τ.read B = ∑ r ∈ T.records, p r • (stocks r).read B := by
    rw [hτ]
    simp only [Complex.real_smul]
    exact Finset.sum_coe_sort T.records (fun r => (p r : ℂ) * (stocks r).read B)
  obtain ⟨σ, hMean, hSigma⟩ := pilotMixture_exists pilot 5 (fun r => L * (T.arms 5 r).stop)
  have hProjections {s : Set ℝ} (hs : MeasurableSet s) :
      τ.read (x.D.energy.P s) = σ.read (x.D.energy.P s) := by
    rw [hRead, hSigma]
    simp_rw [show ∀ r B, p r • (stocks r).read B = pilot.read (oneKraus (T.outcome r) B) from
      fun r B => (receiverRecordStock_read pilot r B).symm]
    have he := congrArg (readFunctional pilot) (pilotTerminal_projection_pull T hs)
    simp only [map_sum, ← Complex.coe_smul, map_smul] at he ⊢
    exact he
  have hLaw : stateLaw τ x.D.energy = stateLaw σ x.D.energy := by
    apply finiteMeasureExt
    intro s hs
    have he := congrArg Complex.re (hProjections hs)
    rw [readProjection _ _ hs, readProjection _ _ hs, Complex.ofReal_re, Complex.ofReal_re] at he
    exact he
  calc
    _ = τ.mean x.D.energy :=
      (mean_of_weighted_readings _ _ (fun r _ => receiverRecordWeight_nonneg pilot r) _ _ _ hRead).symm
    _ = σ.mean x.D.energy := by rw [trueMean, trueMean, hLaw]
    _ = _ := hMean

/-- The complete pilot transmits the entering field allowance and only the
actual variation allowance to the averaged receiver record stock. -/
theorem pilotTerminal_mean_le_reserved (T : PilotPlan w P N L C)
    (traces : AuthorizedSwitchTraces T) (hL : 0 < L) (pilot : State x.H)
    {base writerAllowance pilotAllowance : ℝ}
    (incoming : MeanBound pilot x.D.energy (base + writerAllowance))
    (hPilotAllowance : 0 ≤ pilotAllowance)
    (variation : (∑ i, pilotStageVariation T pilot i) ≤ ENNReal.ofReal pilotAllowance) :
    (∑ r ∈ T.records, ENNReal.ofReal (T.probability pilot r) *
        (receiverRecordStock T pilot r).mean x.D.energy) ≤
      ENNReal.ofReal (base + writerAllowance + pilotAllowance) := by
  rw [pilotTerminal_mean_eq, ENNReal.ofReal_add incoming.2 hPilotAllowance]
  have hOne : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hStop (r : Record) : L * (T.arms 5 r).stop ∈
      Icc (L * (T.arms 5 r).start) (L * (T.arms 5 r).stop) := by
    simpa only [sub_self, zero_mul, one_mul, zero_add] using pilotFraction_mem (T := T) hL hOne 5 r
  exact (sectorMean_le_full traces pilot hL 5 _ hStop).trans (add_le_add incoming.1 variation)

end QG.Scalar.Measurements.Stations
