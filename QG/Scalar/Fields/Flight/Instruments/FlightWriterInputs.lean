import QG.Scalar.Measurements.Stations.Writing.StationWriter

/-! Compactness of the input vectors for the fixed writer equipment. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Shares Canonical.Stations QG.Scalar.Measurements.Stations
open Witness (pairWith)
open Records (swapLegs)

set_option autoImplicit false

theorem flight_writer_inputs {c : Constants} (x : Realized c) {N : ℕ} {k : Scale N}
    {C₅ : Encoder} (E : Code k C₅)
    (D₀ : StationBatteryData (Fin k.s) Unit) {l₀ : ℝ} (h₀ : 0 < l₀)
    {I Y : Hilbert}
    (R : Split (stationBatteryApparatus (ι := k.Ports) x D₀ (stationWriterFlagKey k) h₀).H I Y)
    (r : I.E) :
    ∃ Z : Set Y.E, IsCompact Z ∧
      ∀ (D : StationBatteryData (Fin k.s) Unit) {l : ℝ} (hl : 0 < l),
      ∀ v : k.Message.E, ‖v‖ ≤ 1 →
        let J := (stationBatteryApparatus (ι := k.Ports) x D (stationWriterFlagKey k) hl).split
        R.pair (J.pair x.o (stationEncodedIsometry D E v)) r ∈ Z := by
  let J₀ := (stationBatteryApparatus (ι := k.Ports) x D₀ (stationWriterFlagKey k) h₀).split
  let F (v : k.Message.E) : Y.E := R.pair (J₀.pair x.o (stationEncodedIsometry D₀ E v)) r
  have hF : Continuous F :=
    (pairWith R r).continuous.comp
      ((pairWith (swapLegs J₀) x.o).continuous.comp (stationEncodedIsometry D₀ E).continuous)
  refine ⟨F '' Metric.closedBall 0 1, (isCompact_closedBall (0 : k.Message.E) 1).image hF, ?_⟩
  intro D l hl v hv J
  have hNominal : D.nominal = D₀.nominal := Subsingleton.elim _ _
  have hEncode : stationEncodedIsometry D E v = stationEncodedIsometry D₀ E v := by
    unfold stationEncodedIsometry
    rw [hNominal]
  refine ⟨v, Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hv), ?_⟩
  change R.pair (J₀.pair x.o (stationEncodedIsometry D₀ E v)) r =
    R.pair (J₀.pair x.o (stationEncodedIsometry D E v)) r
  rw [hEncode]

end QG.Scalar.Fields
