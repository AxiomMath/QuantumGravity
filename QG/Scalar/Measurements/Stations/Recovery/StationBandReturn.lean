import QG.Scalar.Measurements.Stations.Pulses.StationPredictionGeometry

/-! Return an installed axis and its predicted comparison through the same true inverse. -/

noncomputable section
open MeasureTheory
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.ScalarModel.Stations (groupAt Record)
open private equatorialWriter_valid equatorialReader_valid from
  QG.Scalar.Measurements.Stations.Pulses.StationPredictionGeometry

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
  {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
  {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
  {θ : P.box} {T : PilotPlan w P N L C}

theorem stationWriterGroup_change (W : Writer w S P A E θ L C) (hL : 0 < L)
    (β : P.box) (s : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hInv : ∀ f, Amplitude f →
      normAmp ((S [(P.z β.val,2*W.σ+s)]).inverse f) ≤ K * normAmp f)
    (i : Fin k.s) (j : AxisIndex ↥(groupAt k i none)) :
    normAmp (returnedGroup w S (P.z β.val) L (2*W.σ) W.T (groupAt k i none) s j -
      (S [(P.z β.val,2*W.σ+s)]).inverse ((S [(P.z θ.val,2*W.σ)]).direct
        (stationEquatorialWriterAxes A θ i j))) ≤ K * W.approximationError := by
  have he := (W.installed.2.1 (j.1.val,j.2)).2.2.2
  rw [W.central j.1.val j.2] at he
  unfold returnedGroup
  exact stationReturnedAxis_change _ _ hL hK hInv (stationAxis_valid W.T.skew _)
    (equatorialWriter_valid i j) he

theorem stationReaderGroup_change (D : Reader w S A T) (hL : 0 < L)
    (r : Record) (hr : r ∈ T.records) (i : StationRows.Group k A.layout.rows)
    (β : P.box) (s : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hInv : ∀ f, Amplitude f →
      normAmp ((S [(P.z β.val,D.date r i+s)]).inverse f) ≤ K * normAmp f)
    (j : AxisIndex ↥(A.layout.group i)) :
    normAmp (returnedGroup w S (P.z β.val) L (D.date r i) (D.frame r i) (A.layout.group i) s j -
      (S [(P.z β.val,D.date r i+s)]).inverse ((S [(P.z (T.estimate r).val,D.date r i)]).direct
        (stationEquatorialReaderAxis A (T.estimate r) (j.1.val,j.2)))) ≤ K * D.approximationError := by
  have he := ((D.setup r hr i).2.2.1.2.1 j).2.2.2
  unfold returnedGroup
  exact stationReturnedAxis_change _ _ hL hK hInv (stationAxis_valid (D.frame r i).skew _)
    (equatorialReader_valid i j) he

end QG.Scalar.Measurements.Stations
