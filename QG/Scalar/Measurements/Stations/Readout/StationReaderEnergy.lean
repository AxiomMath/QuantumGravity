import QG.Scalar.Measurements.Stations.Cells.StationColumnRegular
import QG.Scalar.Measurements.Stations.Readout.StationReaderGap

/-! Strong velocities at the actual predicted dates and on the actual
corrected receiver columns. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null ScalarModel.Shares QG.Boson Canonical Canonical.Stations Canonical.StationFlags
open QG.Scalar.Geometry
open ScalarModel.Stations (Record groupAt)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 3072

variable {c : Constants} {x : Realized c} {F : EinsteinFlow c}
  {e : Canonical.Background x} {S : History → Tangent} {w : Field x}
  {χ : Test} {b L C : ℝ} {H : Harmonics} {P : Prior e χ b H}
  {N : ℕ} {k : Scale N} {A : Slots P k} {T : PilotPlan w P N L C}
  {C₅ : Encoder} {E : Code k C₅}

local notation "Row" => StationRows.Group k A.layout.rows

theorem stationWriter_inside {θ : P.box} (W : Writer w S P A E θ L C) :
    2*W.σ ∈ Ioo 0 P.time := by
  have hs := W.length.2.2.1.1
  exact ⟨by positivity, by linarith only [hs,W.length.2.2.2]⟩

theorem stationReader_inside (D : Reader w S A T)
    (r : Record) (hr : r ∈ T.records) (i : Row) : D.date r i ∈ Ioo 0 P.time := by
  have hf := (T.limits.1.trans (T.limits.2.2 0 r).1).trans_lt
    ((T.arms 0 r).forward.trans_le (T.limits.2.2 0 r).2.1)
  have hi := (D.place.2.2.2.2 r hr).1 i
  exact ⟨by linarith only [hf,hi.1,D.pulseLaw.1], by linarith only [hi.2.1,D.pulseLaw.1]⟩

/-- The size threshold and graph constant are fixed before the prior,
the array, all three clocks and the adaptive programme. -/
theorem stationReader_velocity_bound (w : Field x) (hF : QG.Scalar.Integration.PilotBounds F e S) :
    ∃ δ > 0, ∃ M > 0, ∀ {χ : Test} {b : ℝ} {H : Harmonics} {P : Prior e χ b H}
      {N : ℕ} {k : Scale N} {A : Slots P k} {L C : ℝ} {T : PilotPlan w P N L C}
      (D : Reader w S A T), 0 < L → ∀ r ∈ T.records,
      xNorm 6 (energyData c (P.z (T.estimate r).val)) ≤ δ →
      Nonempty (StationEquatorFamily (P.D (T.estimate r).val)) →
      ∀ i, ∀ R ≥ 0,
      (∀ j : AxisIndex ↥(A.layout.group i),
        let q := stationColumnEnergy L (D.frame r i) (j.1.val,j.2)
        M * (normAmp q * xNorm 1 q) ≤ (R*((N:ℝ)/b))^2) →
      ∀ j, normAmp (stationVelocity (D.quadratic r i) j) ≤ R*((N:ℝ)/b) := by
  obtain ⟨δ,hδ,M,hM,h⟩ := stationGroup_energy_bounds (w := w) hF
  refine ⟨δ,hδ,M,hM,?_⟩
  intro χ b H P N k A L C T D hL r hr hz hU i R hR hm j
  have hb : 0 < b := (P.D (T.estimate r).val).regular.2.2.2.2.1
  have ht := stationReader_inside D r hr i
  have hs := stationReaderColumns_regular (A := A) (T := T) hF hL r hU D.date i
    (Ioo_subset_Icc_self ht) (D.frame r i) D.sources (D.setup r hr i).2.2.1
  have hv := h (P := P) (T.estimate r) hz _ ht _ hL D.lab (D.frame r i)
    (A.layout.group i) hs (D.quadratic r i) j
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) (hv.2.trans (hm j))

end QG.Scalar.Measurements.Stations
