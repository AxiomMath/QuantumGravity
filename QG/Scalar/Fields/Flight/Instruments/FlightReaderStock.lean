import QG.Scalar.Fields.Flight.Instruments.FlightStockDate
import QG.Scalar.Fields.Flight.Instruments.FlightRecordSets
import QG.Scalar.Fields.Flight.Instruments.FlightCalibratedReader
import QG.Scalar.Measurements.Stations.Writing.PilotSpace

/-! Uniform enclosure of the retuned reader cuts. The equipment is
fixed per record set. The physical arm bounds make this a finite union. -/

noncomputable section

open Filter Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null ScalarModel.Shares Witness Boson Recognition QG.Approximation
open Canonical.StationSources Canonical.StationFlags Canonical.Stations QG.Scalar.Measurements.Stations
open ScalarModel.Stations (Record groupAt)

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {w : Field x}
  {S : History → Tangent} {e : Canonical.Background x} {χ : Test} {hχ : Completion χ}
  {b τ : ℝ} {p : Param} {B : SeedBox e hχ b τ p}

open private pilot_levels_le from QG.Scalar.Measurements.Stations.Writing.PilotSpace

theorem flight_reader_stock
    (lines : ∀ D : Set Amp, IsCompact (ampLp '' D) → (∀ f ∈ D, Amplitude f) →
      FlightLines w S B D)
    (hτ : 0 < τ) {C : ℝ} {H : Harmonics}
    (A : ∀ θ ∈ Metric.closedBall p B.r, Canonical.Null.Inverse H (B.D θ) true C)
    (I : Band) (hI : I.B ≤ 7*b/8)
    (a : Shear c) (F : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary F basis)
    {D : Set Amp} (hD : IsCompact (ampLp '' D)) (hd : ∀ f ∈ D, Amplitude f)
    {K Y : Hilbert} (Q : Split x.H K Y)
    {α : ℝ → Type*} (hl : ∀ l, α l → 0 < l) (E : ℝ) :
    let P := B.prior hτ A I hI
    ∀ {N : ℕ} (_ : 0 < N) {k : Scale N} {U : Slots P k} {C₀ : ℝ} (_ : 1 ≤ C₀)
      (β : ∀ l, α l → P.box)
      (T : ∀ l, α l → PilotPlan w P N l C₀)
      (L : ∀ l i, Reader w S U (T l i))
      (q : ∀ l, α l → Record) (mask : ∀ l, α l → Mask)
      {J : ∀ l, α l → Hilbert} (R : ∀ l i, Split (L l i).lab.H (J l i) Y)
      (equip : ∀ r : Finset Record, Op (StationEquipment U.layout.Ports U.layout.Keys
        (Canonical.StationRows.Group k U.layout.rows) (StationReaderSlot r)) → Op Y),
      (∀ l i X, Q.left.pull X = (R l i).left.pull ((L l i).lab.split.left.pull X)) →
      (∀ l i j, FlightStockProgram (stationReaderFlagKey U.layout) ((L l i).frame (q l i) j)
        (U.layout.group j) j ⌊C₀*k.cols⌋₊ (equip (T l i).records) (hl l i)
        (L l i).lab (R l i) ((L l i).programV (mask l i) (q l i) j)) →
      (∀ l i, q l i ∈ (T l i).records) → (∀ l i, (L l i).approximationError ≤ E) →
      (∀ l i r j u, let f := dilate l⁻¹ ((L l i).sources (q l i) r j u).axis
        f ∈ D ∧ FlightZeroMean f) →
      ∃ D₀ : Set (Op Y), FlightCompactOperators D₀ ∧
        ∀ l i j, ∀ s ∈ Icc 0 P.time, flightReaderRef a F basis hx (L l i) (β l i)
          (hl l i) (R l i) (q l i) (mask l i) j s ∈ D₀ := by
  intro P N hN k U C₀ hC β T L q mask J R equip hQ hStock hq hE hRaw
  let ι := Canonical.StationRows.Group k U.layout.rows
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  obtain ⟨A₀,hA₀,hSets⟩ := flight_record_sets ⌊C₀ * (N:ℝ)^4⌋₊
  let : Finite ↥A₀ := hA₀
  have hR (l : ℝ) (i : α l) : (T l i).records ∈ A₀ := by
    apply hSets
    intro j r
    rw [((T l i).limits.2.2 j r).2.2.1]
    exact Nat.le_floor (pilot_levels_le (T l i) hN' hC j)
  choose D' hD' hd' hLabels using fun j : ι =>
    flight_corrected_labels (ι := ↥(U.layout.group j)) E hD hd
  let Z := fun j => flightReturnedAxes S B (D' j)
  let O := fun (j : ι) (r : ↥A₀) => flightStockOperators w (stationReaderFlagKey U.layout)
    (U.layout.group j) j ⌊C₀*k.cols⌋₊ Q (equip r.val) (Z j)
  refine ⟨⋃ j, ⋃ r, O j r, FlightCompactOperators.iUnion fun j =>
    FlightCompactOperators.iUnion fun r => ?_, ?_⟩
  · exact flight_stock_compact w _ _ _ _ Q (equip r.val) (stationReaderFlagKey_injective U.layout)
      a F basis hx (lines (D' j) (hD' j) (hd' j)).1 (flight_returned_valid S B (hd' j))
  intro l i j s hs
  have ht : s ∈ Icc (-τ) τ :=
    ⟨(neg_nonpos.mpr hτ.le).trans hs.1, hs.2.trans (half_le_self hτ.le)⟩
  refine mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨⟨_,hR l i⟩,?_⟩⟩
  refine flight_stock_date (S := S) (B := B) (D := D' j) (Q := Q)
    (hQ l i) (hStock l i j) a F basis hx (β l i) ((L l i).date (q l i) j)
    (T l i).finish ht ?_
  intro p
  exact (hLabels j (hl l i) (hE l i) ((L l i).setup _ (hq l i) j).2.2.1
    (fun z => hRaw l i j z.1 z.2) p).1

end QG.Scalar.Fields
