import QG.Scalar.Fields.Flight.Instruments.FlightStockDate
import QG.Scalar.Fields.Flight.Instruments.FlightCalibratedWriter

/-! All true writer dates on one installed stock, before any tests on
ordinary state columns. -/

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

theorem flight_writer_stock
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
    ∀ {N : ℕ} {k : Scale N} {U : Slots P k} {C₀ : ℝ}
      {C₅ : Encoder} {M : Code k C₅}
      (θ β : ∀ l, α l → P.box)
      (W : ∀ l i, Writer w S P U M (θ l i) l C₀)
      {J : ∀ l, α l → Hilbert} (R : ∀ l i, Split (W l i).lab.H (J l i) Y)
      (equip : Op (StationEquipment k.Ports (Key k) (Fin k.s) Unit) → Op Y),
      (∀ l i X, Q.left.pull X = (R l i).left.pull ((W l i).lab.split.left.pull X)) →
      (∀ l i j, FlightStockProgram (stationWriterFlagKey k) (W l i).T (groupAt k j none) j
        ⌊C₀*k.m/k.s⌋₊ equip (hl l i) (W l i).lab (R l i) ((W l i).V j)) →
      (∀ l i, (W l i).approximationError ≤ E) →
      (∀ l i j u, let f := dilate l⁻¹ ((W l i).sources j u).axis
        f ∈ D ∧ FlightZeroMean f) →
      ∃ D₀ : Set (Op Y), FlightCompactOperators D₀ ∧
        ∀ l i j, ∀ s ∈ Icc 0 P.time,
          flightWriterRef a F basis hx (W l i) (β l i) (hl l i) (R l i) j s ∈ D₀ := by
  intro P N k U C₀ C₅ M θ β W J R equip hQ hStock hE hRaw
  obtain ⟨D',hD',hd',hLabels⟩ := flight_writer_labels U.layout E hD hd
  let Z := flightReturnedAxes S B D'
  let O := fun j : Fin k.s => flightStockOperators w (stationWriterFlagKey k)
    (groupAt k j none) j ⌊C₀*k.m/k.s⌋₊ Q equip Z
  refine ⟨⋃ j, O j, FlightCompactOperators.iUnion fun j => ?_, ?_⟩
  · exact flight_stock_compact w _ _ _ _ Q equip (stationWriterFlagKey_injective k)
      a F basis hx (lines D' hD' hd').1 (flight_returned_valid S B hd')
  intro l i j s hs
  have ht : s ∈ Icc (-τ) τ :=
    ⟨(neg_nonpos.mpr hτ.le).trans hs.1, hs.2.trans (half_le_self hτ.le)⟩
  apply mem_iUnion.mpr
  refine ⟨j, flight_stock_date (S := S) (B := B) (D := D') (Q := Q)
    (hQ l i) (hStock l i j) a F basis hx (β l i) (2*(W l i).σ) 0 ht ?_⟩
  intro p
  exact (hLabels (hl l i) (hE l i) (fun j t => ((W l i).sources j t).axis)
    (W l i).installed (hRaw l i) (p.1.val,p.2)).1

end QG.Scalar.Fields
