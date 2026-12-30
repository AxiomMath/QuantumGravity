import QG.Scalar.Fields.Flight.Instruments.FlightStockProgram
import QG.Scalar.Measurements.Stations.Writing.StationCalibratedWriter

/-! The calibrated writer's installed nominal stock on the common equipment leg. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Shares ScalarModel.Null Boson Canonical.Stations Canonical.StationFlags QG.Scalar.Measurements.Stations
open Canonical.StationSources (corrected)
open ScalarModel.Stations (groupAt)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : QG.Canonical.Background x} {χ : Test} {b : ℝ} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C σ : ℝ} {h : ℝ → ℝ}
    (A : Slots P k) (E : Code k C₅) (θ : P.box) (hL : 0 < L)
    (T : OscFrame w k.Ports)

local notation "Axes" => fun i : k.Ports × Bool =>
  held S P θ L (2*σ) (A.sample θ (Prod.fst i) (Prod.snd i))
local notation "Returns" => fun j => returnedGroup w S (P.z θ.val) L (2*σ) T (groupAt k j none)

theorem flight_calibrated_writer_stock (a : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary sectors basis) (hC : 0 < C)
    (hwidth : let r := k.s*b/((N:ℝ)*k.m)
              r/C ≤ 2*σ ∧ 2*σ ≤ C*r ∧ pulse h σ ∧ 3*σ < P.time)
    (sources : A.layout.Ports → Bool →
      QG.Canonical.StationPlacement.CompactAxis (P.D θ.val) S L (2*σ) σ)
    (hsite : ∀ j s, ∃ ε > (0:ℝ), ∀ t ∈ Set.Icc (2*σ-σ) (2*σ+σ),
      t ∈ (P.D θ.val).slab ∧ ∀ y ∈ (sources j s).footprint t,
        Metric.ball (t,y) ε ⊆ (P.D θ.val).domain)
    (error : ℝ)
    (hinstalled : corrected b L error (Axes)
      (fun i => A.layout.selected (fun j => (sources j i.2).axis) i.1)
      (fun i => if i.2 then T.p i.1 else T.q i.1))
    {ref : Apparatus x}
    (Q : ∀ j, QG.Canonical.StationFlags.Central (w := w) ref ((Returns) j))
    (hscale : ∀ j,
      let scale := (N:ℝ)*k.m/(b*k.s)
      let gap := stationBeforeMean (Q j) - stationAfterMean (Q j)
      scale/C ≤ gap ∧ gap ≤ C*scale) :
    let W := stationCalibratedWriter A E θ hL T a sectors basis hx hC hwidth sources hsite error hinstalled Q hscale
    ∀ {K Y : Hilbert} (J : Split W.lab.H K Y)
      (equip : Op (StationEquipment k.Ports (Key k) (Fin k.s) Unit) → Op Y),
      (∀ B, equip B = J.left.pull (W.lab.split.right.pull B)) →
      ∀ j, FlightStockProgram (stationWriterFlagKey k) W.T (groupAt k j none) j
        ⌊C*k.m/k.s⌋₊ equip hL W.lab J (W.V j) := by
  intro W K Y J equip hEquip j
  let before j := stationBeforeMean (Q j)
  let after j := stationAfterMean (Q j)
  have hb : 0 < b := (P.D θ.val).regular.2.2.2.2.1
  have hgap (j) : 0 ≤ before j - after j := le_trans (by positivity) (hscale j).1
  let charge := writerBatteryData (fun j => before j - after j) hgap
  let lab := stationBatteryApparatus (ι := k.Ports) x charge (stationWriterFlagKey k) hL
  let X := stationBatteryExchange x charge (stationWriterFlagKey k) hL T
    (groupAt k j none) j ⌊C*k.m/k.s⌋₊
  change FlightStockProgram (stationWriterFlagKey k) T (groupAt k j none) j
    ⌊C*k.m/k.s⌋₊ equip hL lab J X.cut
  rw [← X.program_nominal]
  exact FlightStockProgram.install charge X (charge.nominal j) J hEquip

end QG.Scalar.Fields
