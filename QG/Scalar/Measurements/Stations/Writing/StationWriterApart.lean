import QG.Scalar.Measurements.Stations.Writing.StationCalibratedWriter
import QG.Scalar.Measurements.Stations.Writing.StationProgramEntries
import QG.Scalar.Measurements.Stations.Pulses.StationOccupationPrefix

/-! The calibrated writer exchanges commute on distinct groups in the equipment interaction picture. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Boson QG.Canonical.Stations
open QG.Canonical.StationSources (corrected)
open QG.ScalarModel.Stations (groupAt)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open private stationWriterGroups_disjoint from QG.Scalar.Measurements.Stations.Pulses.StationOccupationPrefix

section

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : QG.Canonical.Background x} {χ : Test} {b : ℝ} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C σ : ℝ} {h : ℝ → ℝ}

def StationWriterApart {A : Slots P k} {E : Code k C₅} {θ : P.box}
    (W : Writer w S P A E θ L C) : Prop :=
  ∀ i j : Fin k.s, i ≠ j → ∀ s t,
    StationEquipmentApart W.lab.split
      (pullOp (stationCopyBattery W.lab L 0 s) (W.V i))
      (pullOp (stationCopyBattery W.lab L 0 t) (W.V j))

end

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : QG.Canonical.Background x} {χ : Test} {b : ℝ} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C σ : ℝ} {h : ℝ → ℝ}
    (A : Slots P k) (E : Code k C₅) (θ : P.box) (hL : 0 < L)
    (T : OscFrame w k.Ports)

local notation "Axes" => fun i : k.Ports × Bool =>
  held S P θ L (2*σ) (A.sample θ (Prod.fst i) (Prod.snd i))
local notation "Returns" => fun j => returnedGroup w S (P.z θ.val) L (2*σ) T (groupAt k j none)

theorem stationCalibratedWriter_apart (a : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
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
    StationWriterApart (stationCalibratedWriter A E θ hL T a sectors basis hx hC
      hwidth sources hsite error hinstalled Q hscale) := by
  intro i j hij s t
  let before j := stationBeforeMean (Q j)
  let after j := stationAfterMean (Q j)
  have hb : 0 < b := (P.D θ.val).regular.2.2.2.2.1
  have hgap (j) : 0 ≤ before j - after j := le_trans (by positivity) (hscale j).1
  let charge := writerBatteryData (fun j => before j - after j) hgap
  let lab := stationBatteryApparatus (ι := k.Ports) x charge (stationWriterFlagKey k) hL
  let X (j : Fin k.s) := stationBatteryExchange x charge (stationWriterFlagKey k) hL T
    (groupAt k j none) j ⌊C*k.m/k.s⌋₊
  have hApart := (X i).apart (X j) (stationWriterFlagKey_injective k) hij
    (stationWriterGroups_disjoint k hij) (charge.nominal i) (charge.nominal j) s 0 t 0
  rw [(X i).program_nominal, (X j).program_nominal] at hApart
  change StationEquipmentApart lab.split
    (pullOp (stationCopyBattery lab L 0 s) (X i).cut)
    (pullOp (stationCopyBattery lab L 0 t) (X j).cut)
  exact hApart

end QG.Scalar.Measurements.Stations
