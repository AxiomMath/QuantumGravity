import QG.Scalar.Measurements.Stations.Writing.StationCalibratedWriter
import QG.Scalar.Measurements.Stations.Readout.StationCalibratedReader
import QG.Scalar.Measurements.Stations.Writing.StationFreeCharge

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.Canonical.StationSources (corrected)
open QG.ScalarModel.Stations (groupAt)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : Canonical.Background x} {χ : Test} {b : ℝ} {H : Harmonics}
  {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
  {C₅ : Encoder} {L C : ℝ}

theorem stationCalibratedWriter_charge {σ : ℝ} {h : ℝ → ℝ}
    (A : Slots P k) (E : Code k C₅) (θ : P.box) (hL : 0 < L) (T : OscFrame w k.Ports)
    (a : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary sectors basis) (hC : 0 < C)
    (hwidth : let r := k.s*b/((N:ℝ)*k.m)
      r/C ≤ 2*σ ∧ 2*σ ≤ C*r ∧ pulse h σ ∧ 3*σ < P.time)
    (sources : A.layout.Ports → Bool →
      StationPlacement.CompactAxis (P.D θ.val) S L (2*σ) σ)
    (hsite : ∀ j s, ∃ ε > (0:ℝ), ∀ t ∈ Set.Icc (2*σ-σ) (2*σ+σ),
      t ∈ (P.D θ.val).slab ∧ ∀ y ∈ (sources j s).footprint t,
        Metric.ball (t,y) ε ⊆ (P.D θ.val).domain)
    (error : ℝ)
    (hinstalled : corrected b L error
      (fun i : k.Ports × Bool => held S P θ L (2*σ) (A.sample θ i.1 i.2))
      (fun i => A.layout.selected (fun j => (sources j i.2).axis) i.1)
      (fun i => if i.2 then T.p i.1 else T.q i.1))
    {ref : Apparatus x}
    (Q : ∀ j, Central (w := w) ref (returnedGroup w S (P.z θ.val) L (2*σ) T (groupAt k j none)))
    (hscale : ∀ j,
      let scale := (N:ℝ)*k.m/(b*k.s)
      let gap := stationBeforeMean (Q j) - stationAfterMean (Q j)
      scale/C ≤ gap ∧ gap ≤ C*scale) :
    ∃ Q' : Canonical.WriterAdmission.FreeCharge
      (stationCalibratedWriter A E θ hL T a sectors basis hx hC hwidth sources hsite
        error hinstalled Q hscale), Q'.total.nonnegative := by
  let W := stationCalibratedWriter A E θ hL T a sectors basis hx hC hwidth sources hsite
    error hinstalled Q hscale
  have hb : 0 < b := (P.D θ.val).regular.2.2.2.2.1
  have hGap (j : Fin k.s) : 0 ≤ stationBeforeMean (Q j) - stationAfterMean (Q j) :=
    (show 0 ≤ (N : ℝ) * k.m / (b * k.s) / C by positivity).trans (hscale j).1
  let charge := writerBatteryData (fun j => stationBeforeMean (Q j) - stationAfterMean (Q j)) hGap
  have diagonal := stationBattery_diagonal (ι := k.Ports) x charge (stationWriterFlagKey k) hL
  exact ⟨writerFreeCharge_of_diagonal W _ diagonal, writerFreeCharge_of_diagonal_nonnegative W _ diagonal⟩

theorem stationCalibratedReader_charge {A : Slots P k} {E : Code k C₅} {T : PilotPlan w P N L C}
    (ref : Reader w S A T) (W : ∀ θ : P.box, Writer w S P A E θ L C)
    (a : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary sectors basis) (hL : 0 < L)
    (e₀ : ℝ) (he : 0 ≤ e₀)
    (bound : ∀ M r, r ∈ T.records → ∀ i, stationReferenceReaderGap ref W M r i ≤ e₀) :
    ∃ Q' : Canonical.ReaderAdmission.FreeCharge
      (stationCalibratedReader ref W a sectors basis hx hL e₀ he bound), Q'.total.nonnegative := by
  let D := stationCalibratedReader ref W a sectors basis hx hL e₀ he bound
  let charge := readerBatteryData T.records e₀ he (stationReferenceReaderGap ref W) bound
  have diagonal := stationBattery_diagonal (ι := A.layout.Ports) x charge (stationReaderFlagKey A.layout) hL
  exact ⟨readerFreeCharge_of_diagonal D _ diagonal, readerFreeCharge_of_diagonal_nonnegative D _ diagonal⟩

end QG.Scalar.Measurements.Stations
