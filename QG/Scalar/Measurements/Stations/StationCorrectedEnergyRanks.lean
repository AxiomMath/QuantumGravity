import QG.Scalar.Measurements.Stations.Writing.StationCalibratedWriter
import QG.Scalar.Measurements.Stations.Readout.StationCalibratedReader

/-! The nominal incoming spectator for either fixed calibration is one complex line. -/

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

theorem stationCalibratedWriter_idle_finrank {σ : ℝ} {h : ℝ → ℝ}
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
    Module.finrank ℂ
      (stationCalibratedWriter A E θ hL T a sectors basis hx hC hwidth sources hsite
        error hinstalled Q hscale).flagIncoming.idle.E = 1 := by
  change Module.finrank ℂ ℂ = 1
  exact Module.finrank_self ℂ

theorem stationCalibratedReader_idle_finrank {A : Slots P k} {E : Code k C₅} {T : PilotPlan w P N L C}
    (ref : Reader w S A T) (W : ∀ θ : P.box, Writer w S P A E θ L C)
    (a : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary sectors basis) (hL : 0 < L)
    (e₀ : ℝ) (he : 0 ≤ e₀)
    (bound : ∀ M r, r ∈ T.records → ∀ i, stationReferenceReaderGap ref W M r i ≤ e₀) :
    Module.finrank ℂ (stationCalibratedReader ref W a sectors basis hx hL e₀ he bound).flagIncoming.idle.E = 1 := by
  change Module.finrank ℂ ℂ = 1
  exact Module.finrank_self ℂ

end QG.Scalar.Measurements.Stations
