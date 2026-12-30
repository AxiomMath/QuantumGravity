import QG.Scalar.Measurements.Stations.Writing.StationWriterMeans

/-! Install a calibrated writer on the given compact axes. The returned
central coordinates are supplied before the apparatus or its levels. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Boson QG.Canonical.Stations
open QG.Canonical.StationSources (corrected)
open QG.ScalarModel.Stations (groupAt)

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

/-- The only calibration inequality is on numerical covariance
contractions. It is independent of the final levels and of the message. -/
def stationCalibratedWriter (a : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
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
    Writer w S P A E θ L C := by
  let before j := stationBeforeMean (Q j)
  let after j := stationAfterMean (Q j)
  have hb : 0 < b := (P.D θ.val).regular.2.2.2.2.1
  have hgap (j) : 0 ≤ before j - after j := le_trans (by positivity) (hscale j).1
  let charge := writerBatteryData (fun j => before j - after j) hgap
  let lab := stationBatteryApparatus (ι := k.Ports) x charge (stationWriterFlagKey k) hL
  let R j := Classical.choice (stationReturn_exists a sectors basis hx lab S (P.z θ.val)
    hL (2*σ) T (groupAt k j none))
  refine stationWriter A E θ hL T before after hgap hwidth
    (writer_held_selectedAxes A θ hL (2*σ)) sources hsite error hinstalled
    (fun j => stationInstallCentral (Q j) lab) R ?_ hscale
  intro j u hu
  let X := stationBatteryExchange x charge (stationWriterFlagKey k) hL T
    (groupAt k j none) j ⌊C*k.m/k.s⌋₊
  exact stationWriter_means charge E hL a sectors basis hx T (j,none) X.sharpSpec
    (stationReturnedGroup_shift S (P.z θ.val) hL (2*σ) T (groupAt k j none)) (R j) (Q j) u hu

end QG.Scalar.Measurements.Stations
