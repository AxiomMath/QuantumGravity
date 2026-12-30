import QG.Scalar.Measurements.Stations.Recovery.StationEncodedMoments
import QG.Scalar.Measurements.Stations.Writing.StationPowerSupply
import QG.Scalar.Measurements.Stations.Writing.WriterEvolution
import QG.Cutoffs.Trial

/-! The simultaneous writer, with the logical stock, one-slot flags and actual entrance state. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical
open QG.ScalarModel.Null QG.Canonical.Stations QG.Witness
open QG.ScalarModel.Stations (Record groupAt envelope)
open MeasureTheory

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
  {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
  {C₅ : Encoder} {L C : ℝ}

/-- The writer uses no retuning slots. The sole false level is the ground state. -/
def writerBatteryData {s : ℕ} (gap : Fin s → ℝ) (hg : ∀ j, 0 ≤ gap j) :
    StationBatteryData (Fin s) Unit where
  nominal _ := ()
  level j y _ := if y then gap j else 0
  nonnegative j y _ := by split <;> [exact hg j; exact le_rfl]

def stationEntranceBlank (w : Field x) (z : Label) (L : ℝ) : State x.H :=
  Density.pure (entrance w z L x.o) (((entrance w z L).norm_map x.o).trans (QG.Cutoffs.vacuumNorm x.D))

theorem stationEntranceBlank_prepared (θ : P.box) :
    blank w P θ L (stationEntranceBlank w (P.z θ.val) L) :=
  fun B => pureRead _ _ B

variable (A : Slots P k) (E : Code k C₅) (θ : P.box) (hL : 0 < L) {σ : ℝ} {h : ℝ → ℝ}
  (T : OscFrame w k.Ports) (before after : Fin k.s → ℝ)
  (hgap : ∀ j, 0 ≤ before j - after j)

local notation "Charge" => writerBatteryData (fun j => before j - after j) hgap
local notation "Lab" => stationBatteryApparatus (ι := k.Ports) x Charge (stationWriterFlagKey k) hL
local notation "Swaps" => fun j : Fin k.s =>
  stationBatteryExchange x Charge (stationWriterFlagKey k) hL T (groupAt k j none) j ⌊C*k.m/k.s⌋₊
local notation "Axes" => fun i : k.Ports × Bool => held S P θ L (2*σ) (A.sample θ (Prod.fst i) (Prod.snd i))
local notation "Returns" => fun j => returnedGroup w S (P.z θ.val) L (2*σ) T (groupAt k j none)

set_option maxHeartbeats 1200000 in
/-- The remaining physical inputs are on the installed axes and their exact
returned quadratics. All price and space tests see this same equipment. -/
def stationWriter
    (hwidth : let a := k.s*b/((N:ℝ)*k.m)
              a/C ≤ 2*σ ∧ 2*σ ≤ C*a ∧ pulse h σ ∧ 3*σ < P.time)
    (hselected : ∀ i s, (Axes) (i,s) =ᵐ[volume]
      A.layout.selected (fun j => held S P θ L (2*σ) (A.rowSample θ j s)) i)
    (sources : A.layout.Ports → Bool → StationPlacement.CompactAxis (P.D θ.val) S L (2*σ) σ)
    (hsite : ∀ j s, ∃ ε > (0:ℝ), ∀ t ∈ Set.Icc (2*σ-σ) (2*σ+σ),
      t ∈ (P.D θ.val).slab ∧ ∀ y ∈ (sources j s).footprint t,
        Metric.ball (t,y) ε ⊆ (P.D θ.val).domain)
    (error : ℝ)
    (hinstalled : StationSources.corrected b L error (Axes)
      (fun i => A.layout.selected (fun j => (sources j i.2).axis) i.1)
      (fun i => if i.2 then T.p i.1 else T.q i.1))
    (Q : ∀ j, StationFlags.Central (w := w) Lab ((Returns) j))
    (R : ∀ j, StationFlags.Return Lab T (groupAt k j none) ((Returns) j))
    (hmean : ∀ j (v : k.Message.E), ‖v‖ = 1 →
      let u := (Lab).split.pair x.o (stationEncodedIsometry Charge E v)
      (Q j).mean u (before j) ∧
        (Q j).mean (pullOp (R j).identify (unitaryOp ((Swaps) j).sharp) u) (after j))
    (hscale : ∀ j,
      let scale := (N:ℝ)*k.m/(b*k.s)
      scale/C ≤ before j - after j ∧ before j - after j ≤ C*scale) :
    Writer w S P A E θ L C := by
  let X := Swaps
  let V := fun j => (X j).cut
  let run := writerEvolution Lab V (fun j => (X j).cutSelf) hL hwidth.2.2.1
  let key := stationWriterFlagKey k
  let hinj := stationWriterFlagKey_injective k
  let field := stationEntranceBlank w (P.z θ.val) L
  let encode := stationEncodedIsometry Charge E
  exact {
    σ := σ
    h := h
    length := hwidth
    lab := Lab
    T := T
    ideal := Axes
    central := fun _ _ => rfl
    selectedAxes := hselected
    sources := sources
    sourceSites := hsite
    approximationError := error
    installed := hinstalled
    R := stationBatteryColumns x Charge key hL
    ports := isometry encode
    fresh := stationEncodedStock_valid x Charge hL E
    V := V
    cuts := fun j => (X j).writerCut
    encoded := encode
    encodedPull := rfl
    letterMoments := Classical.choice (stationEncodedStock_letterMoments Charge E x hL)
    sharp := fun j => (X j).sharp
    sharpAtCentre := fun j => (X j).sharpSpec
    quadratic := Q
    returned := R
    battery := stationBatteryFlag x Charge key hL hinj
    finishedFlag := fun j => stationBatteryExit x Charge key hL hinj j ()
    beforeMean := before
    afterMean := after
    meanAtCentre := fun j v hv =>
      ⟨stationEncodedStock_holds x Charge hL E j x.o v, hmean j v hv⟩
    levels := fun j => ⟨(hscale j).1, (hscale j).2, rfl, rfl⟩
    sharpLevels := fun j => stationBatteryNominal_levels (X j) hinj
    cutLevels := fun j => stationBatteryNominalCut_levels (X j) hinj
    flagIncoming := stationBatteryIncoming x Charge key hL
    flagStock := stationBatteryBank x Charge key hL hinj (Charge).nominal
    flagStockStart := stationEncodedStock_incoming x Charge hL E
    flagExchange := fun j => stationBatteryBank_nominalExchange (X j) hinj
    flagPreserved := fun j =>
      ⟨stationBatteryFlag_preserved (X j) hinj () (Charge).nominal _ (List.mem_cons_self ..),
       stationBatteryFlag_preserved (X j) hinj () (Charge).nominal _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩
    F := envelope c L (2*σ) σ h (∑ j, (1+V j))
    program := rfl
    field := field
    prepared := stationEntranceBlank_prepared θ
    start := isometry encode ∘ (partialExpectation (Records.swapLegs (Lab).split) field).pull
    initial := stationInitializeStock Lab field encode
    U := run.choose
    actual := run.choose_spec.1 }

end QG.Scalar.Measurements.Stations
