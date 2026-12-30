import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStrictPlacedIncident

/-! The common strict frontier constructed from the ordered installed output. -/

noncomputable section

open MeasureTheory
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Recognition
open QG.Canonical.BH.IdleLaw (Opening Feed Live terminalMeasure)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalStrictOrderedFrontier

open QG.Scalar.Integration (PhysicalPolygonReadData)
open PhysicalStrictInstalledMenu (FrontierClock)
open PhysicalStrictOmission (History HistoryAt histories pathAt)
open PhysicalStrictPlacedIncident (terminalCoordinate terminalRead
  installed_slot_of_ordered_probe)
open PhysicalPolygonResidualCoefficients (CoefficientIdentity)
open PhysicalPolygonRead (jointCut)
open PhysicalStrictSectionGram (timedWordProjection)
open QG.Scalar.Evaporation.ClockFiniteColumns (BodyClock BodyDim)
open QG.Scalar.Evaporation.ClockEntangledMean (gridContact)
open StrictMixerPath (amplitude)

set_option autoImplicit false
set_option maxHeartbeats 300000

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

section Assemble

private theorem sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    [∀ i, AddCommGroup (E i)] (v : PiLp 2 E) :
    (∑ t, PiLp.single 2 t (v t)) = v := by
  apply WithLp.ofLp_injective
  rw [WithLp.ofLp_sum]
  funext k
  rw [Finset.sum_apply, Finset.sum_eq_single k]
  · exact Pi.single_eq_same k (v k)
  · intro t _ h
    exact Pi.single_eq_of_ne h.symm (v t)
  · simp

variable {s : IdleLaw.Setting} {d : Mesh s} {D : Allocation d} {J : Finset ℕ}
  {frame : Measure Mat3} {fibre : QG.Scalar.Evaporation.ClockTest → Hilbert}
  (P : FrontierClock D J frame fibre) (F : Barrier)

local notation "Dim" => BodyDim d (J := J)

/-- The original placed column written in the terminal charge and body
coordinates. The path amplitude acts on each incident axis coherently. -/
theorem placedColumn_eq_sum
    (e : ∀ j t, HistoryAt P.family t → Fin (Dim P.start) → (P.spectator j t).E)
    (j : QG.Scalar.Evaporation.ClockTest) (U : MixerTuple Dim) :
    P.place j (QG.Scalar.Evaporation.ClockFiniteColumns.column D F P.path e j U) =
      ∑ t, ∑ k : Fin (Dim t), ∑ i : HistoryAt P.family t, ∑ a : Fin (Dim P.start),
        amplitude (gridContact D F) (P.path j t i) U k a • terminalCoordinate P j t k (e j t i a) := by
  let v := QG.Scalar.Evaporation.ClockFiniteColumns.column D F P.path e j U
  have houter : P.place j v = ∑ t, P.place j (PiLp.single 2 t (v t)) := by
    rw [← map_sum]
    exact congrArg (P.place j) (sum_single v).symm
  have hinner (t : J) :
      P.place j (PiLp.single 2 t (v t)) =
        ∑ k : Fin (Dim t), terminalCoordinate P j t k (v t k) := by
    let C : (PiLp 2 fun _ : Fin (Dim t) => (P.spectator j t).E) →ₗ[ℂ]
        BodyClock d (fun t => (P.spectator j t).E) := {
      toFun := fun w => PiLp.single 2 t w
      map_add' := fun _ _ => PiLp.single_add 2 t
      map_smul' := fun _ _ => by
        simp only [RingHom.id_apply, PiLp.single, Pi.single_smul, WithLp.toLp_smul]
    }
    change P.place j (C (v t)) = ∑ k, P.place j (C (PiLp.single 2 k (v t k)))
    rw [← map_sum, ← map_sum]
    exact congrArg (fun y => P.place j (C y)) (sum_single (v t)).symm
  rw [houter]
  simp_rw [hinner]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro k _
  simp only [v, QG.Scalar.Evaporation.ClockFiniteColumns.column, PiLp.toLp_apply, WithLp.ofLp_sum, Finset.sum_apply,
    QG.Scalar.Evaporation.ClockEntangledMean.column, map_sum, map_smul]

end Assemble

section Installed

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {L : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f L F} {s : IdleLaw.Setting}
  {P₀ : Opening B s} {b : Radius} {p : Body.Calibration b}
  (G : Feed p P₀) (K : PhysicalPolygonReadData P₀)
  (D : Allocation P₀.d) (J : Finset ℕ) (frame : Measure Mat3) (fibre : QG.Scalar.Evaporation.ClockTest → Hilbert)

local notation "Dim" => BodyDim (Opening.d P₀) (J := J)
local notation "At" => fun start stop depth t => HistoryAt (histories D (start := start) stop depth) t
local notation "Output" => fun j => Lp (Hilbert.E (fibre j)) 2 (terminalMeasure frame)

/-- One physical routed frontier for the seven tests. The incident output,
ordered slot and timed word record are shared. Each test specifies the
measured terminal put and the charge and mode windows that it reads. -/
structure Installed where
  start : J
  stop : History start → Prop
  depth : ℕ
  accept : QG.Scalar.Evaporation.ClockTest → History start → Prop
  spectator : QG.Scalar.Evaporation.ClockTest → J → Hilbert
  reference : ∀ (j : QG.Scalar.Evaporation.ClockTest) (t : J), At start stop depth t → Fin (Dim start) → (spectator j t).E
  place : ∀ j, BodyClock P₀.d (fun t => (spectator j t).E) →ₗᵢ[ℂ] Output j
  terminal : ∀ t, Fin (Dim t)
  put : ∀ (j : QG.Scalar.Evaporation.ClockTest) (_ : J), x.H.E →L[ℂ] Output j
  harmonics : Harmonics
  spacing_pos : 0 < spacing s
  charge : QG.Scalar.Evaporation.ClockTest → J → Set Four
  charge_measurable : ∀ j t, MeasurableSet (charge j t)
  modes : QG.Scalar.Evaporation.ClockTest → J → Set QG.Scalar.Evaporation.SlotMode
  words : ∀ t, At start stop depth t → ℕ → IdleLaw.Word
  slot : ∀ t, At start stop depth t → Fin (Dim start) → Slot
  out : ∀ t, At start stop depth t → Fin (Dim start) → x.H.E
  ordered : ∀ t i a, CoefficientIdentity G (G.bodies.axis start.val a) (slot t i a)
    (K.read.view (slot t i a) (out t i a))

namespace Installed

variable {G K D J frame fibre} (I : Installed G K D J frame fibre)

local notation "IAt" => At I.start I.stop I.depth

/-- The same installed part is cut in four-charge and then in timed word. -/
def cut (j : QG.Scalar.Evaporation.ClockTest) (t : J) (i : IAt t) (a : Fin (Dim I.start)) : x.H.E :=
  timedWordProjection (d := P₀.d) x I.harmonics I.spacing_pos (I.modes j t) (I.words t i)
    (jointCut (s := s) (I.charge_measurable j t) (K.read.part (I.slot t i a) (I.out t i a)))

/-- Construct the frontier sections by reading the installed output on
the chosen terminal coordinate after both physical cuts. -/
def frontier : FrontierClock D J frame fibre :=
  let P : FrontierClock D J frame fibre := {
    start := I.start
    stop := I.stop
    depth := I.depth
    accept := I.accept
    spectator := I.spectator
    reference := I.reference
    place := I.place
    sections := I.reference
  }
  { P with sections := fun j t i a =>
      terminalRead P j t (I.terminal t) (I.put j t) (I.cut j t i a) }

theorem frontier_section_eq (j : QG.Scalar.Evaporation.ClockTest) (t : J) (i : IAt t) (a : Fin (Dim I.start)) :
    I.frontier.sections j t i a =
      terminalRead I.frontier j t (I.terminal t) (I.put j t) (I.cut j t i a) := rfl

/-- The projected terminal probe equation holds by construction on the cut
installed output. -/
theorem frontier_terminal_probe (j : QG.Scalar.Evaporation.ClockTest) (t : J) (i : IAt t)
    (a : Fin (Dim I.start)) (u : (I.spectator j t).E) :
    ⟪u, I.frontier.sections j t i a⟫_ℂ =
      ⟪terminalCoordinate I.frontier j t (I.terminal t) u, I.put j t (I.cut j t i a)⟫_ℂ :=
  ((terminalCoordinate I.frontier j t (I.terminal t)).toContinuousLinearMap.adjoint_inner_right
    u (I.put j t (I.cut j t i a)))

/-- The actual output literally sums the read of each cut installed part at
the original path amplitude, before applying any acceptance mask. -/
theorem tests_actual_eq_physical_sum (F : Barrier) (j : QG.Scalar.Evaporation.ClockTest) (U : MixerTuple Dim) :
    (I.frontier.tests F).actual j U =
      ∑ t, ∑ k : Fin (Dim t), ∑ i : IAt t, ∑ a : Fin (Dim I.start),
        amplitude (gridContact D F) (pathAt i) U k a •
          terminalCoordinate I.frontier j t k
            (terminalRead I.frontier j t (I.terminal t) (I.put j t) (I.cut j t i a)) := by
  rw [I.frontier.tests_actual, placedColumn_eq_sum]
  rfl

/-- The ideal output retains the canonical reference on precisely the
original accepted histories of the same frontier. -/
theorem tests_ideal_eq_reference_sum (F : Barrier) (j : QG.Scalar.Evaporation.ClockTest) (U : MixerTuple Dim) :
    (I.frontier.tests F).ideal j U =
      ∑ t, ∑ k : Fin (Dim t), ∑ i : IAt t, ∑ a : Fin (Dim I.start),
        amplitude (gridContact D F) (pathAt i) U k a •
          terminalCoordinate I.frontier j t k
            (if I.accept j i.val.val then I.reference j t i a else 0) := by
  rw [I.frontier.tests_ideal, placedColumn_eq_sum]
  rfl

/-- The retained output uses the same physical reads on the original
accepted histories. -/
theorem retained_eq_physical_sum (F : Barrier) (j : QG.Scalar.Evaporation.ClockTest) (U : MixerTuple Dim) :
    I.frontier.retained F j U =
      ∑ t, ∑ k : Fin (Dim t), ∑ i : IAt t, ∑ a : Fin (Dim I.start),
        amplitude (gridContact D F) (pathAt i) U k a •
          terminalCoordinate I.frontier j t k (if I.accept j i.val.val then
            terminalRead I.frontier j t (I.terminal t) (I.put j t) (I.cut j t i a) else 0) := by
  rw [FrontierClock.retained, placedColumn_eq_sum]
  rfl

/-- The omitted contribution uses the same cut installed part and path
amplitude on the exact complement of the retained history event. -/
theorem omitted_eq_physical_sum (F : Barrier) (j : QG.Scalar.Evaporation.ClockTest) (U : MixerTuple Dim) :
    I.frontier.omitted F j U =
      ∑ t, ∑ k : Fin (Dim t), ∑ i : IAt t, ∑ a : Fin (Dim I.start),
        amplitude (gridContact D F) (pathAt i) U k a •
          terminalCoordinate I.frontier j t k (if I.accept j i.val.val then 0 else
            terminalRead I.frontier j t (I.terminal t) (I.put j t) (I.cut j t i a)) := by
  change I.frontier.place j (QG.Scalar.Evaporation.ClockFiniteColumns.column D F I.frontier.path
    (QG.Scalar.Evaporation.ClockOmittedHistories.omitted I.frontier.sections
      (fun j _ i => I.accept j i.val.val)) j U) = _
  rw [placedColumn_eq_sum]
  rfl

end Installed

end Installed

section Stationary

open PhysicalStationaryOpening (Family)
open private late from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening
open PhysicalStrictSectionGram (readStrictWords strictWords)
open PhysicalStrictPlacedIncident (effectSectionBound_of_installed_read)
open PhysicalPolygonOccupationScreen (Admitted)
open PhysicalPolygonSlotGram (SlotProfile)
open PhysicalPolygonResidualSupport (Windows)
open PhysicalOrderedSlotRealization (literalColumn)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {L : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f L F}
  (A : Family B) (key : Live B) {b : Radius} {p : Body.Calibration b}

local notation "Base" => A.table.atKey key

variable {G : Feed (B := B) (s := key.val) p (A.table.atKey key)}
  {K : PhysicalPolygonReadData (B := B) (key := key.val) (A.table.atKey key)}
  {D : Allocation (s := key.val) (Opening.d (A.table.atKey key))}
  {J : Finset ℕ} {frame : Measure Mat3} {fibre : QG.Scalar.Evaporation.ClockTest → Hilbert}
  (I : Installed G K D J frame fibre)

/-- The ordered probes identify the constructed section with the read of
the cut literal stationary column on the original polygon measure. -/
theorem frontier_section_eq_literalColumn (hw : Windows key.val G.bodies.C)
    (profiles : ∀ z, SlotProfile K.insertion (fun odd n => Admitted (A.table.atKey key).polygonChart c odd n) z)
    (j : QG.Scalar.Evaporation.ClockTest) (t : J) (i : HistoryAt I.frontier.family t)
    (a : Fin (BodyDim (Opening.d Base) (J := J) I.start)) :
    I.frontier.sections j t i a =
      terminalRead I.frontier j t (I.terminal t) (I.put j t)
        (timedWordProjection (d := Opening.d Base) x I.harmonics I.spacing_pos
          (I.modes j t) (I.words t i)
          (jointCut (s := key.val) (I.charge_measurable j t)
            (literalColumn A key G (G.bodies.axis I.start.val a) hw (I.slot t i a)))) := by
  have hpart :=
    (installed_slot_of_ordered_probe A key G K profiles hw _ _ _ (I.ordered t i a)).2
  calc
    _ = terminalRead I.frontier j t (I.terminal t) (I.put j t) (I.cut j t i a) :=
      I.frontier_section_eq j t i a
    _ = _ := congrArg (fun v =>
      terminalRead I.frontier j t (I.terminal t) (I.put j t)
        (timedWordProjection (d := Opening.d Base) x I.harmonics I.spacing_pos
          (I.modes j t) (I.words t i) (jointCut (s := key.val) (I.charge_measurable j t) v))) hpart

/-- For the constructed frontier the terminal probes required by the
ordered synthesis estimate follow from the definition of the sections. -/
theorem frontier_effectSectionBound (j : QG.Scalar.Evaporation.ClockTest) (r : J) (N : J → ℕ)
    (hword : ∀ t (i : I.frontier.EffectVisitors j r t),
      readStrictWords (N t) (I.words t i.val) = strictWords (I.frontier.path j t i.val))
    (htest : ∀ t (i : I.frontier.EffectVisitors j r t) n, n < N t →
      ∀ b ∈ (I.words t i.val n).support, ∃ hb : 0 < b.2, (n, ⟨b, hb⟩) ∈ I.modes j t)
    (hput : ∀ t, ‖I.put j t‖ ≤ 1)
    (arm : ∀ t, HistoryAt I.frontier.family t → Fin 2)
    (hslot : ∀ t (i : I.frontier.EffectVisitors j r t)
        (a : Fin (BodyDim (Opening.d Base) (J := J) I.start)),
      I.slot t i.val a = .resident (arm t i.val) I.start.val a.val) :
    I.frontier.EffectSectionBound j r (PhysicalStrictIncidentGram.orderedResidentCost
      A.charts A.copy (late A.charts A.floor key) (A.atKey key) G I.start.val) := by
  refine effectSectionBound_of_installed_read A key G K I.frontier j I.harmonics I.spacing_pos r
    N (I.modes j) I.words hword htest (I.charge j) (I.charge_measurable j) I.terminal
    (I.put j) hput arm I.out ?_ ?_
  · intro t i a
    exact (congrArg (fun z : Slot =>
      CoefficientIdentity G (G.bodies.axis I.start.val a) z (K.read.view z (I.out t i.val a)))
      (hslot t i a)).mp (I.ordered t i.val a)
  · intro t i a u
    refine (I.frontier_terminal_probe j t i.val a u).trans ?_
    exact congrArg (fun z : Slot =>
      ⟪terminalCoordinate I.frontier j t (I.terminal t) u, I.put j t
        (timedWordProjection (d := Opening.d Base) x I.harmonics I.spacing_pos
          (I.modes j t) (I.words t i.val)
          (jointCut (s := key.val) (I.charge_measurable j t) (K.read.part z (I.out t i.val a))))⟫_ℂ)
      (hslot t i a)

end Stationary

end QG.Scalar.Microscopic.PhysicalStrictOrderedFrontier
