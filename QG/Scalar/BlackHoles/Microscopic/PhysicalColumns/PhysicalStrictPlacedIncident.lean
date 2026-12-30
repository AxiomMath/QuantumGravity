import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStrictIncidentGram
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedSlotRealization

/-! Read the original strict-menu incident on its installed resident slot. -/

noncomputable section

open MeasureTheory
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Recognition
open QG.Canonical.BH.IdleLaw (Opening Feed Live places terminalMeasure)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalStrictPlacedIncident

open QG.Scalar.Integration (PhysicalPolygonReadData registeredStationaryCoefficient
  registeredStationaryCoefficient_identity registeredStationaryPlaces_iff)
open PhysicalStationaryOpening (Family)
open private late from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening
open PhysicalPolygonOccupationScreen (Admitted)
open PhysicalPolygonSlotGram (SlotProfile)
open PhysicalPolygonResidualSupport (Windows)
open PhysicalPolygonResidualCoefficients (CoefficientIdentity)
open PhysicalPolygonRead (jointCut)
open PhysicalOrderedCoefficientMap (coefficientIdentity_unique)
open PhysicalOrderedSlotRealization (literalColumn part_eq_slotInsertion view_eq_iff_part_eq)
open PhysicalOrderedFocusedRange (view_slotInsertion)
open PhysicalStrictInstalledMenu (FrontierClock)
open PhysicalStrictSectionGram (timedWordProjection readStrictWords strictWords
  effectSectionBound_of_timedWordRead)
open QG.Scalar.Evaporation.ClockFiniteColumns (BodyClock BodyDim)

set_option autoImplicit false
set_option maxHeartbeats 200000

section Coordinate

variable {s : IdleLaw.Setting} {d : Mesh s} {D : Allocation d} {J : Finset ℕ}
  {frame : Measure Mat3} {fibre : QG.Scalar.Evaporation.ClockTest → Hilbert}
  (P : FrontierClock D J frame fibre) (j : QG.Scalar.Evaporation.ClockTest) (t : J) (k : Fin (BodyDim d t))

local notation "Output" => Lp (Hilbert.E (fibre j)) 2 (terminalMeasure frame)
local notation "Clock" => BodyClock d (fun u => Hilbert.E (P.spectator j u))

/-- Place the spectator at exactly one terminal charge and body coordinate. -/
def terminalCoordinate : (P.spectator j t).E →ₗᵢ[ℂ] Output :=
  (P.place j).comp ({
    toFun := fun v => (PiLp.single 2 t (PiLp.single 2 k v) : Clock)
    map_add' := fun u v => by simp only [PiLp.single_add]
    map_smul' := fun a v => by
      simp only [RingHom.id_apply, PiLp.single, Pi.single_smul, WithLp.toLp_smul]
    norm_map' := fun v => by
      change ‖(PiLp.single 2 t (PiLp.single 2 k v) : Clock)‖ = ‖v‖
      rw [PiLp.norm_single, PiLp.norm_single]
  } : (P.spectator j t).E →ₗᵢ[ℂ] Clock)

/-- Read the spectator component of the supplied physical terminal put. -/
def terminalRead {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (put : E →L[ℂ] Output) : E →L[ℂ] (P.spectator j t).E :=
  (terminalCoordinate P j t k).toContinuousLinearMap.adjoint.comp put

theorem terminalRead_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (put : E →L[ℂ] Output)
    (hput : ‖put‖ ≤ 1) : ‖terminalRead P j t k put‖ ≤ 1 := by
  let C := (terminalCoordinate P j t k).toContinuousLinearMap
  have hC : ‖C.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact (terminalCoordinate P j t k).norm_toContinuousLinearMap_le
  calc
    _ ≤ ‖C.adjoint‖ * ‖put‖ := C.adjoint.opNorm_comp_le put
    _ ≤ 1 * 1 := mul_le_mul hC hput (norm_nonneg put) zero_le_one
    _ = 1 := one_mul 1

/-- The terminal probes test only the chosen coordinate of the physical
output. The equality allows other components in the same terminal output. -/
theorem placed_eq_iff_terminal_probes (e : (P.spectator j t).E) (y : Output) :
    terminalCoordinate P j t k e =
      terminalCoordinate P j t k ((terminalCoordinate P j t k).toContinuousLinearMap.adjoint y) ↔
    ∀ u : (P.spectator j t).E, ⟪u, e⟫_ℂ = ⟪terminalCoordinate P j t k u, y⟫_ℂ := by
  rw [(terminalCoordinate P j t k).injective.eq_iff]
  let C := (terminalCoordinate P j t k).toContinuousLinearMap
  have hinner (u : (P.spectator j t).E) : ⟪u, C.adjoint y⟫_ℂ = ⟪C u, y⟫_ℂ :=
    C.adjoint_inner_right u y
  constructor
  · intro h u
    exact (congrArg (fun v => ⟪u, v⟫_ℂ) h).trans (hinner u)
  · intro h
    exact ext_inner_left ℂ fun u => (h u).trans (hinner u).symm

end Coordinate

section Stationary

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {L : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f L F}
  (A : Family B) (key : Live B) {b : Radius} {p : Body.Calibration b}

local notation "Base" => A.table.atKey key
local notation "Axes" => fun m => Fin (dimension (Opening.d Base) m)
local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

variable (G : Feed (B := B) (s := key.val) p (A.table.atKey key))
variable (K : PhysicalPolygonReadData (B := B) (key := key.val) (A.table.atKey key))
variable (profiles : ∀ z,
  SlotProfile K.insertion (fun odd n => Admitted (A.table.atKey key).polygonChart c odd n) z)

/-- The installed packed read at one slot follows from its ordered probes. -/
theorem packed_read_of_ordered_probe (v out : x.H.E) (z : Slot)
    (h : CoefficientIdentity G v z (K.read.view z out)) :
    K.insertion.read z ((K.insertion.put.toContinuousLinearMap.adjoint out) z) =
      registeredStationaryCoefficient A key G z v := by
  have hview := coefficientIdentity_unique G h (registeredStationaryCoefficient_identity A key G z v)
  calc
    _ = K.insertion.view z (K.insertion.slotInsertion z
        ((K.insertion.put.toContinuousLinearMap.adjoint out) z)) :=
      (view_slotInsertion K.insertion z _).symm
    _ = K.read.view z (K.read.part z out) := by rw [part_eq_slotInsertion]; rfl
    _ = K.read.view z out := PhysicalOrderedSlotRealization.view_part K z out
    _ = _ := hview

include profiles in
/-- The ordered probes on one installed slot determine both its actual
packed read and its literal Fock part. -/
theorem installed_slot_of_ordered_probe (hw : Windows key.val G.bodies.C)
    (v out : x.H.E) (z : Slot) (h : CoefficientIdentity G v z (K.read.view z out)) :
    K.insertion.read z ((K.insertion.put.toContinuousLinearMap.adjoint out) z) =
      registeredStationaryCoefficient A key G z v ∧
    K.read.part z out = literalColumn A key G v hw z := by
  have hview := coefficientIdentity_unique G h (registeredStationaryCoefficient_identity A key G z v)
  exact ⟨packed_read_of_ordered_probe A key G K v out z h,
    (view_eq_iff_part_eq A key G v hw K profiles z out).mp hview⟩

include profiles in
/-- A full stationary placement supplies the same per-slot ordered probes. -/
theorem installed_slot_of_places (hw : Windows key.val G.bodies.C)
    (v out : x.H.E) (z : Slot) (h : places G K.read v out) :
    K.insertion.read z ((K.insertion.put.toContinuousLinearMap.adjoint out) z) =
      registeredStationaryCoefficient A key G z v ∧
    K.read.part z out = literalColumn A key G v hw z := by
  apply installed_slot_of_ordered_probe A key G K profiles hw v out z
  rw [((registeredStationaryPlaces_iff A key G K.read v out).mp h).2 z]
  exact registeredStationaryCoefficient_identity A key G z v

variable {D : Allocation (s := key.val) (Opening.d (A.table.atKey key))} {J : Finset ℕ} {frame : Measure Mat3}
  {fibre : QG.Scalar.Evaporation.ClockTest → Hilbert} (P : FrontierClock D J frame fibre)
  (j : QG.Scalar.Evaporation.ClockTest) (t : J) (i : PhysicalStrictOmission.HistoryAt P.family t)
  (k : Fin (BodyDim (Opening.d (A.table.atKey key)) (J := J) t))
  (put : x.H.E →L[ℂ] Lp (fibre j).E 2 (terminalMeasure frame))
  (H : Harmonics) (hs : 0 < spacing key.val) (test : Set QG.Scalar.Evaporation.SlotMode) (words : ℕ → IdleLaw.Word)
  {S : Set Four} (hS : MeasurableSet S)

local notation "W" => timedWordProjection (d := Opening.d Base) x H hs test words
local notation "Q" => jointCut (s := key.val) hS
local notation "C" => terminalCoordinate P j t k
local notation "read" => terminalRead P j t k put

include profiles in
/-- The placed strict-menu incidence is the terminal-coordinate projection
of the cut literal signed column. The terminal probe law is stated on
the actual installed part, with the original charge cut followed by the
original timed-word projection. -/
theorem placed_incident_eq_of_ordered_probe (hw : Windows key.val G.bodies.C)
    (a : Axes P.start.val) (z : Slot) (out : x.H.E)
    (hordered : CoefficientIdentity G (G.bodies.axis P.start.val a) z (K.read.view z out))
    (hterminal : ∀ u : (P.spectator j t).E,
      ⟪u, P.sections j t i a⟫_ℂ = ⟪C u, put (W (Q (K.read.part z out)))⟫_ℂ) :
    C (P.sections j t i a) =
      C (read (W (Q (literalColumn A key G (G.bodies.axis P.start.val a) hw z)))) := by
  rw [← (installed_slot_of_ordered_probe A key G K profiles hw _ out z hordered).2]
  exact (placed_eq_iff_terminal_probes P j t k _ _).mpr hterminal

/-- The within-history Gram bound on the actual installed parts uses the
ordered probe on each resident slot. This also applies before identifying
the terminal section. -/
theorem projected_resident_parts_le_of_ordered_probe (m : ℕ) (a : Fin 2)
    (out : Axes m → x.H.E)
    (hordered : ∀ u : Axes m,
      CoefficientIdentity G (G.bodies.axis m u) (.resident a m u.val)
        (K.read.view (.resident a m u.val) (out u)))
    (z : Axes m → ℂ) :
    ‖∑ u, z u • W (Q (K.read.part (.resident a m u.val) (out u)))‖ ^ 2 ≤
      PhysicalStrictIncidentGram.orderedResidentCost
        A.charts A.copy (late A.charts A.floor key) (A.atKey key) G m * ∑ u, ‖z u‖ ^ 2 := by
  simp_rw [part_eq_slotInsertion K]
  exact PhysicalStrictIncidentGram.projected_resident_incident_le_of_ordered_read
    A.charts A.copy (late A.charts A.floor key) (A.atKey key) G K.insertion K.embedding
    K.coordinates a m _ (fun u => packed_read_of_ordered_probe A key G K _ _ _ (hordered u))
    hS z H hs test words

/-- On one history the actual sections satisfy the finite ordered resident
cost. Each packed diagonal is paid by the ordered probes of the same
installed part used in the terminal test. -/
theorem withinHistory_le_of_installed_read (a : Fin 2)
    (out : Axes P.start.val → x.H.E) (hput : ‖put‖ ≤ 1)
    (hordered : ∀ u : Axes P.start.val,
      CoefficientIdentity G (G.bodies.axis P.start.val u) (.resident a P.start.val u.val)
        (K.read.view (.resident a P.start.val u.val) (out u)))
    (hterminal : ∀ (u : Axes P.start.val) (v : (P.spectator j t).E),
      ⟪v, P.sections j t i u⟫_ℂ =
        ⟪C v, put (W (Q (K.read.part (.resident a P.start.val u.val) (out u))))⟫_ℂ)
    (z : Axes P.start.val → ℂ) :
    ‖∑ u : Axes P.start.val, z u • P.sections j t i u‖ ^ 2 ≤
      PhysicalStrictIncidentGram.orderedResidentCost
        A.charts A.copy (late A.charts A.floor key) (A.atKey key) G P.start.val * ∑ u, ‖z u‖ ^ 2 := by
  let slot (u : Axes P.start.val) := Slot.resident a P.start.val u.val
  have hsection (u : Axes P.start.val) :
      P.sections j t i u = read (W (Q (K.read.part (slot u) (out u)))) :=
    (C).injective ((placed_eq_iff_terminal_probes P j t k _ _).mpr (hterminal u))
  let y := ∑ u, z u • W (Q (K.read.part (slot u) (out u)))
  calc
    _ = ‖read y‖ ^ 2 := by simp only [y, hsection, map_sum, map_smul]
    _ ≤ ‖y‖ ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact ((read).le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg y)
        (terminalRead_norm_le P j t k put hput))
    _ ≤ _ := projected_resident_parts_le_of_ordered_probe
      A key G K H hs test words hS P.start.val a out hordered z

/-- The same ordered incident cost pays the section bound over all visiting
histories, once the timed records separate them and each terminal charge
uses a common contractive terminal read. The physical four-charge cut
belongs to the input of the word projection. -/
theorem effectSectionBound_of_installed_read (r : J)
    (N : J → ℕ) (test : J → Set QG.Scalar.Evaporation.SlotMode)
    (words : ∀ t, PhysicalStrictOmission.HistoryAt P.family t → ℕ → IdleLaw.Word)
    (hword : ∀ t (i : P.EffectVisitors j r t),
      readStrictWords (N t) (words t i.val) = strictWords (P.path j t i.val))
    (htest : ∀ t (i : P.EffectVisitors j r t) n, n < N t →
      ∀ b ∈ (words t i.val n).support, ∃ hb : 0 < b.2, (n, ⟨b, hb⟩) ∈ test t)
    (S : J → Set Four) (hS : ∀ t, MeasurableSet (S t))
    (k : ∀ t, Fin (BodyDim (Opening.d (A.table.atKey key)) (J := J) t))
    (put : J → x.H.E →L[ℂ] Lp (fibre j).E 2 (terminalMeasure frame)) (hput : ∀ t, ‖put t‖ ≤ 1)
    (arm : ∀ t, PhysicalStrictOmission.HistoryAt P.family t → Fin 2)
    (out : ∀ t, PhysicalStrictOmission.HistoryAt P.family t → Axes P.start.val → x.H.E)
    (hordered : ∀ t (i : P.EffectVisitors j r t) (u : Axes P.start.val),
      CoefficientIdentity G (G.bodies.axis P.start.val u) (.resident (arm t i.val) P.start.val u.val)
        (K.read.view (.resident (arm t i.val) P.start.val u.val) (out t i.val u)))
    (hterminal : ∀ t (i : P.EffectVisitors j r t) (u : Axes P.start.val) (v : (P.spectator j t).E),
      ⟪v, P.sections j t i.val u⟫_ℂ =
        ⟪terminalCoordinate P j t (k t) v, put t
          (timedWordProjection (d := Opening.d (A.table.atKey key)) x H hs (test t) (words t i.val)
            (jointCut (s := key.val) (hS t)
              (K.read.part (.resident (arm t i.val) P.start.val u.val) (out t i.val u))))⟫_ℂ) :
    P.EffectSectionBound j r (PhysicalStrictIncidentGram.orderedResidentCost
      A.charts A.copy (late A.charts A.floor key) (A.atKey key) G P.start.val) := by
  let v (t : J) (i : PhysicalStrictOmission.HistoryAt P.family t) (u : Axes P.start.val) :=
    jointCut (s := key.val) (hS t)
      (K.read.part (.resident (arm t i) P.start.val u.val) (out t i u))
  refine effectSectionBound_of_timedWordRead P j r x H hs N test words hword htest
    (fun _ => Set.univ) (fun _ => MeasurableSet.univ)
    (fun t => terminalRead P j t (k t) (put t))
    (fun t => terminalRead_norm_le P j t (k t) (put t) (hput t))
    v ?_ ?_
  · intro t i u
    rw [x.F.charge.unit, one_apply_eq_self]
    apply (terminalCoordinate P j t (k t)).injective
    exact (placed_eq_iff_terminal_probes P j t (k t) _ _).mpr (hterminal t i u)
  · intro t i z
    exact projected_resident_parts_le_of_ordered_probe A key G K H hs (test t) (words t i.val)
      (hS t) P.start.val (arm t i.val) (out t i.val) (hordered t i) z

end Stationary

end QG.Scalar.Microscopic.PhysicalStrictPlacedIncident
