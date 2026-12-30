import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStrictHistoryIncident
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalEmissionAction

/-! Restrict the original packed travelling output by the actual timed word. -/

noncomputable section

open MeasureTheory
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Recognition
open QG.Canonical QG.Boson
open QG.Canonical.BH.IdleLaw (Opening Feed Live)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalStrictHistoryPlacement

open QG.Scalar.Evaporation.ClockFiniteColumns (BodyDim)
open QG.Scalar.Integration (PhysicalPolygonReadData PackedTravellingCoefficients
  physicalPolygonPlaces_of_travelling registeredStationaryCoefficient)
open PhysicalStrictHistoryIncident (HistoryPlacement frontier_ordinary_test_support historyColumn
  historyColumn_word_fixed ordinaryModes read_frontier_timedWords timedWords visitWords)
open PhysicalStrictInstalledMenu (FrontierClock)
open PhysicalStrictOmission (HistoryAt)
open PhysicalStrictOrderedFrontier (Installed frontier_section_eq_literalColumn)
open PhysicalStrictSectionGram (readStrictWords strictWords_injective timedWordProjection)
open PhysicalStrictPlacedIncident (installed_slot_of_ordered_probe terminalRead)
open PhysicalOrderedSlotRealization (literalColumn literalColumn_wave)
open PhysicalOrderedFocusedRange (literalSector)
open PhysicalPolygonRead (jointCut)
open PhysicalStationaryOpening (Family)
open PhysicalPolygonOccupationScreen (Admitted)
open PhysicalPolygonSlotGram (SlotProfile)
open PhysicalPolygonResidualSupport (Windows)

set_option autoImplicit false
set_option maxHeartbeats 450000

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

section Packed

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {L : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f L F} {s : IdleLaw.Setting}
  {P₀ : Opening B s} {b : Radius} {p : Body.Calibration b}
  (G : Feed p P₀) (K : PhysicalPolygonReadData P₀)

/-- The original feed and incident determine the whole packed output. -/
theorem packedTravelling_unique (v : x.H.E) (u u' : K.Slots)
    (h : PackedTravellingCoefficients K G v u) (h' : PackedTravellingCoefficients K G v u') :
    u = u' := by
  apply K.insertion.put.injective
  exact PhysicalEmissionAction.places_unique
    (physicalPolygonPlaces_of_travelling K G v u h)
    (physicalPolygonPlaces_of_travelling K G v u' h')

variable {D : Allocation P₀.d} {J : Finset ℕ} {frame : Measure Mat3}
  {fibre : QG.Scalar.Evaporation.ClockTest → Hilbert} (C : FrontierClock D J frame fibre)

local notation "Axes" => Fin (BodyDim (Opening.d P₀) (J := J) (FrontierClock.start C))

/-- Moving between histories at one incident axis does not change any
packed coordinate. The history enters at the subsequent projections. -/
theorem packedTravelling_eq_of_sameAxis
    (packed : ∀ t, HistoryAt C.family t → Axes → K.Slots)
    (travel : ∀ t i a, PackedTravellingCoefficients K G
      (G.bodies.axis C.start.val a) (packed t i a))
    (t t' : J) (i : HistoryAt C.family t) (i' : HistoryAt C.family t') (a : Axes) :
    packed t i a = packed t' i' a :=
  packedTravelling_unique G K _ _ _ (travel t i a) (travel t' i' a)

/-- On the same incident and physical slot, two uncut identifications
can only compare equal placed vectors. -/
theorem placed_eq_of_same_packed_slot (incident : x.H.E) (u u' : K.Slots)
    (h : PackedTravellingCoefficients K G incident u)
    (h' : PackedTravellingCoefficients K G incident u')
    (z : Slot) (place place' : Op x.H) (v v' : x.H.E)
    (hv : HistoryPlacement K place (K.insertion.put u) v z)
    (hv' : HistoryPlacement K place' (K.insertion.put u') v' z) :
    place v = place' v' := by
  rw [← hv, ← hv', packedTravelling_unique G K incident u u' h h']

end Packed

section Word

variable {c : Constants} {x : Realized c} {H : Harmonics} {s : IdleLaw.Setting}
  {d : Mesh s} (hs : 0 < spacing s)

local notation "W" => timedWordProjection (d := d) x H hs

/-- A column in one tested occupation space has zero projection onto a
distinct tested occupation space. No commutation of the charge cut is used. -/
theorem timedWordProjection_apply_eq_zero (test : Set QG.Scalar.Evaporation.SlotMode)
    (u v : ℕ → IdleLaw.Word) (z : x.H.E) (hz : W test v z = z)
    {q : QG.Scalar.Evaporation.SlotMode} (hq : q ∈ test) (hne : u q.1 q.2.val ≠ v q.1 q.2.val) :
    W test u z = 0 := by
  calc
    W test u z = W test u (W test v z) := congrArg (W test u) hz.symm
    _ = 0 := DFunLike.congr_fun
      (QG.Scalar.Evaporation.slotNumberProjection_orthogonal x H d hs test test
        (fun q => u q.1 q.2.val) (fun q => v q.1 q.2.val) hq hq hne) z

/-- A linear assembly may carry a residual along with the coherently
weighted histories. The original word isolates its own charged summand
when the residual is invisible and each charged summand has its own word. -/
theorem timedWordProjection_sum {ι : Type*} [Fintype ι] (test : Set QG.Scalar.Evaporation.SlotMode)
    (words : ι → ℕ → IdleLaw.Word)
    (hsep : ∀ i l : ι, i ≠ l → ∃ q ∈ test, words i q.1 q.2.val ≠ words l q.1 q.2.val)
    (column : ι → x.H.E) (coef : ι → ℂ) (rest : x.H.E) (i : ι)
    (hfixed : ∀ l, W test (words l) (column l) = column l)
    (hrest : W test (words i) rest = 0) :
    W test (words i) (rest + ∑ l, coef l • column l) = coef i • column i := by
  rw [map_add, hrest, zero_add, map_sum, Finset.sum_eq_single i]
  · rw [map_smul, hfixed i]
  · intro l _ hli
    obtain ⟨q, hq, hne⟩ := hsep i l hli.symm
    rw [map_smul, timedWordProjection_apply_eq_zero hs test (words i) (words l)
      (column l) (hfixed l) hq hne, smul_zero]
  · simp

end Word

section Frontier

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier} {s : IdleLaw.Setting}
  {d : Mesh s} {μ : Measure Mat3} {Q : PartnerFrame.Data s μ}
  (P : PartnerPorts.Data x H F d Q)
  {D : Allocation d} {J : Finset ℕ} {frame : Measure Mat3}
  {fibre : QG.Scalar.Evaporation.ClockTest → Hilbert} (C : FrontierClock D J frame fibre) (t : J)

/-- Distinct histories at a terminal charge disagree on a tested ordinary
mode through the full frontier horizon, including the delivery visit. -/
theorem frontier_ordinary_words_separated
    (hwords : ∀ (i : HistoryAt C.family t) k, k < C.depth →
      PartnerWalk.disjointLines P (visitWords C t i k).val)
    (i l : HistoryAt C.family t) (hne : i ≠ l) :
    ∃ q ∈ ordinaryModes P.lines C.depth,
      timedWords (C.path .oldOutput t i) q.1 q.2.val ≠
        timedWords (C.path .oldOutput t l) q.1 q.2.val := by
  by_contra! h
  apply hne
  apply C.path_injective .oldOutput t
  apply strictWords_injective
  rw [← read_frontier_timedWords C .oldOutput t i, ← read_frontier_timedWords C .oldOutput t l]
  unfold readStrictWords
  congr 1
  apply List.map_congr_left
  intro k hk
  have hk' := List.mem_range.mp (List.mem_reverse.mp hk)
  ext b
  by_cases hi : b ∈ (timedWords (C.path .oldOutput t i) k).support
  · obtain ⟨hb, hq⟩ := frontier_ordinary_test_support P C t i (hwords i) hk' hi
    exact h (k, ⟨b, hb⟩) hq
  by_cases hl : b ∈ (timedWords (C.path .oldOutput t l) k).support
  · obtain ⟨hb, hq⟩ := frontier_ordinary_test_support P C t l (hwords l) hk' hl
    exact h (k, ⟨b, hb⟩) hq
  rw [Finsupp.notMem_support_iff.mp hi, Finsupp.notMem_support_iff.mp hl]

/-- Before placement, the ordinary timed projection extracts exactly the
requested physical history, including its partner packet at delivery. -/
theorem historyColumn_word_read {V : Hilbert} (split : Split x.H x.H V)
    (hwords : ∀ (l : HistoryAt C.family t) k, k < C.depth →
      PartnerWalk.disjointLines P (visitWords C t l k).val)
    (i l : HistoryAt C.family t) (delivery : Option (Fin C.depth × Q.Index)) :
    timedWordProjection (d := d) x H P.spacingPositive (ordinaryModes P.lines C.depth)
      (timedWords (C.path .oldOutput t i)) (historyColumn P split C t l delivery) =
        if i = l then historyColumn P split C t l delivery else 0 := by
  by_cases h : i = l
  · subst l
    rw [ite_eq_left rfl]
    exact historyColumn_word_fixed P split C t i (hwords i) delivery
  · rw [ite_eq_right h]
    obtain ⟨q, hq, hne⟩ := frontier_ordinary_words_separated P C t hwords i l h
    exact timedWordProjection_apply_eq_zero P.spacingPositive _ _ _ _
      (historyColumn_word_fixed P split C t l (hwords l) delivery) hq hne

end Frontier

section Stationary

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {L : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f L F} (A : Family B) (key : Live B)
  {b : Radius} {p : Body.Calibration b}

local notation "Base" => A.table.atKey key

variable {G : Feed (B := B) (s := key.val) p (A.table.atKey key)}
  {K : PhysicalPolygonReadData (B := B) (key := key.val) (A.table.atKey key)}
  {D : Allocation (s := key.val) (Opening.d (A.table.atKey key))}
  {J : Finset ℕ} {frame : Measure Mat3} {fibre : QG.Scalar.Evaporation.ClockTest → Hilbert}
  (I : Installed G K D J frame fibre)
  (hw : Windows key.val G.bodies.C)
  (profiles : ∀ z, SlotProfile K.insertion (fun odd n => Admitted (A.table.atKey key).polygonChart c odd n) z)
  (t : J) (i : HistoryAt I.frontier.family t)
  (a : Fin (BodyDim (Opening.d (A.table.atKey key)) (J := J) I.start))

local notation "incident" => G.bodies.axis I.start.val a
local notation "z" => I.slot t i a
local notation "stationary" => literalColumn A key G incident hw z
local notation "charge" j => jointCut (s := key.val) (I.charge_measurable j t)
local notation "word" j => timedWordProjection (d := Opening.d Base) x I.harmonics
  I.spacing_pos (I.modes j t) (I.words t i)
local notation "read" j => terminalRead I.frontier j t (I.terminal t) (I.put j t)

include profiles hw

/-- The uncut comparison is equivalent to the physical wave identity
on every original Fock shell with its volume measure. -/
theorem historyPlacement_iff_wave (place : Op x.H) (v : x.H.E) :
    HistoryPlacement K place (I.out t i a) v z ↔ ∀ N,
      x.F.wave N (place v) =ᵐ[volume]
        literalSector z (registeredStationaryCoefficient A key G z incident) N := by
  have hp := (installed_slot_of_ordered_probe A key G K profiles hw incident
    (I.out t i a) z (I.ordered t i a)).2
  rw [HistoryPlacement, hp]
  constructor
  · intro h N
    rw [← h]
    exact literalColumn_wave A key G incident hw z N
  · intro h
    exact QG.Scalar.Scattering.wave_extensionality x.F
      (fun N => (literalColumn_wave A key G incident hw z N).trans (h N).symm)

/-- The actual read only asks that the difference of the whole stationary
slot and its proposed placed history vanish after the cuts and terminal read. -/
theorem section_eq_iff_historyResidual (j : QG.Scalar.Evaporation.ClockTest) (placed : x.H.E) :
    I.frontier.sections j t i a = (read j) ((word j) ((charge j) placed)) ↔
      (read j) ((word j) ((charge j) (stationary - placed))) = 0 := by
  erw [frontier_section_eq_literalColumn A key I hw profiles j t i a]
  rw [map_sub, map_sub, map_sub, sub_eq_zero]

/-- An identity on the whole placed slot, followed by the original charge
cut and the actual timed word, suffices to compute the measured section. -/
theorem section_eq_of_placed_sum (j : QG.Scalar.Evaporation.ClockTest)
    (column : HistoryAt I.frontier.family t → x.H.E)
    (coef : HistoryAt I.frontier.family t → ℂ) (rest : x.H.E)
    (hsum : stationary = rest + ∑ l, coef l • column l)
    (hsep : ∀ l l' : HistoryAt I.frontier.family t, l ≠ l' →
      ∃ q ∈ I.modes j t, I.words t l q.1 q.2.val ≠ I.words t l' q.1 q.2.val)
    (hfixed : ∀ l, timedWordProjection (d := Opening.d Base) x I.harmonics
      I.spacing_pos (I.modes j t) (I.words t l) ((charge j) (column l)) =
        (charge j) (column l))
    (hrest : (word j) ((charge j) rest) = 0) :
    I.frontier.sections j t i a = coef i • (read j) ((charge j) (column i)) := by
  erw [frontier_section_eq_literalColumn A key I hw profiles j t i a]
  rw [hsum, map_add, map_sum]
  simp only [map_smul]
  erw [timedWordProjection_sum I.spacing_pos (I.modes j t) (I.words t)
    hsep (fun l => (charge j) (column l)) coef ((charge j) rest) i hfixed hrest, map_smul]

end Stationary

end QG.Scalar.Microscopic.PhysicalStrictHistoryPlacement
