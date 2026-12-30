import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedSlotRealization
import QG.Scalar.Integration.Placement.RegisteredClockAge

/-! Strong limits of finite packed sections on the original registered slots. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical Topology

namespace QG.Scalar.Integration

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null
open QG.Canonical.BH.IdleLaw (Chart Feed Link Live Opening Placement places)
open QG.Scalar.Microscopic
open PhysicalStationaryOpening (Family)
open PhysicalPolygonOccupationScreen (Admitted)
open PhysicalPolygonResidualSupport (Windows)
open PhysicalPolygonSlotGram (SlotProfile)
open PhysicalOrderedSlotRealization
  (literalColumn part_fixed_iff exists_places_iff_supported_parts places_iff_part_eq
    literalColumns_sum_of_places)

set_option autoImplicit false
set_option maxHeartbeats 1300000

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {s : QG.ScalarModel.BH.IdleLaw.Setting} {P : Opening B s} {b : Radius} {p : Body.Calibration b}

/-- Each approximant is a finite sum of columns from this installed slot.
Convergence is in the norm topology of the original realized Hilbert space. -/
structure PackedSlotApproximation (K : PhysicalPolygonReadData P) (z : Slot)
    (target : x.H.E) where
  terms : ℕ → ℕ
  packed : (n : ℕ) → Fin (terms n) → (K.insertion.space z).E
  tendsto_sum : Tendsto (fun n => ∑ k, K.insertion.slotInsertion z (packed n k))
    atTop (𝓝 target)

/-- The actual installed part is continuous, so it fixes the strong limit
of finite packed sections in its own range. -/
theorem PackedSlotApproximation.part_fixed {K : PhysicalPolygonReadData P} {z : Slot}
    {target : x.H.E} (A : PackedSlotApproximation K z target) :
    K.read.part z target = target := by
  have hFixed (n : ℕ) :
      K.read.part z (∑ k, K.insertion.slotInsertion z (A.packed n k)) =
        ∑ k, K.insertion.slotInsertion z (A.packed n k) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ =>
      (part_fixed_iff K z _).2 ⟨A.packed n k, rfl⟩
  have hPart := ((K.read.part z).continuous.tendsto target).comp A.tendsto_sum
  change Tendsto (fun n => K.read.part z (∑ k, K.insertion.slotInsertion z (A.packed n k)))
    atTop (𝓝 (K.read.part z target)) at hPart
  simp only [hFixed] at hPart
  exact tendsto_nhds_unique hPart A.tendsto_sum

variable (A : Family B) (key : Live B)

/-- The support of the microscopic placement criterion on the original resident and
departed labels, including the undated departed slots. -/
def registeredSlotSupported (z : Slot) : Prop :=
  match z with
  | .resident _ m k => 0 < m ∧ k < dimension (A.table.atKey key).d m
  | .departed _ none => True
  | .departed _ (some t) => (t : ℝ) ≤ (r key.val.1) ^ 3

/-- Strong packed approximation on the supported slots supplies one
focused output with its exact canonical parts and literal Hilbert sum. -/
theorem registeredFocusedPlacement_of_packed_limits (G : Feed p (A.table.atKey key))
    (v : x.H.E) (hw : Windows key.val G.bodies.C)
    (K : PhysicalPolygonReadData (A.table.atKey key))
    (profiles : ∀ z, SlotProfile K.insertion
      (fun odd n => Admitted (A.table.atKey key).polygonChart c odd n) z)
    (approx : ∀ z, registeredSlotSupported A key z →
      Nonempty (PackedSlotApproximation K z (literalColumn A key G v hw z))) :
    ∃ out : x.H.E, places G K.read v out ∧
      (∀ z, K.read.part z out = literalColumn A key G v hw z) ∧
      HasSum (literalColumn A key G v hw) out := by
  obtain ⟨out, hOut⟩ := (exists_places_iff_supported_parts A key G v hw K profiles).2
    (fun z hz => (approx z hz).elim fun U => U.part_fixed)
  exact ⟨out, hOut, ((places_iff_part_eq A key G v hw K profiles out).1 hOut).2,
    literalColumns_sum_of_places A key G v hw K profiles hOut⟩

variable {Y : Body.Assignment f p} {D : Placement Y A.table} {L : Chart D}

/-- The limit output is the age-supported output on the same registered key. Its parts and
sum apply to the same read as the comparisons and link sum. -/
theorem RegisteredClockRead.literalPlacement_of_packed_limits {N : Link D L} {j : ℕ} {v : x.H.E}
    (read : RegisteredClockRead A N j v)
    (hw : Windows key.val (N.source key).bodies.C)
    (K : PhysicalPolygonReadData (A.table.atKey key)) (hImage : K.read = N.image key)
    (profiles : ∀ z, SlotProfile K.insertion
      (fun odd n => Admitted (A.table.atKey key).polygonChart c odd n) z)
    (approx : ∀ z, registeredSlotSupported A key z → Nonempty
      (PackedSlotApproximation K z
        (literalColumn A key (N.source key) (registeredClockIncident A (D := D) j v key) hw z))) :
    let literal := literalColumn A key (N.source key) (registeredClockIncident A (D := D) j v key) hw
    (N.image key).focus (read.outputs key) = read.outputs key ∧
      (∀ z, (N.image key).part z (read.outputs key) = literal z) ∧
      HasSum literal (read.outputs key) := by
  intro literal
  let G := N.source key
  let u := registeredClockIncident A (D := D) j v key
  obtain ⟨out, hPlace, hParts, hSum⟩ :=
    registeredFocusedPlacement_of_packed_limits A key G u hw K profiles approx
  have hRead : places G K.read u (read.outputs key) := by
    rw [hImage]
    exact read.placement key
  have hEq : out = read.outputs key :=
    (registeredStationaryPlaces_unique_norm A key G K.read hRead).1 out hPlace
  rw [← hEq, ← hImage]
  exact ⟨hPlace.1, hParts, hSum⟩

end QG.Scalar.Integration
