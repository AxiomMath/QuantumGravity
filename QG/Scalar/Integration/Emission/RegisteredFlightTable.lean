import QG.Scalar.Integration.Emission.RegisteredFlightDraw
import QG.Scalar.Integration.Emission.RegisteredMountedBank

/-! Choose the common table of original signed contacts, on the
preselected meshes and stopped prices of the measured bank. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission.MountedBank

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Witness Boson QG.Approximation
open QG.Scalar.Microscopic.PhysicalStationaryOpening (StageDesign)
open RegisteredClockBlocks (LineFlights)
open ShapeGrid (OriginalOpening OriginalOrder)
open RawCopies (initialIndex)

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option quotPrecheck false

universe u

variable {c : Constants} {σ : Schedule} {N : ℕ} {D : ℕ → StageDesign}
    {stage : ℕ → ℕ} {shell : ℕ → OriginalStage} {τ : ℝ}
    {P : LineFlights (elementaryInputs c).witness σ}
    (R : MountedBank P N D stage shell τ)

local notation "k[" t "]" => stage (Prod.fst (Subtype.val t))
local notation "d[" t "]" => (D (k[t])).mesh (R.layout t) (k[t])
local notation "X₀" => (elementaryInputs c).witness

theorem meshAt_eq (t : P.Live) : R.meshAt t = d[t] := ite_eq_left (R.floor t)

/-- Select all the contacts after the original tests but before
the measured product. The prescribed order can be used for every
selected mixer at this key. -/
def Flights (q : ℝ) (δ : ℕ → ℝ) : Prop :=
  ∃ ready : ∀ t : P.Live, FlightReady P t (R.layout t) (k[t]) (D (k[t])),
    ∀ U : ∀ t : P.Live, FlightMenu.{u} P t (k[t]) (d[t]),
      ∃ G : ∀ t : P.Live, FlightDraw (ready t) (U t) q (δ (k[t])),
      ∀ order : ∀ t : P.Live, OriginalOrder ((U t).frame (ready t).rank (ready t).cap)
        (flightPorts P t (R.layout t) (k[t]) (D (k[t]))),
        ∃ openings : R.Openings, ∀ t, HEq (openings t) ((G t).opening (order t))

private theorem onMesh (t : P.Live) {d : Mesh t.val} (hd : R.meshAt t = d)
    (U : OriginalOpening X₀ P.H P.F d (initialIndex d P.stopped)) :
    ∃ W : OriginalOpening X₀ P.H P.F (R.meshAt t) (initialIndex (R.meshAt t) P.stopped),
      HEq W U := by
  subst d
  exact ⟨U, HEq.rfl⟩

/-- Each dyad is drawn once, with a single supplemental budget across
all of its live settings. Reading the draws in the original order
recovers the table on the very meshes used by the mounted columns. -/
theorem flights {q : ℝ} {δ : ℕ → ℝ} (hq : 5 ≤ q) (hm : mesh σ)
    (large : ∀ j ≥ N, 8 ≤ r j) (step : ∀ j ≥ N, 1/2 ≤ σ.ζ j * r j)
    (timed : ∀ j ≥ N, ∀ t : P.Live, t.val.1 = j →
      TimedFlight.{u} P t (R.layout t) (stage j) (D (stage j)) q (δ (stage j))) :
    R.Flights.{u} q δ := by
  have dyad (j : ℕ) (hj : N ≤ j) :=
    exists_flight_draw (P := P) (large j hj) hq (hm.2.2 j).1 (step j hj)
      (fun i => R.layout i.val) (fun i => timed j hj i.val i.property)
  choose ready chooseDraw using dyad
  let data (t : P.Live) := ready t.val.1 (R.floor t) ⟨t, rfl⟩
  refine ⟨data, fun U => ?_⟩
  let menu (j : ℕ) (i : ShapeGrid.Key P.active j) :
      FlightMenu.{u} P i.val (stage j) ((D (stage j)).mesh (R.layout i.val) (stage j)) :=
    cast (congrArg (fun m => FlightMenu.{u} P i.val (stage m)
      ((D (stage m)).mesh (R.layout i.val) (stage m))) i.property) (U i.val)
  let draw (j : ℕ) (hj : N ≤ j) := (chooseDraw j hj (menu j)).some
  let G (t : P.Live) : FlightDraw (data t) (U t) q (δ (k[t])) :=
    draw t.val.1 (R.floor t) ⟨t,rfl⟩
  refine ⟨G, fun order => ?_⟩
  choose openings same using fun t => R.onMesh t (R.meshAt_eq t) ((G t).opening (order t))
  exact ⟨openings, same⟩

end QG.Scalar.Integration.RegisteredEmission.MountedBank
