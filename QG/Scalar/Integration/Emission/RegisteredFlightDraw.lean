import QG.Scalar.Integration.Emission.RegisteredFlightBudget
import QG.Scalar.Integration.Emission.RegisteredFlightTimed
import QG.Scalar.Integration.Shapes.RegisteredShapeOriginalOpening

/-! Draw the actual draining contacts on the complete finite dyad.
Both copies see the original signed tests. The early rows and
deadline use the same contact as the original ordered opening. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.IdleLaw
open QG.Scalar.Microscopic QG.Scalar.Microscopic.PhysicalStationaryOpening
open RegisteredClockBlocks (LineFlights)
open ShapeGrid (OriginalOpening OriginalOrder)
open RawCopies (initialIndex)

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

universe u

variable {c : Constants} {x : Realized c} {σ : Schedule}
    {P : LineFlights x σ} {t : P.Live} {L : LivePartnerLayout σ t.val}
    {k : ℕ} {D : StageDesign} {q δ : ℝ}

def FlightReady.mix (R : FlightReady P t L k D) (G : StationaryContactData (D.mesh L k)) :
    MixerTuple (fun m : R.levels => dimension (D.mesh L k) m.val) :=
  fun m => ⟨G.mix m.val, G.unitary m.val⟩

/-- All tests concern this single contact, with the second copy
obtained by entrywise conjugation. -/
structure FlightDraw (R : FlightReady P t L k D) (U : FlightMenu.{u} P t k (D.mesh L k))
    (q δ : ℝ) where
  early : FlightEarly R U q
  deadline : early.onTime δ
  contact : StationaryContactData (D.mesh L k)
  decay : ∀ m > 0, Tendsto
    (fun n : ℕ => ‖visitVacuumMatrix (D.mesh L k) (stationaryGates contact R.allocation P.F) m ^ n‖)
    atTop (𝓝 0)
  passed : R.mix contact ∈ U.menu.accepts early.cost (EarlyEntrance.outer t.val)
  signed : R.mix contact ∈ U.menu.signedAccepts ∧
    conjugateMixerTuple (R.mix contact) ∈ U.menu.signedAccepts

/-- Use the chosen contact with the ordered embedding, the original
six-pair ports, and their exterior completion at the live price. -/
def FlightDraw.opening {R : FlightReady P t L k D} {U : FlightMenu.{u} P t k (D.mesh L k)}
    (G : FlightDraw R U q δ)
    (order : OriginalOrder (U.frame R.rank R.cap) (flightPorts P t L k D)) :
    OriginalOpening x P.H P.F (D.mesh L k) (initialIndex (D.mesh L k) P.stopped) where
  contact := G.contact
  allocation := R.allocation
  exterior := R.exterior
  ports := flightPorts P t L k D
  design := R.design
  clearance := R.clearance
  decay := G.decay
  gap := R.gap
  orient := U.orient
  rotate := U.rotate
  action := U.action
  spin := U.spin
  enter := U.enter R.rank R.cap
  order := order

/-- The simultaneous choice ranges over the original flight keys of
the whole dyad. The layout and entropy margin precede the menus. -/
theorem exists_flight_draw {j : ℕ} (hR : 8 ≤ r j) (hq : 5 ≤ q)
    (hζ : 0 < σ.ζ j) (hstep : 1 / 2 ≤ σ.ζ j * r j)
    (L : ∀ i : ShapeGrid.Key P.active j, LivePartnerLayout σ i.val.val)
    (timed : ∀ i, TimedFlight.{u} P i.val (L i) k D q δ) :
    ∃ R : ∀ i, FlightReady P i.val (L i) k D,
      ∀ U : ∀ i, FlightMenu.{u} P i.val k (D.mesh (L i) k),
        Nonempty (∀ i, FlightDraw (R i) (U i) q δ) := by
  obtain ⟨inst, hcount⟩ := exists_flightKeys P hζ hstep
  let _ := inst
  choose R prepare using timed
  refine ⟨R, fun U => ?_⟩
  choose A hdate using fun i => prepare i (U i)
  let menu := fun i => (U i).menu
  let levels := fun i => (R i).levels
  let d := fun i => D.mesh (L i) k
  let s := fun i : ShapeGrid.Key P.active j => i.val.val
  have hlocal (i) : 2 ≤ ENNReal.ofReal (r (s i).1) := by
    rw [show (s i).1 = j from i.property]
    exact ENNReal.ofReal_ofNat 2 ▸ ENNReal.ofReal_le_ofReal
      ((by norm_num : (2 : ℝ) ≤ 8).trans hR)
  have hbudget := (flight_haar_budget P hR hq hcount (levels := levels)
    (dim := fun i (m : levels i) => dimension (d i) m.val)
    (κ := fun i => (U i).Supplement) menu (fun i => (U i).accuracy)
    (fun i => (U i).width) (fun i => (U i).size) (fun i => (U i).cost)).2
  let good := fun i => (menu i).accepts (A i).cost (EarlyEntrance.outer (s i))
  have hopen i := (menu i).isOpen_accepts (A i).cost (EarlyEntrance.outer (s i))
    (A i).continuous_cost
  have hmass (i) := (menu i).measure_reject_le (hlocal i) (A i).cost
    (fun b => EarlyEntrance.outer (s i) b / 2) (EarlyEntrance.outer (s i))
    (A i).continuous_cost (fun b => half_lt_self (EarlyEntrance.outer_pos (s := s i) b)) _ (A i).tail
  obtain ⟨G, hG, hjoint, hdecay⟩ := exists_stationaryDyadContacts
    (fun i => (R i).allocation) levels (fun i => (R i).base) (fun i => (R i).radiates)
    good hopen (signedDyadEvent menu) (isOpen_signedDyadEvent menu)
    ((add_le_add (Finset.sum_le_sum (s := Finset.univ) fun i _ => hmass i) le_rfl).trans_lt hbudget)
  exact ⟨fun i => ⟨A i, hdate i, G i, hdecay i, hG i, hjoint i⟩⟩

end QG.Scalar.Integration.RegisteredEmission
