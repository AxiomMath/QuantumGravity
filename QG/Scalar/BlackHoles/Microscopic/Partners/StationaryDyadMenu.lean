import QG.Scalar.BlackHoles.Microscopic.Partners.StationaryDyadContacts
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryMenuMass
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryReadyContact

/-! The two original early tests sit in the same finite Haar menu
as the physical scalar and clock tests at each live setting. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical ENNReal Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Microscopic.PhysicalStationaryOpening

open QG.Canonical.BH.IdleLaw (entry)
open StationaryFirstZeroTrace StationaryFirstZeroSelection
open private testedMixer from QG.Scalar.BlackHoles.Microscopic.Partners.StationaryDyadContacts

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {s : IdleLaw.Setting} {d : Mesh s} {L : LivePartnerLayout B.clock.s s}
  {hprice : L.price = d.partner}

/-- First-hit rows and their two Haar allowances on the actual entrance.
They are fixed before the level mixers at this setting are drawn. -/
structure EarlyEntrance (R : ReadyContact B d L hprice) (U : Entrance B d)
    {V : Hilbert} (enter : Iso V (Dits U.orient)) (levels : Finset ℕ) (q : ℝ) where
  upper : ∀ m : UpperLevel (d := d) (entry d B), m.val ∈ levels
  cutoff : ℕ
  early : cutoff + 1 ≤ entry d B
  net : Finset V.E
  nonempty : net.Nonempty
  half : ∀ v : V.E, ‖v‖ = 1 → ∃ u ∈ net, ‖v - u‖ ≤ 1/2
  first : letI := nonempty.to_subtype
    let root := entryUpperRoot R.base (show main d (entry d B) from R.entryBand)
    let rows := entranceTestRows (fun u : net => U.frames.enter (enter u))
    mixerTupleHaar (fun m : levels => dimension d m.val)
      {z | r s.1 ^ (-6 : ℝ) * stationaryResidenceThreshold (r s.1) / 2 <
        logicalMenuError x B.H R.allocation root (F := F) R.base R.exterior levels upper rows z} ≤
      ENNReal.ofReal (r s.1 ^ (-q))
  survival : letI := nonempty.to_subtype
    let root := entryUpperRoot R.base (show main d (entry d B) from R.entryBand)
    let rows := entranceTestRows (fun u : net => U.frames.enter (enter u))
    mixerTupleHaar (fun m : levels => dimension d m.val)
      {z | r s.1 ^ (-2 : ℝ) * stationaryResidenceThreshold (r s.1) / 2 <
        survivalMenuError R.allocation root (F := F) R.base R.exterior cutoff levels upper rows z} ≤
      ENNReal.ofReal (r s.1 ^ (-q))

namespace EarlyEntrance

variable {R : ReadyContact B d L hprice} {U : Entrance B d} {V : Hilbert}
  {enter : Iso V (Dits U.orient)} {levels : Finset ℕ} {q : ℝ}
  (A : EarlyEntrance R U enter levels q)

abbrev root := entryUpperRoot R.base (show main d (entry d B) from R.entryBand)

def cost (b : Bool) : MixerTuple (fun m : levels => dimension d m.val) → ℝ :=
  letI := A.nonempty.to_subtype
  let rows := entranceTestRows (fun u : A.net => U.frames.enter (enter u))
  match b with
  | false => logicalMenuError x B.H R.allocation (root (R := R)) (F := F)
      R.base R.exterior levels A.upper rows
  | true => survivalMenuError R.allocation (root (R := R)) (F := F)
      R.base R.exterior A.cutoff levels A.upper rows

def outer (s : IdleLaw.Setting) (b : Bool) : ℝ :=
  r s.1 ^ (if b then (-2 : ℝ) else -6) * stationaryResidenceThreshold (r s.1)

theorem continuous_cost (b : Bool) : Continuous (A.cost b) := by
  let _ := A.nonempty.to_subtype
  cases b
  · exact logicalMenuError_continuous x B.H R.allocation _ R.base R.exterior levels A.upper R.separation _
  · exact survivalMenuError_continuous R.allocation _ R.base R.exterior A.cutoff _ _ _

theorem outer_pos (b : Bool) : 0 < outer s b := by
  have hR : 0 < r s.1 := by unfold r; positivity
  exact mul_pos (Real.rpow_pos_of_pos hR _) (sq_pos_of_pos
    (div_pos (Real.rpow_pos_of_pos hR _) (by norm_num)))

theorem tail (b : Bool) :
    mixerTupleHaar (fun m : levels => dimension d m.val) {z | outer s b / 2 < A.cost b z} ≤
      ENNReal.ofReal (r s.1 ^ (-q)) := by
  cases b
  · exact A.first
  · exact A.survival

end EarlyEntrance

set_option maxHeartbeats 1000000 in
/-- Choose the contact at every key on one draw, with an additional
strict joint test. The finite sum is over the supplied key type, so it
can be the live keys of one dyad with all original entrance rows. -/
theorem exists_entranceDyadContacts {K : Type*} [Fintype K]
    (s : K → IdleLaw.Setting) (d : ∀ i, Mesh (s i))
    (L : ∀ i, LivePartnerLayout B.clock.s (s i))
    (hp : ∀ i, (L i).price = (d i).partner)
    (R : ∀ i, ReadyContact B (d i) (L i) (hp i))
    (U : ∀ i, Entrance B (d i)) (V : K → Hilbert)
    (enter : ∀ i, Iso (V i) (Dits (U i).orient)) (levels : K → Finset ℕ) (q : ℝ)
    (A : ∀ i, EarlyEntrance (R i) (U i) (enter i) (levels i) q)
    (fibre : K → QG.Scalar.Evaporation.ClockTest → Hilbert) (κ : K → Type*) [∀ i, Fintype (κ i)]
    (menu : ∀ i, OriginalMenu (fun m : levels i => dimension (d i) m.val)
      (r (s i).1) (U i).frames.μ (fibre i) (κ i))
    (joint : Set (∀ i, MixerTuple (fun m : levels i => dimension (d i) m.val)))
    (hjoint : IsOpen joint) (hR : ∀ i, 2 ≤ ENNReal.ofReal (r (s i).1))
    (hbudget :
      (∑ i : K, (((ENNReal.ofReal (r (s i).1)) ^ ((menu i).accuracy + 2))⁻¹ +
          (∑ a, (menu i).budget a) + (∑ _ : Bool, ENNReal.ofReal (r (s i).1 ^ (-q))))) +
        Measure.pi (fun i => mixerTupleHaar (fun m : levels i => dimension (d i) m.val))
          jointᶜ < 1) :
    ∃ G : ∀ i, StationaryContactData (d i),
      (∀ i, testedMixer levels i (G i) ∈ (menu i).accepts (A i).cost (EarlyEntrance.outer (s i))) ∧
      (fun i => testedMixer levels i (G i)) ∈ joint ∧
      ∀ i m, 0 < m → Tendsto
        (fun n : ℕ => ‖visitVacuumMatrix (d i) (stationaryGates (G i) (R i).allocation F) m ^ n‖)
        atTop (𝓝 0) := by
  let good i := (menu i).accepts (A i).cost (EarlyEntrance.outer (s i))
  have hgood i := (menu i).isOpen_accepts (A i).cost (EarlyEntrance.outer (s i)) (A i).continuous_cost
  have hmeasure (i : K) :=
    (menu i).measure_reject_le (hR i) (A i).cost (fun b => EarlyEntrance.outer (s i) b / 2)
      (EarlyEntrance.outer (s i)) (A i).continuous_cost
      (fun b => half_lt_self (EarlyEntrance.outer_pos (s := s i) b)) _ (A i).tail
  obtain ⟨G, hG, hj, hd⟩ := exists_stationaryDyadContacts (fun i => (R i).allocation)
    levels (fun i => (R i).base) (fun i => (R i).radiates) good hgood joint hjoint
    ((add_le_add (Finset.sum_le_sum (s := Finset.univ) fun i _ => hmeasure i) le_rfl).trans_lt hbudget)
  exact ⟨G, hG, hj, hd⟩

end QG.Scalar.Microscopic.PhysicalStationaryOpening
