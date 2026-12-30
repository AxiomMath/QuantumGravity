import QG.Scalar.BlackHoles.Records.OpticalTransport.ScheduledPacketHousing
import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightPartialRotation

/-! Finite reached packet words for the installed launch, rail, and read calendar. -/

noncomputable section

set_option maxHeartbeats 1800000

open Set
open scoped Classical

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape
open QG.Canonical.AppliedControls QG.Canonical.BH.Driven QG.Canonical.RelayBank
open QG.Canonical.CompactModes (numberGraph)
open private axisOccupation_at from QG.Scalar.BlackHoles.Records.OpticalTransport.FlightOccupationError
open private axisOccupation_sum from QG.Scalar.BlackHoles.Records.OpticalTransport.ScheduledActiveOpening
open private flightStay flightCross flightCross_norm from QG.Scalar.BlackHoles.Records.OpticalTransport.FlightPartialRotation

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t} {H : Harmonics}
variable {v : t.Port} {q y δ : ℝ} {ι : Type}

/-- The occupation labels carried by one branch of the comparison.
The guide tail stores the occupation orthogonal to each active receive axis.
The counter is a register label. -/
structure ReachedPacketLabel (t : Schedule F d R s₀) (ι : Type) where
  word : ι →₀ ℕ
  stock : PortOccupations t
  guideCount : t.Port → ℕ
  guideTail : t.Port → ℕ
  digit : Fin (s₀ + 1)

namespace ReachedPacketLabel

/-- Include the soft particles, every stock relay, and the whole guides. -/
def total (z : ReachedPacketLabel t ι) : ℕ :=
  packetOccupationCount z.word + (∑ u, ∑ j, z.stock u j) +
    (∑ u, (z.guideCount u + z.guideTail u))

/-- The later contact row overwrites its own inlet stock slot. -/
def onRow (z : ReachedPacketLabel t ι) (u : t.Port) (k : ℕ) : ReachedPacketLabel t ι :=
  { z with stock := z.stock.write u 0 k }

/-- Apply the exact branch of the installed launch chart to one packet factor. -/
def launch (z : ReachedPacketLabel t ι) (A : Opening x H L v q y δ) (i : ι) : ReachedPacketLabel t ι :=
  let out := contactLaunchTarget A z.stock (axisOccupation A.active (z.word i))
  { z with word := updatePacketOccupation z.word i (out.1 A.active), stock := out.2 }

/-- Apply the literal guarded hop, with identity on its overflow branch. -/
def relay (z : ReachedPacketLabel t ι) (v : t.Port) (j : Fin (relays d R)) : ReachedPacketLabel t ι :=
  { z with stock := hop z.stock v j }

/-- Apply the exact capped receive chart and retain its guide tail. -/
def read (z : ReachedPacketLabel t ι) (A : Opening x H L v q y δ) (i : ι) : ReachedPacketLabel t ι :=
  let out := contactReadTarget A (axisOccupation A.active (z.word i))
    (z.guideCount v) z.digit (z.guideTail v)
  { z with
    word := updatePacketOccupation z.word i (out.1 A.active)
    guideCount := Function.update z.guideCount v out.2.1
    digit := out.2.2 }

private theorem sum_update_add {α : Type} [Fintype α] [DecidableEq α] (f : α → ℕ) (i : α) (n : ℕ) :
    (∑ j, Function.update f i n j) + f i = (∑ j, f j) + n := by
  have hi : i ∈ (Finset.univ : Finset α) := Finset.mem_univ _
  rw [← Finset.sum_erase_add Finset.univ (Function.update f i n) hi,
    ← Finset.sum_erase_add Finset.univ f hi, Function.update_self]
  have h : ∑ j ∈ Finset.univ.erase i, Function.update f i n j = ∑ j ∈ Finset.univ.erase i, f j :=
    Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
  rw [h]
  omega

private theorem word_update_add [Fintype ι] (a : ι →₀ ℕ) (i : ι) (n : ℕ) :
    packetOccupationCount (updatePacketOccupation a i n) + a i = packetOccupationCount a + n := by
  have ht : (updatePacketOccupation a i n : ι → ℕ) = Function.update a i n := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · rw [updatePacketOccupation_off _ h, Function.update_of_ne h]
  unfold packetOccupationCount
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact ht ▸ sum_update_add (fun j => a j) i n

private theorem stock_write_add (r : PortOccupations t) (u : t.Port) (j : Fin (relays d R + 1)) (n : ℕ) :
    (∑ v, ∑ k, r.write u j n v k) + r u j = (∑ v, ∑ k, r v k) + n := by
  let f := fun v : t.Port => ∑ k, r v k
  let m : ℕ := ∑ k : Fin (relays d R + 1), Function.update (r u) j n k
  have hm : m + r u j = f u + n := by
    simpa only [m, f] using (sum_update_add (r u) j n)
  have he : (fun v : t.Port => ∑ k, r.write u j n v k) = Function.update f u m := by
    funext v
    by_cases h : v = u
    · subst v
      rw [Function.update_self]
      exact Finset.sum_congr rfl fun k _ => by
        by_cases hk : k = j <;> simp [PortOccupations.write, hk]
    · simp [PortOccupations.write, h, f]
  change (∑ v, (fun v => ∑ k, r.write u j n v k) v) + r u j = (∑ v, f v) + n
  rw [he]
  apply Nat.add_right_cancel (m := f u)
  calc
    _ = ((∑ v, Function.update f u m v) + f u) + r u j := by ac_rfl
    _ = ((∑ v, f v) + m) + r u j := by rw [sum_update_add]
    _ = _ := by rw [add_assoc _ m _, hm]; ac_rfl

private theorem guide_write_add (g tail : t.Port → ℕ) (u : t.Port) (n : ℕ) :
    (∑ v, (Function.update g u n v + tail v)) + g u = (∑ v, (g v + tail v)) + n := by
  simp only [Finset.sum_add_distrib]
  rw [add_right_comm _ (∑ v, tail v), sum_update_add, add_right_comm]

private theorem receiveAll_count (j cap bound oth l k m : ℕ) :
    let out := receiveAll j cap bound oth l k m
    out.1 + out.2.1 = l + k := by
  simp only [receiveAll, receive]
  split_ifs
  all_goals simp only
  omega

theorem component_le_word [Fintype ι] (z : ReachedPacketLabel t ι) (i : ι) :
    z.word i ≤ packetOccupationCount z.word := by
  have h := word_update_add z.word i 0
  omega

theorem word_le_total (z : ReachedPacketLabel t ι) : packetOccupationCount z.word ≤ z.total := by
  unfold total
  omega

theorem launch_total [Fintype ι] (z : ReachedPacketLabel t ι) (A : Opening x H L v q y δ) (i : ι) :
    (z.launch A i).total = z.total := by
  unfold launch total contactLaunchTarget
  dsimp only
  split_ifs with h
  · simp only [changeNumber, Function.update_self, axisOccupation_at]
    have h₁ := word_update_add z.word i (z.stock v (Fin.last (relays d R)))
    have h₂ := stock_write_add z.stock v (Fin.last (relays d R)) (z.word i)
    omega
  · simp only [axisOccupation_at, updatePacketOccupation_self]

theorem relay_total (z : ReachedPacketLabel t ι) (u : t.Port) (j : Fin (relays d R)) :
    (z.relay u j).total = z.total := by
  unfold relay total
  dsimp only
  suffices (∑ v, ∑ k, hop z.stock u j v k) = ∑ v, ∑ k, z.stock v k by rw [this]
  by_cases h : z.stock u j.castSucc ≤ ⌊R^6⌋₊ ∧ z.stock u j.succ ≤ ⌊R^6⌋₊
  · apply Finset.sum_congr rfl
    intro v _
    by_cases hv : v = u
    · simp only [relayHop_apply_live z.stock u j h, ite_eq_left hv]
      exact Equiv.sum_comp (Equiv.swap j.castSucc j.succ) (z.stock v)
    · simp only [relayHop_apply_live z.stock u j h, ite_eq_right hv]
  · rw [hop, ite_eq_right h]

theorem read_total [Fintype ι] (z : ReachedPacketLabel t ι) (A : Opening x H L v q y δ) (i : ι) :
    (z.read A i).total = z.total := by
  let t' := z.guideTail v + ∑ j ∈ Finset.univ.erase A.active, axisOccupation A.active (z.word i) j
  let r := receiveAll (t.freq v) s₀ (guard d R) t' (z.word i) (z.guideCount v) z.digit.val
  have hr : r.1 + r.2.1 = z.word i + z.guideCount v := receiveAll_count ..
  have h₁ := word_update_add z.word i r.1
  have h₂ := guide_write_add z.guideCount z.guideTail v r.2.1
  unfold read total contactReadTarget
  simp only [changeNumber, Function.update_self, axisOccupation_at]
  change packetOccupationCount (updatePacketOccupation z.word i r.1) + (∑ u, ∑ j, z.stock u j) +
      (∑ u, (Function.update z.guideCount v r.2.1 u + z.guideTail u)) = _
  omega

theorem launch_onRow (z : ReachedPacketLabel t ι) (A : Opening x H L v q 1 δ) (i : ι)
    {u : t.Port} (hu : v ≠ u) (k : ℕ) :
    (z.launch A i).onRow u k = (z.onRow u k).launch A i := by
  simp only [onRow, launch, contactLaunchTarget_write A hu]

theorem relay_onRow (z : ReachedPacketLabel t ι) {u v : t.Port} (hu : v ≠ u)
    (j : Fin (relays d R)) (k : ℕ) :
    (z.relay v j).onRow u k = (z.onRow u k).relay v j := by
  simp only [onRow, relay, contact_hop_commutes z.stock hu]

theorem read_onRow (z : ReachedPacketLabel t ι) (A : Opening x H L v q y δ) (i : ι)
    (u : t.Port) (k : ℕ) :
    (z.read A i).onRow u k = (z.onRow u k).read A i := rfl

end ReachedPacketLabel

section Calendar

variable {E : Base x d R} {T : Ports E t} {Tape₀ : Tape} {D₀ : Receiver t L Tape₀} {Y : Engine E}
  {Z : PortBank T} {U : Lines Y D₀} {counter : Spectrum U.other} {digit : ℕ → U.other.E}
  {guide : t.Port → ℝ → ℕ → U.guides.E} {J : Registers Z U counter digit}

/-- Single selected pulse at a date in its actual closed calendar window.
Stock-changing moves use a port distinct from the retained contact row. -/
inductive ScheduledPacketMove (A : ScheduledFlightOpenings L J H δ guide)
    (u : t.Port) (hR : 0 < R) (ι : Type) where
  | launch (v : t.Port) (hv : v ≠ u) (q : ℝ)
      (hq : q ∈ Icc (relayLaunchFirst t v) (portTime t v)) (i : ι)
  | rail (v : t.Port) (hv : v ≠ u) (j : Fin (relays d R)) (q : ℝ)
      (hq : q ∈ Icc
        (relayChain Z (relayLaunchFirst t) (fun w => (relayLaunch_margin t hR w).1) v j).first
        (relayChain Z (relayLaunchFirst t) (fun w => (relayLaunch_margin t hR w).1) v j).last)
  | read (v : t.Port) (q : ℝ) (hq : q ∈ Icc (relayReadFirst L v) (L.recv v)) (i : ι)

namespace ScheduledPacketMove

variable {A : ScheduledFlightOpenings L J H δ guide} {u : t.Port} {hR : 0 < R}

/-- Date of the selected stage, possibly at either endpoint. -/
def date : ScheduledPacketMove A u hR ι → ℝ
  | .launch _ _ q _ _ => q
  | .rail _ _ _ q _ => q
  | .read _ q _ _ => q

/-- The installed pulse corresponding to this move. -/
def pulse (pose : Frame E) (hm : ∀ q, 0 ≤ L.m q) : ScheduledPacketMove A u hR ι → Pulse E.kit.H
  | .launch v _ _ _ _ => scheduledLaunchPulse A pose hR v
  | .rail v _ j _ _ => relayChain Z (relayLaunchFirst t) (fun w => (relayLaunch_margin t hR w).1) v j
  | .read v _ _ _ => scheduledReadPulse A pose hR hm v

/-- The outgoing labels of the corresponding installed guarded exchange. -/
def target (z : ReachedPacketLabel t ι) : ScheduledPacketMove A u hR ι → ReachedPacketLabel t ι
  | .launch v _ q hq i => z.launch (A.launch v q hq) i
  | .rail v _ j _ _ => z.relay v j
  | .read v q hq i => z.read (A.read v q hq) i

theorem target_row_total [Fintype ι] (z : ReachedPacketLabel t ι)
    (move : ScheduledPacketMove A u hR ι) (k : ℕ) :
    ((move.target z).onRow u k).total = (z.onRow u k).total := by
  cases move with
  | launch v hv q hq i =>
    exact (congrArg ReachedPacketLabel.total (z.launch_onRow (A.launch v q hq) i hv k)).trans
      ((z.onRow u k).launch_total (A.launch v q hq) i)
  | rail v hv j q hq =>
    exact (congrArg ReachedPacketLabel.total (z.relay_onRow hv j k)).trans
      ((z.onRow u k).relay_total v j)
  | read v q hq i =>
    exact ((z.onRow u k).read_total (A.read v q hq) i)

/-- Each partial rotation keeps both branches coherently. The coefficient
of each path is the product of the original stay and cross factors. -/
def coherentWords (pose : Frame E) (hm : ∀ q, 0 ≤ L.m q)
    (moves : List (ScheduledPacketMove A u hR ι)) :
    ReachedPacketLabel t ι → List (ℂ × ReachedPacketLabel t ι) :=
  moves.foldr (fun move next z =>
    let θ := flightPulseProgress (move.pulse pose hm) move.date
    (next z).map (fun p => (flightStay θ * p.1, p.2)) ++
      (next (move.target z)).map (fun p => (flightCross θ * p.1, p.2))) (fun z => [(1, z)])

private theorem coherentWords_cons (pose : Frame E) (hm : ∀ q, 0 ≤ L.m q)
    (move : ScheduledPacketMove A u hR ι) (moves : List (ScheduledPacketMove A u hR ι))
    (z : ReachedPacketLabel t ι) :
    let θ := flightPulseProgress (move.pulse pose hm) move.date
    coherentWords pose hm (move :: moves) z =
      ((coherentWords pose hm moves z).map fun p => (flightStay θ * p.1, p.2)) ++
        ((coherentWords pose hm moves (move.target z)).map fun p => (flightCross θ * p.1, p.2)) := rfl

/-- Every branch in the finite coherent path has the same full count,
including the overwritten inlet of the chosen retained contact row. -/
theorem coherentWords_row_total [Fintype ι] (pose : Frame E) (hm : ∀ q, 0 ≤ L.m q)
    (moves : List (ScheduledPacketMove A u hR ι)) (z : ReachedPacketLabel t ι) (k : ℕ)
    {p : ℂ × ReachedPacketLabel t ι} (hp : p ∈ coherentWords pose hm moves z) :
    (p.2.onRow u k).total = (z.onRow u k).total := by
  induction moves generalizing z p with
  | nil =>
    simp only [coherentWords, List.foldr_nil, List.mem_singleton] at hp
    rw [hp]
  | cons move rest ih =>
    simp only [coherentWords_cons, List.mem_append, List.mem_map] at hp
    obtain ⟨p', hp', rfl⟩ | ⟨p', hp', rfl⟩ := hp
    · exact ih (p := p') z hp'
    · exact (ih (p := p') (move.target z) hp').trans (move.target_row_total z k)

/-- A single count bound on the actual input row supplies the soft cutoff
for every nonzero term, and also for the terms with vanishing coefficients. -/
theorem coherentWords_word_cap [Fintype ι] (pose : Frame E) (hm : ∀ q, 0 ≤ L.m q)
    (moves : List (ScheduledPacketMove A u hR ι)) (z : ReachedPacketLabel t ι) (k : ℕ)
    {cap : ℕ} (hz : (z.onRow u k).total ≤ cap)
    {p : ℂ × ReachedPacketLabel t ι} (hp : p ∈ coherentWords pose hm moves z) :
    packetOccupationCount p.2.word ≤ cap := by
  exact (p.2.onRow u k).word_le_total.trans
    ((coherentWords_row_total pose hm moves z k hp).trans_le hz)

/-- Compose the comparison rotations on labels and evaluate the final rows. -/
def coherentBlend {K : Hilbert} (pose : Frame E) (hm : ∀ q, 0 ≤ L.m q)
    (moves : List (ScheduledPacketMove A u hR ι)) (row : ReachedPacketLabel t ι → K.E) :
    ReachedPacketLabel t ι → K.E :=
  moves.foldr (fun move next z =>
    flightBlend (flightPulseProgress (move.pulse pose hm) move.date) (next z) (next (move.target z))) row

/-- The branch list gives the iterated partial comparison with its exact phase coefficients. -/
theorem coherentBlend_eq_sum {K : Hilbert} (pose : Frame E) (hm : ∀ q, 0 ≤ L.m q)
    (moves : List (ScheduledPacketMove A u hR ι)) (row : ReachedPacketLabel t ι → K.E)
    (z : ReachedPacketLabel t ι) :
    coherentBlend pose hm moves row z = ((coherentWords pose hm moves z).map fun p => p.1 • row p.2).sum := by
  induction moves generalizing z with
  | nil => simp [coherentBlend, coherentWords]
  | cons move rest ih =>
    change flightBlend _ (coherentBlend pose hm rest row z)
      (coherentBlend pose hm rest row (move.target z)) = _
    rw [ih z, ih (move.target z)]
    simp only [coherentWords_cons, List.map_append, List.sum_append, List.map_map,
      flightBlend, List.smul_sum]
    congr 1 <;> apply congrArg List.sum <;> apply List.map_congr_left <;>
      intro p _ <;> exact (mul_smul _ _ _).symm

/-- At the initial date the installed rotation keeps the incoming label. -/
theorem coherentBlend_first {K : Hilbert} (pose : Frame E) (hm : ∀ q, 0 ≤ L.m q)
    (move : ScheduledPacketMove A u hR ι) (moves : List (ScheduledPacketMove A u hR ι))
    (row : ReachedPacketLabel t ι → K.E) (z : ReachedPacketLabel t ι)
    (hq : move.date = (move.pulse pose hm).first) :
    coherentBlend pose hm (move :: moves) row z = coherentBlend pose hm moves row z := by
  simp only [coherentBlend, List.foldr_cons, hq, flightPulseProgress_first, flightBlend_zero]

/-- At the final date the installed rotation supplies the outgoing label. -/
theorem coherentBlend_last {K : Hilbert} (pose : Frame E) (hm : ∀ q, 0 ≤ L.m q)
    (move : ScheduledPacketMove A u hR ι) (moves : List (ScheduledPacketMove A u hR ι))
    (row : ReachedPacketLabel t ι → K.E) (z : ReachedPacketLabel t ι)
    (hq : move.date = (move.pulse pose hm).last) :
    coherentBlend pose hm (move :: moves) row z =
      coherentBlend pose hm moves row (move.target z) := by
  simp only [coherentBlend, List.foldr_cons, hq, flightPulseProgress_last, flightBlend_one]

end ScheduledPacketMove


section Windows

variable {f : Factors x} {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
  {C : ℝ} {G : Housing M d R s₀ C δ} [Fintype ι]

/-- The literal physical retained row at a capped comparison label. -/
def reachedPacketRow (S : HousingTensor G) (P : HousingPacketFamily c R ι)
    {u : t.Port} {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a)
    (k : ContactBlockIndex u a label) (z : ReachedPacketLabel t ι)
    (hz : (z.onRow u k.val).total ≤ 2 * guard d R)
    (rest : Z.spectators.E) (rotor : E.frame.body.E) : E.kit.H.E :=
  (contactBlockColumn u ha hl z.stock
    (housingPacketSoft S P z.word ((z.onRow u k.val).word_le_total.trans hz)) rest rotor k).vector

/-- Evaluate the comparison with the branch's own physical spectator.
The reachable rows use the exact cutoff supplied by their conserved count. -/
def reachedPacketCoherentState (S : HousingTensor G) (P : HousingPacketFamily c R ι)
    {A : ScheduledFlightOpenings L J H δ guide} {u : t.Port} {hR : 0 < R}
    (pose : Frame E) (hm : ∀ q, 0 ≤ L.m q) (moves : List (ScheduledPacketMove A u hR ι))
    {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a) (k : ContactBlockIndex u a label)
    (z : ReachedPacketLabel t ι) (spectator : ReachedPacketLabel t ι → Z.spectators.E)
    (rotor : E.frame.body.E) : E.kit.H.E :=
  ScheduledPacketMove.coherentBlend pose hm moves
    (fun w => if hw : (w.onRow u k.val).total ≤ 2 * guard d R then
      reachedPacketRow S P ha hl k w hw (spectator w) rotor else 0) z

/-- The actual placed comparison has a finite expansion with path coefficients
and the stock, guide and counter spectators of each reached term. -/
theorem reachedPacketCoherentState_words (S : HousingTensor G) (P : HousingPacketFamily c R ι)
    {A : ScheduledFlightOpenings L J H δ guide} {u : t.Port} {hR : 0 < R}
    (pose : Frame E) (hm : ∀ q, 0 ≤ L.m q) (moves : List (ScheduledPacketMove A u hR ι))
    {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a) (k : ContactBlockIndex u a label)
    (z : ReachedPacketLabel t ι) (hz : (z.onRow u k.val).total ≤ 2 * guard d R)
    (spectator : ReachedPacketLabel t ι → Z.spectators.E) (rotor : E.frame.body.E) :
    let terms := ScheduledPacketMove.coherentWords pose hm moves z
    let hcap (j : Fin terms.length) := (ScheduledPacketMove.coherentWords_row_total pose hm moves z k.val
      (List.get_mem terms j)).trans_le hz
    let rows := fun j : Fin terms.length =>
      reachedPacketRow S P ha hl k (terms.get j).2 (hcap j) (spectator (terms.get j).2) rotor
    reachedPacketCoherentState S P pose hm moves ha hl k z spectator rotor =
      ∑ j : Fin terms.length, (terms.get j).1 • rows j := by
  dsimp only [reachedPacketCoherentState]
  rw [ScheduledPacketMove.coherentBlend_eq_sum, ← List.ofFn_getElem_eq_map, List.sum_ofFn]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := (ScheduledPacketMove.coherentWords_row_total pose hm moves z k.val
    (List.get_mem _ j)).trans_le hz
  simp only [List.get_eq_getElem] at hj
  simp only [List.get_eq_getElem, dite_eq_left hj]

/-- The comparison is in the span of its literal placed rows. -/
theorem reachedPacketCoherentState_mem_span (S : HousingTensor G) (P : HousingPacketFamily c R ι)
    {A : ScheduledFlightOpenings L J H δ guide} {u : t.Port} {hR : 0 < R}
    (pose : Frame E) (hm : ∀ q, 0 ≤ L.m q) (moves : List (ScheduledPacketMove A u hR ι))
    {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a) (k : ContactBlockIndex u a label)
    (z : ReachedPacketLabel t ι) (hz : (z.onRow u k.val).total ≤ 2 * guard d R)
    (spectator : ReachedPacketLabel t ι → Z.spectators.E) (rotor : E.frame.body.E) :
    let terms := ScheduledPacketMove.coherentWords pose hm moves z
    let hcap (j : Fin terms.length) := (ScheduledPacketMove.coherentWords_row_total pose hm moves z k.val
      (List.get_mem terms j)).trans_le hz
    let rows := fun j : Fin terms.length =>
      reachedPacketRow S P ha hl k (terms.get j).2 (hcap j) (spectator (terms.get j).2) rotor
    reachedPacketCoherentState S P pose hm moves ha hl k z spectator rotor ∈
      Submodule.span ℂ (Set.range rows) := by
  dsimp only
  rw [reachedPacketCoherentState_words S P pose hm moves ha hl k z hz]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- A contraction that evaluates each spectator gives the literal finite
soft-word sum. Its coefficient is the sum over all paths to that soft word. -/
theorem reachedPacketCoherentState_softWords (S : HousingTensor G) (P : HousingPacketFamily c R ι)
    {A : ScheduledFlightOpenings L J H δ guide} {u : t.Port} {hR : 0 < R}
    (pose : Frame E) (hm : ∀ q, 0 ≤ L.m q) (moves : List (ScheduledPacketMove A u hR ι))
    {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a) (k : ContactBlockIndex u a label)
    (z : ReachedPacketLabel t ι) (hz : (z.onRow u k.val).total ≤ 2 * guard d R)
    (spectator : ReachedPacketLabel t ι → Z.spectators.E) (rotor : E.frame.body.E)
    (contract : E.kit.H.E →ₗ[ℂ] S.modes.E) (weight : ReachedPacketLabel t ι → ℂ) :
    let terms := ScheduledPacketMove.coherentWords pose hm moves z
    let word := fun j : Fin terms.length => (terms.get j).2.word
    let hcap (j : Fin terms.length) := (ScheduledPacketMove.coherentWords_row_total pose hm moves z k.val
      (List.get_mem terms j)).trans_le hz
    let s := Finset.univ.image word
    let coefficient := fun a : s =>
      ∑ j : Fin terms.length with word j = a.val, (terms.get j).1 * weight (terms.get j).2
    (∀ j : Fin terms.length,
      contract (reachedPacketRow S P ha hl k (terms.get j).2 (hcap j) (spectator (terms.get j).2) rotor) =
        weight (terms.get j).2 • housingPacketSoft S P (word j)
          (((terms.get j).2.onRow u k.val).word_le_total.trans (hcap j))) →
    ∃ hs : ∀ a : s, packetOccupationCount a.val ≤ 2 * guard d R,
      contract (reachedPacketCoherentState S P pose hm moves ha hl k z spectator rotor) =
        ∑ a : s, coefficient a • housingPacketSoft S P a.val (hs a) := by
  let terms := ScheduledPacketMove.coherentWords pose hm moves z
  let word := fun j : Fin terms.length => (terms.get j).2.word
  let s := Finset.univ.image word
  let coefficient := fun j : Fin terms.length => (terms.get j).1 * weight (terms.get j).2
  let soft := fun a : ι →₀ ℕ => if h : packetOccupationCount a ≤ 2 * guard d R then
    housingPacketSoft S P a h else 0
  have hword (j : Fin terms.length) : packetOccupationCount (word j) ≤ 2 * guard d R :=
    ScheduledPacketMove.coherentWords_word_cap pose hm moves z k.val hz (List.get_mem _ j)
  have hs (a : s) : packetOccupationCount a.val ≤ 2 * guard d R := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp a.property
    rw [← hj]
    exact hword j
  dsimp only
  intro hcontract
  refine ⟨hs, ?_⟩
  calc
    _ = ∑ j : Fin terms.length, coefficient j • soft (word j) := by
      rw [reachedPacketCoherentState_words S P pose hm moves ha hl k z hz, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, hcontract j, smul_smul]
      simp only [soft, dite_eq_left (hword j), coefficient]
      rfl
    _ = ∑ a ∈ s, (∑ j : Fin terms.length with word j = a, coefficient j) • soft a := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (fun j (_ : j ∈ Finset.univ) => Finset.mem_image_of_mem word (Finset.mem_univ j))
        (fun j => coefficient j • soft (word j))]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [(Finset.mem_filter.mp hj).2]
    _ = _ := by
      rw [← Finset.sum_attach]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [soft, dite_eq_left (hs a)]
      rfl

private theorem partial_exchange_error {K : Hilbert} (g : Pulse K) (q : ℝ)
    (v w : K.E) {ε : ℝ} (he : ‖g.applied q v - w‖ ≤ ε) :
    ‖flightBlend (flightPulseProgress g q) v (g.applied q v) -
      flightBlend (flightPulseProgress g q) v w‖ ≤ ε := by
  have h : flightBlend (flightPulseProgress g q) v (g.applied q v) -
      flightBlend (flightPulseProgress g q) v w =
        flightCross (flightPulseProgress g q) • (g.applied q v - w) := by
    simp only [flightBlend, smul_sub]
    abel
  rw [h, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (flightCross_norm _)).trans he

/-- The selected launch window has a two-word comparison at every date.
The endpoint chart is the matched installed launch, and the cutoff for
both rows follows from the count including the actual contact inlet. -/
theorem reachedPacket_launch_window
    (A : ScheduledFlightOpenings L J H δ guide) (pose : Frame E) (hR : 0 < R)
    {u v : t.Port} (hv : v ≠ u) (q : ℝ) (hq : q ∈ Icc (relayLaunchFirst t v) (portTime t v))
    (S : HousingTensor G) (P : HousingPacketFamily c R ι) (i : ι)
    (hi : HousingPacketOpening P (A.launch v q hq) i)
    {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a)
    (k : ContactBlockIndex u a label) (z : ReachedPacketLabel t ι)
    (hz : (z.onRow u k.val).total ≤ 2 * guard d R)
    (rest : Z.spectators.E) (rotor : E.frame.body.E)
    (K K' : ContactBlockIndex u a label → ℝ) :
    let move : ScheduledPacketMove A u hR ι := .launch v hv q hq i
    let z' := move.target z
    let hz' : (z'.onRow u k.val).total ≤ 2 * guard d R := (move.target_row_total z k.val).trans_le hz
    let g := scheduledLaunchPulse A pose hR v
    let w := reachedPacketRow (Z := Z) S P ha hl k z hz rest rotor
    let w' := reachedPacketRow (Z := Z) S P ha hl k z' hz' rest rotor
    (∀ l, numberGraph x (housingPacketContactOrdinary S P u ha hl z.word l) (K l)) →
    (∀ l, numberGraph x (housingPacketContactOrdinary S P u ha hl z'.word l) (K' l)) →
    ‖g.applied q w - w'‖ ≤ (δ * K k + δ * K' k) * ‖rest‖ * ‖rotor‖ ∧
      ‖flightBlend (flightPulseProgress g q) w (g.applied q w) -
        flightBlend (flightPulseProgress g q) w w'‖ ≤
        (δ * K k + δ * K' k) * ‖rest‖ * ‖rotor‖ := by
  dsimp only
  intro hK hK'
  have hzword := (z.onRow u k.val).word_le_total.trans hz
  have hzword' := ((z.launch (A.launch v q hq) i).onRow u k.val).word_le_total.trans
    ((ScheduledPacketMove.target_row_total z (.launch v hv q hq i : ScheduledPacketMove A u hR ι) k.val).trans_le hz)
  have h := scheduledLaunchPulse_packetHousing_error A pose hR v q hq S P i hi u hv ha hl
    z.stock rest rotor z.word hzword ((z.component_le_word i).trans hzword) K K'
    hzword' hK hK' k
  exact ⟨h, partial_exchange_error _ _ _ _ h⟩

/-- The actual read carries its active guide occupation, orthogonal guide
tail and capped output digit into the second branch of the partial path. -/
theorem reachedPacket_read_window
    (A : ScheduledFlightOpenings L J H δ guide) (pose : Frame E) (hR : 0 < R)
    (hm : ∀ q, 0 ≤ L.m q) {u v : t.Port} (q : ℝ) (hq : q ∈ Icc (relayReadFirst L v) (L.recv v))
    (S : HousingTensor G) (P : HousingPacketFamily c R ι) (i : ι)
    (hi : HousingPacketOpening P (A.read v q hq) i)
    {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a)
    (k : ContactBlockIndex u a label) (z : ReachedPacketLabel t ι)
    (hz : (z.onRow u k.val).total ≤ 2 * guard d R)
    (h : (A.activeGuide v q hq).rem.E)
    (hh : (A.activeGuide v q hq).remainder (z.guideTail v) h = h)
    (rest : J.rest.E) (rotor : E.frame.body.E)
    (K K' : ContactBlockIndex u a label → ℝ) :
    let move : ScheduledPacketMove A u hR ι := .read v q hq i
    let z' := move.target z
    let hz' : (z'.onRow u k.val).total ≤ 2 * guard d R := (move.target_row_total z k.val).trans_le hz
    let g := scheduledReadPulse A pose hR hm v
    let chart := A.activeGuide v q hq
    let w := reachedPacketRow S P ha hl k z hz
      (J.slots.V z.digit (J.split.pair (chart.V (z.guideCount v) h) rest)) rotor
    let w' := reachedPacketRow S P ha hl k z' hz'
      (J.slots.V z'.digit (J.split.pair (chart.V (z'.guideCount v) h) rest)) rotor
    (∀ l, numberGraph x (housingPacketContactOrdinary S P u ha hl z.word l) (K l)) →
    (∀ l, numberGraph x (housingPacketContactOrdinary S P u ha hl z'.word l) (K' l)) →
    ‖g.applied q w - w'‖ ≤ (δ * K k + δ * K' k) * (‖h‖ * ‖rest‖) * ‖rotor‖ ∧
      ‖flightBlend (flightPulseProgress g q) w (g.applied q w) -
        flightBlend (flightPulseProgress g q) w w'‖ ≤
        (δ * K k + δ * K' k) * (‖h‖ * ‖rest‖) * ‖rotor‖ := by
  dsimp only
  intro hK hK'
  have hzword := (z.onRow u k.val).word_le_total.trans hz
  have hzword' := ((z.read (A.read v q hq) i).onRow u k.val).word_le_total.trans
    ((ScheduledPacketMove.target_row_total z (.read v q hq i : ScheduledPacketMove A u hR ι) k.val).trans_le hz)
  have he := scheduledReadPulse_packetHousing_error A pose hR hm v q hq S P i hi u ha hl
    z.stock (z.guideCount v) z.digit (z.guideTail v) h hh rest rotor z.word hzword
    ((z.component_le_word i).trans hzword) K K' hzword' hK hK' k
  constructor
  · simpa only [ScheduledPacketMove.target, reachedPacketRow, ReachedPacketLabel.read, Function.update_self] using he
  · apply partial_exchange_error
    simpa only [ScheduledPacketMove.target, reachedPacketRow, ReachedPacketLabel.read, Function.update_self] using he

/-- A partial rotation on a rail has the exact outgoing stock labels.
The occupied soft input, rotor and guide spectator are unchanged. -/
theorem reachedPacket_rail_window
    (hR : 0 < R)
    {u v : t.Port} (hv : v ≠ u) (j : Fin (relays d R)) (q : ℝ)
    (S : HousingTensor G) (P : HousingPacketFamily c R ι)
    {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a)
    (k : ContactBlockIndex u a label) (z : ReachedPacketLabel t ι)
    (hz : (z.onRow u k.val).total ≤ 2 * guard d R)
    (rest : Z.spectators.E) (rotor : E.frame.body.E) :
    let g := relayChain Z (relayLaunchFirst t) (fun w => (relayLaunch_margin t hR w).1) v j
    let z' := z.relay v j
    let hz' : (z'.onRow u k.val).total ≤ 2 * guard d R :=
      ((congrArg ReachedPacketLabel.total (z.relay_onRow hv j k.val)).trans
        ((z.onRow u k.val).relay_total v j)).trans_le hz
    let w := reachedPacketRow (Z := Z) S P ha hl k z hz rest rotor
    let w' := reachedPacketRow (Z := Z) S P ha hl k z' hz' rest rotor
    g.applied q w = w' ∧
      flightBlend (flightPulseProgress g q) w (g.applied q w) =
        flightBlend (flightPulseProgress g q) w w' := by
  dsimp only
  let n := (contactRowLevel u ha hl k)
  let v₀ := contactBlockField S u ha hl
    (housingPacketSoft S P z.word ((z.onRow u k.val).word_le_total.trans hz)) k
  have h := relayChain_exchange Z (relayLaunchFirst t) (fun w => (relayLaunch_margin t hR w).1) v j
    q true (loanUp d R (some n)) (z.stock.write u 0 k.val) rest rotor v₀
  rw [contact_hop_commutes z.stock hv k.val j] at h
  exact ⟨h, congrArg (flightBlend _ _) h⟩

end Windows

end Calendar

end QG.Scalar.Records
