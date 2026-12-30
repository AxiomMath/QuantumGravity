import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightOpeningTagSynthesis

/-! Exact compact comparison and coherent operator budgets for literal flight exchanges. -/

noncomputable section

set_option maxHeartbeats 1600000

open Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open QG.Canonical.AppliedControls QG.Canonical.BH.Driven QG.Canonical.RelayBank QG.Canonical.CompactModes
open private axisOccupation_at axisOccupation_change pulse_applied_norm_le from
  QG.Scalar.BlackHoles.Records.OpticalTransport.FlightOccupationError
open private contactReadTarget_axis from QG.Scalar.BlackHoles.Records.OpticalTransport.ScheduledHousingContact

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t} {ι : Type} [Fintype ι]
variable {E : Base x d R} {T : Ports E t} {Tape₀ : Tape} {D₀ : Receiver t L Tape₀}
variable {Y : Engine E} {Z : PortBank T} {U : Lines Y D₀} {counter : Spectrum U.other}
variable {digit : ℕ → U.other.E} {guide : t.Port → ℝ → ℕ → U.guides.E}
variable {J : Registers Z U counter digit} {H : Harmonics} {δ : ℝ} {κ : Type}

/-- Select the actual stock and registered guide data from a written label. -/
def varyingInletOpeningTag (armed loaned : Bool) (u : t.Port) (cap : ℕ)
    (restTag : VaryingInletLabel t ι cap → κ) (z : VaryingInletLabel t ι cap) : FlightOpeningTag t κ :=
  ⟨armed, loaned, z.val.stock, z.val.digit, z.val.guideCount u, z.val.guideTail u, restTag z⟩

/-- An exact compact basis comparison extends to the coherent register.
Its two ordinary-to-compact errors cost only the active-slot factor. -/
theorem varyingInlet_appliedIntertwiner_norm_le
    {u : t.Port} {q : ℝ} {B : Guide U u q (guide u q)} (P : FlightOpeningPlacement J B κ)
    {A : ScheduledFlightOpenings L J H δ guide} {hR : 0 < R}
    (move : VaryingInletMove A hR ι) (g : Pulse E.kit.H) (cap : ℕ) (C : Control x δ)
    (tag : VaryingInletLabel t ι cap → FlightOpeningTag t κ)
    (i : ι) (column : VaryingInletLabel t ι cap → x.H.E) {b : ℝ} (hδ : 0 ≤ δ) (hb : 0 ≤ b)
    (hunit : ∀ r, ‖P.remainder r‖ * ‖P.rest r‖ * ‖P.rotor r.spectatorTag‖ ≤ 1)
    (hgraph : ∀ (a : VaryingInletLabel t ι cap → ℂ) r k, ∃ K : ℝ,
      numberGraph x (∑ z ∈ flightTagFiber tag (varyingInletOpeningSlot i cap) r k, a z • column z) K ∧
        K ≤ b * Real.sqrt (∑ z ∈ flightTagFiber tag (varyingInletOpeningSlot i cap) r k, ‖a z‖ ^ 2))
    (hmatch : ∀ z, g.applied move.date (P.put (tag z) (C.put (column z))) =
      P.put (tag (move.guardedTarget cap z)) (C.put (column (move.guardedTarget cap z)))) :
    let ordinary := P.synthesize tag (fun z => x.J (column z))
    ‖(g.applied move.date).comp ordinary - ordinary.comp (unitaryOp (move.exchange cap))‖ ≤
      2 * (Real.sqrt (cap + 1) * (δ * b)) := by
  dsimp only
  let ordinary := P.synthesize tag (fun z => x.J (column z))
  let exactColumn := P.synthesize tag (fun z => C.put (column z))
  let S := unitaryOp (move.exchange cap)
  let e := Real.sqrt (cap + 1) * (δ * b)
  have he : ‖exactColumn - ordinary‖ ≤ e := by
    simpa only [Nat.cast_add, Nat.cast_one, exactColumn, ordinary, e] using
      P.compactOpeningDifference_norm_le C hδ hb tag (varyingInletOpeningSlot i cap) column hunit hgraph
  have hA : ‖g.applied move.date‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    simpa only [one_mul] using pulse_applied_norm_le g move.date z
  have hact : (g.applied move.date).comp exactColumn = exactColumn.comp S := by
    let B := EuclideanSpace.basisFun (VaryingInletLabel t ι cap) ℂ
    apply ContinuousLinearMap.coe_injective
    apply B.toBasis.ext
    intro z
    change g.applied move.date (exactColumn (B z)) = exactColumn (move.exchange cap (B z))
    rw [VaryingInletMove.exchange_basis]
    change g.applied move.date (P.synthesize tag (fun i => C.put (column i)) (ket z)) =
      P.synthesize tag (fun i => C.put (column i)) (ket (move.guardedTarget cap z))
    rw [P.synthesize_ket, P.synthesize_ket]
    exact hmatch z
  have hout : ‖exactColumn.comp S - ordinary.comp S‖ ≤ e := by
    rw [← ContinuousLinearMap.sub_comp]
    apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans he)
    intro z
    exact ((exactColumn - ordinary).le_opNorm (S z)).trans
      (by simpa only [show ‖S z‖ = ‖z‖ from (move.exchange cap).norm_map z] using
        mul_le_mul_of_nonneg_right he (norm_nonneg (S z)))
  have hin : ‖ordinary - exactColumn‖ ≤ e := by rwa [norm_sub_rev]
  simpa only [ordinary, S, e, two_mul] using
    flightAppliedIntertwiner_norm_le (g.applied move.date) S ordinary exactColumn (exactColumn.comp S)
      hA hact hin hout

/-- The launch comparison becomes exact in compact coordinates when both
field columns use the same opening remainder and the spectator is preserved. -/
theorem varyingInlet_launch_compact_match (A : ScheduledFlightOpenings L J H δ guide)
    (pose : Frame E) (hR : 0 < R) (v : t.Port) (q : ℝ)
    (hq : q ∈ Icc (relayLaunchFirst t v) (portTime t v))
    {u : t.Port} {q' : ℝ} {B : Guide U u q' (guide u q')} (P : FlightOpeningPlacement J B κ)
    (cap : ℕ) (armed loaned : Bool) (restTag : VaryingInletLabel t ι cap → κ)
    (i : ι) (column : VaryingInletLabel t ι cap → x.H.E) :
    let O := A.launch v q hq
    let move : VaryingInletMove A hR ι := .launch v q hq i
    let tag := varyingInletOpeningTag armed loaned u cap restTag
    (∀ z, P.spectator (tag (move.guardedTarget cap z)) = P.spectator (tag z)) →
    (∀ z, restTag (move.guardedTarget cap z) = restTag z) →
    (∀ z, ∃ rem : O.frame.rem.E,
      O.control.put (column z) = O.frame.V (axisOccupation O.active (z.val.word i)) rem ∧
      O.control.put (column (move.guardedTarget cap z)) =
        O.frame.V (axisOccupation O.active ((move.guardedTarget cap z).val.word i)) rem) →
    ∀ z, (scheduledLaunchPulse A pose hR v).applied q (P.put (tag z) (O.control.put (column z))) =
      P.put (tag (move.guardedTarget cap z)) (O.control.put (column (move.guardedTarget cap z))) := by
  dsimp only
  intro hsp hr hfield z
  obtain ⟨rem, hin, hout⟩ := hfield z
  let O := A.launch v q hq
  let move : VaryingInletMove A hR ι := .launch v q hq i
  let out := move.guardedTarget cap z
  let tag := varyingInletOpeningTag armed loaned u cap restTag
  let occ := axisOccupation O.active (z.val.word i)
  let dest := contactLaunchTarget O z.val.stock occ
  let put := fun n r => placed E (O.frame.V n rem) (Z.sector armed loaned r (P.spectator (tag z))) (P.rotor (restTag z))
  have hact : (scheduledLaunchPulse A pose hR v).applied q (put occ z.val.stock) = put dest.1 dest.2 := by
    have h := scheduledLaunchPulse_action A pose hR v q hq armed loaned z.val.stock
      (P.spectator (tag z)) (P.rotor (restTag z)) occ rem
    dsimp only [dest, contactLaunchTarget]
    exact h.trans (by split_ifs <;> rfl)
  have hstock : out.val.stock = dest.2 := rfl
  have hword : out.val.word i = dest.1 O.active := updatePacketOccupation_at ..
  have hocc : dest.1 = axisOccupation O.active (out.val.word i) := by
    rw [hword]
    dsimp only [dest, contactLaunchTarget]
    split_ifs
    · simpa only [occ, changeNumber, Function.update_self] using
        axisOccupation_change O.active (z.val.word i) (z.val.stock v (Fin.last (relays d R)))
    · change occ = axisOccupation O.active (occ O.active)
      rw [show occ O.active = z.val.word i from axisOccupation_at ..]
  rw [hin, hout, P.put_apply, P.put_apply]
  change _ = placed E (O.frame.V (axisOccupation O.active (out.val.word i)) rem)
    (Z.sector armed loaned out.val.stock (P.spectator (tag out))) (P.rotor (restTag out))
  rw [hsp z, hr z, hstock, ← hocc]
  exact hact

/-- In compact coordinates the actual receive changes its active guide
count and capped digit, and retains the orthogonal guide remainder. -/
theorem varyingInlet_read_compact_match (A : ScheduledFlightOpenings L J H δ guide)
    (pose : Frame E) (hR : 0 < R) (hm : ∀ q, 0 ≤ L.m q) (v : t.Port) (q : ℝ)
    (hq : q ∈ Icc (relayReadFirst L v) (L.recv v))
    (P : FlightOpeningPlacement J (A.activeGuide v q hq) κ)
    (cap : ℕ) (armed loaned : Bool) (restTag : VaryingInletLabel t ι cap → κ)
    (i : ι) (column : VaryingInletLabel t ι cap → x.H.E) :
    let O := A.read v q hq
    let move : VaryingInletMove A hR ι := .read v q hq i
    let tag := varyingInletOpeningTag armed loaned v cap restTag
    (∀ z, P.remainder (tag (move.guardedTarget cap z)) = P.remainder (tag z)) →
    (∀ z, P.rest (tag (move.guardedTarget cap z)) = P.rest (tag z)) →
    (∀ z, restTag (move.guardedTarget cap z) = restTag z) →
    (∀ z, ∃ rem : O.frame.rem.E,
      O.control.put (column z) = O.frame.V (axisOccupation O.active (z.val.word i)) rem ∧
      O.control.put (column (move.guardedTarget cap z)) =
        O.frame.V (axisOccupation O.active ((move.guardedTarget cap z).val.word i)) rem) →
    ∀ z, (scheduledReadPulse A pose hR hm v).applied q (P.put (tag z) (O.control.put (column z))) =
      P.put (tag (move.guardedTarget cap z)) (O.control.put (column (move.guardedTarget cap z))) := by
  dsimp only
  intro hrem hrest hrotor hfield z
  obtain ⟨rem, hin, hout⟩ := hfield z
  let O := A.read v q hq
  let B := A.activeGuide v q hq
  let move : VaryingInletMove A hR ι := .read v q hq i
  let out := move.guardedTarget cap z
  let tag := varyingInletOpeningTag armed loaned v cap restTag
  let occ := axisOccupation O.active (z.val.word i)
  let dest := contactReadTarget O occ (z.val.guideCount v) z.val.digit (z.val.guideTail v)
  let h := P.remainder (tag z)
  let rest := P.rest (tag z)
  let rotor := P.rotor (restTag z)
  have hh : B.remainder (z.val.guideTail v) h = h := P.guideTail (tag z)
  obtain ⟨digitOut, hd, hact⟩ := scheduledReadPulse_action A pose hR hm v q hq
    armed loaned z.val.stock rest rotor occ rem (z.val.guideCount v) z.val.digit h (z.val.guideTail v) hh
  have he : digitOut = dest.2.2 := Fin.ext hd
  subst digitOut
  have hword : out.val.word i = dest.1 O.active := updatePacketOccupation_at ..
  have hguide : out.val.guideCount v = dest.2.1 := Function.update_self ..
  have hdigit : out.val.digit = dest.2.2 := rfl
  have hocc : dest.1 = axisOccupation O.active (out.val.word i) := by
    rw [hword]
    unfold dest contactReadTarget
    change changeNumber occ O.active _ = axisOccupation O.active (changeNumber occ O.active _ O.active)
    simpa only [occ, changeNumber, Function.update_self] using axisOccupation_change O.active (z.val.word i) _
  rw [hin, hout, P.put_apply, P.put_apply]
  change _ = placed E (O.frame.V (axisOccupation O.active (out.val.word i)) rem)
    (Z.sector armed loaned z.val.stock (J.slots.V out.val.digit
      (J.split.pair (B.V (out.val.guideCount v) (P.remainder (tag out))) (P.rest (tag out)))))
    (P.rotor (restTag out))
  rw [hrem z, hrest z, hrotor z, hguide, hdigit, ← hocc]
  exact hact

variable {f : Factors x} {rad : Radius} {p : Body.Calibration rad} {M : Body.Assignment f p}
variable {C : ℝ} {G : Housing M d R s₀ C δ}

/-- The literal rail gives zero exchange residual on the entire mounted
coherent chart, with its original stock words and attached clock. -/
theorem varyingInlet_mountedRail_residual_eq_zero (A : ScheduledFlightOpenings L J H δ guide)
    (hR : 0 < R) (S : HousingTensor G) (P : HousingPacketFamily c R ι)
    (level : Option (LevelIndex d R s₀)) (armed : Bool) (v : t.Port) (j : Fin (relays d R)) (q : ℝ)
    (hq : q ∈ Icc
      (relayChain Z (relayLaunchFirst t) (fun w => (relayLaunch_margin t hR w).1) v j).first
      (relayChain Z (relayLaunchFirst t) (fun w => (relayLaunch_margin t hR w).1) v j).last)
    (rest : VaryingInletLabel t ι (2 * guard d R) → Z.spectators.E) (rotor : E.frame.body.E)
    (clock : Y.dial.H.E) :
    let move : VaryingInletMove A hR ι := .rail v j q hq
    let synth := varyingInletSynthesis S P level armed rest rotor
    let place := (pairWith Y.parts clock).comp synth
    let g := relayChain Z (relayLaunchFirst t) (fun w => (relayLaunch_margin t hR w).1) v j
    (∀ z, rest (move.guardedTarget (2 * guard d R) z) = rest z) →
    place.comp (flightExchangeHamiltonian (unitaryOp (move.exchange (2 * guard d R)))) -
      (flightExchangeHamiltonian (Y.parts.left.pull (g.applied q))).comp place = 0 := by
  dsimp only
  intro hrest
  let move : VaryingInletMove A hR ι := .rail v j q hq
  let synth := varyingInletSynthesis S P level armed rest rotor
  let g := relayChain Z (relayLaunchFirst t) (fun w => (relayLaunch_margin t hR w).1) v j
  let U := unitaryOp (move.exchange (2 * guard d R))
  have he : ‖(g.applied q).comp synth - synth.comp U‖ ≤ 0 := by
    rw [varyingInlet_rail_intertwines A hR S P level armed v j q hq rest rotor hrest, sub_self, norm_zero]
  apply norm_le_zero_iff.mp
  simpa only [mul_zero] using flightMountedExchangeHamiltonian_norm_le Y clock (g.applied q) U synth he

end QG.Scalar.Records
