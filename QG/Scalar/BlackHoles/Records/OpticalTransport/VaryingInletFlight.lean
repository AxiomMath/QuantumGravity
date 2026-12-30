import QG.Scalar.BlackHoles.Records.OpticalTransport.VaryingInletCoefficients

/-! Physical rows and endpoint comparison while the written inlet changes. -/

noncomputable section

set_option maxHeartbeats 1300000

open Set
open scoped Classical

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape
open QG.Canonical.AppliedControls QG.Canonical.BH.Driven QG.Canonical.RelayBank
open private axisOccupation_at axisOccupation_change flightColumnError from
  QG.Scalar.BlackHoles.Records.OpticalTransport.FlightOccupationError
open private contactReadTarget_axis from QG.Scalar.BlackHoles.Records.OpticalTransport.ScheduledHousingContact

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t} {ι : Type} [Fintype ι]
variable {E : Base x d R} {T : Ports E t} {Tape₀ : Tape} {D₀ : Receiver t L Tape₀}
variable {Y : Engine E} {Z : PortBank T} {U : Lines Y D₀} {counter : Spectrum U.other}
variable {digit : ℕ → U.other.E} {guide : t.Port → ℝ → ℕ → U.guides.E}
variable {J : Registers Z U counter digit} {H : Harmonics} {δ : ℝ}
variable {f : Factors x} {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
variable {C : ℝ} {G : Housing M d R s₀ C δ}

/-- Write the whole stock and retain the actual body level. A flight transfer
changes the written stock independently of that level. -/
def varyingInletColumn (S : HousingTensor G) (P : HousingPacketFamily c R ι)
    (level : Option (LevelIndex d R s₀)) (armed : Bool)
    (z : VaryingInletLabel t ι (2 * guard d R)) (rest : Z.spectators.E)
    (rotor : E.frame.body.E) : JointColumn S Z :=
  ⟨level, armed, z.val.stock, housingPacketSoft S P z.val.word (z.val.word_le_total.trans z.property),
    rest, rotor⟩

/-- On entry the varying chart represents the same physical contact row. -/
theorem varyingInletColumn_eq_reachedPacketRow (S : HousingTensor G) (P : HousingPacketFamily c R ι)
    {u : t.Port} {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a)
    (k : ContactBlockIndex u a label) (z : GuardedReachedLabel t ι u k.val (2 * guard d R))
    (rest : Z.spectators.E) (rotor : E.frame.body.E) :
    (varyingInletColumn S P (some (contactRowLevel u ha hl k)) true
      (fixedInletEmbedding u k.val (2 * guard d R) z) rest rotor).vector =
      reachedPacketRow S P ha hl k z.val
        (by simpa only [z.val.onRow_eq_of_inlet u k.val z.property.1] using z.property.2) rest rotor := by
  have hstock := congrArg ReachedPacketLabel.stock (z.val.onRow_eq_of_inlet u k.val z.property.1)
  exact congrArg (fun stock => (⟨some (contactRowLevel u ha hl k), true, stock,
    housingPacketSoft S P z.val.word (z.val.word_le_total.trans z.property.2), rest, rotor⟩ :
    JointColumn S Z).vector) hstock.symm

/-- Extend the placed written rows linearly over the full varying chart. -/
def varyingInletSynthesis (S : HousingTensor G) (P : HousingPacketFamily c R ι)
    (level : Option (LevelIndex d R s₀)) (armed : Bool)
    (rest : VaryingInletLabel t ι (2 * guard d R) → Z.spectators.E) (rotor : E.frame.body.E) :
    (Register (VaryingInletLabel t ι (2 * guard d R))).E →L[ℂ] E.kit.H.E :=
  let B := EuclideanSpace.basisFun (VaryingInletLabel t ι (2 * guard d R)) ℂ
  (B.toBasis.constr ℂ (fun z => (varyingInletColumn S P level armed z (rest z) rotor).vector)).toContinuousLinearMap

theorem varyingInletSynthesis_basis (S : HousingTensor G) (P : HousingPacketFamily c R ι)
    (level : Option (LevelIndex d R s₀)) (armed : Bool)
    (rest : VaryingInletLabel t ι (2 * guard d R) → Z.spectators.E) (rotor : E.frame.body.E)
    (z : VaryingInletLabel t ι (2 * guard d R)) :
    varyingInletSynthesis S P level armed rest rotor
      (EuclideanSpace.basisFun (VaryingInletLabel t ι (2 * guard d R)) ℂ z) =
        (varyingInletColumn S P level armed z (rest z) rotor).vector :=
  (EuclideanSpace.basisFun (VaryingInletLabel t ι (2 * guard d R)) ℂ).toBasis.constr_basis ℂ _ z

/-- At the transition all coherent input coefficients synthesize the same
physical column under the isometric inclusion of the fixed inlet slice. -/
theorem varyingInletSynthesis_comp_fixed (S : HousingTensor G) (P : HousingPacketFamily c R ι)
    {u : t.Port} {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a)
    (k : ContactBlockIndex u a label)
    (rest : VaryingInletLabel t ι (2 * guard d R) → Z.spectators.E) (rotor : E.frame.body.E)
    (fixed : (Register (GuardedReachedLabel t ι u k.val (2 * guard d R))).E →L[ℂ] E.kit.H.E)
    (hfixed : ∀ z : GuardedReachedLabel t ι u k.val (2 * guard d R),
      fixed (EuclideanSpace.basisFun (GuardedReachedLabel t ι u k.val (2 * guard d R)) ℂ z) =
        reachedPacketRow S P ha hl k z.val
          (by simpa only [z.val.onRow_eq_of_inlet u k.val z.property.1] using z.property.2)
          (rest (fixedInletEmbedding u k.val (2 * guard d R) z)) rotor) :
    (varyingInletSynthesis S P (some (contactRowLevel u ha hl k)) true rest rotor).comp
      (fixedInletCoefficientIsometry (ι := ι) u k.val (2 * guard d R)).toContinuousLinearMap = fixed := by
  let B := EuclideanSpace.basisFun (GuardedReachedLabel t ι u k.val (2 * guard d R)) ℂ
  apply ContinuousLinearMap.coe_injective
  apply B.toBasis.ext
  intro z
  change varyingInletSynthesis S P (some (contactRowLevel u ha hl k)) true rest rotor
    (fixedInletCoefficientIsometry (ι := ι) u k.val (2 * guard d R) (B z)) = fixed (B z)
  rw [fixedInletCoefficientIsometry_basis, varyingInletSynthesis_basis, hfixed]
  exact varyingInletColumn_eq_reachedPacketRow S P ha hl k z _ rotor

/-- The installed rail carries the row with the written hop even when a
stock slot at the retained inlet changes. -/
theorem varyingInlet_rail_applied (hR : 0 < R) (S : HousingTensor G) (P : HousingPacketFamily c R ι)
    (level : Option (LevelIndex d R s₀)) (armed : Bool) (v : t.Port) (j : Fin (relays d R)) (q : ℝ)
    (z : VaryingInletLabel t ι (2 * guard d R)) (rest : Z.spectators.E) (rotor : E.frame.body.E) :
    let g := relayChain Z (relayLaunchFirst t) (fun w => (relayLaunch_margin t hR w).1) v j
    let out : VaryingInletLabel t ι (2 * guard d R) := ⟨z.val.relay v j,
      (z.val.relay_total v j).trans_le z.property⟩
    g.applied q (varyingInletColumn S P level armed z rest rotor).vector =
      (varyingInletColumn S P level armed out rest rotor).vector := by
  let column := varyingInletColumn S P level armed z rest rotor
  exact relayChain_exchange Z (relayLaunchFirst t) (fun w => (relayLaunch_margin t hR w).1) v j q
    armed (loanUp d R level) z.val.stock rest rotor column.field

/-- A rail with unchanged spectators intertwines the synthesis on the
entire coherent coefficient register. -/
theorem varyingInlet_rail_intertwines (A : ScheduledFlightOpenings L J H δ guide)
    (hR : 0 < R) (S : HousingTensor G) (P : HousingPacketFamily c R ι)
    (level : Option (LevelIndex d R s₀)) (armed : Bool) (v : t.Port) (j : Fin (relays d R)) (q : ℝ)
    (hq : q ∈ Icc
      (relayChain Z (relayLaunchFirst t) (fun w => (relayLaunch_margin t hR w).1) v j).first
      (relayChain Z (relayLaunchFirst t) (fun w => (relayLaunch_margin t hR w).1) v j).last)
    (rest : VaryingInletLabel t ι (2 * guard d R) → Z.spectators.E) (rotor : E.frame.body.E) :
    let move : VaryingInletMove A hR ι := .rail v j q hq
    let synth := varyingInletSynthesis S P level armed rest rotor
    let g := relayChain Z (relayLaunchFirst t) (fun w => (relayLaunch_margin t hR w).1) v j
    (∀ z, rest (move.guardedTarget (2 * guard d R) z) = rest z) →
    (g.applied q).comp synth = synth.comp (unitaryOp (move.exchange (2 * guard d R))) := by
  dsimp only
  intro hrest
  let B := EuclideanSpace.basisFun (VaryingInletLabel t ι (2 * guard d R)) ℂ
  let move : VaryingInletMove A hR ι := .rail v j q hq
  let synth := varyingInletSynthesis S P level armed rest rotor
  let g := relayChain Z (relayLaunchFirst t) (fun w => (relayLaunch_margin t hR w).1) v j
  apply ContinuousLinearMap.coe_injective
  apply B.toBasis.ext
  intro z
  change g.applied q (synth (B z)) = synth (move.exchange (2 * guard d R) (B z))
  rw [VaryingInletMove.exchange_basis]
  unfold synth
  rw [varyingInletSynthesis_basis, varyingInletSynthesis_basis, hrest]
  exact varyingInlet_rail_applied hR S P level armed v j q z (rest z) rotor

/-- Applied launch error with the literal stock, including at the current
inlet port. The only field comparison premises are the two aperture-column
errors for a common opening remainder. -/
theorem varyingInlet_launch_applied_error (A : ScheduledFlightOpenings L J H δ guide)
    (pose : Frame E) (hR : 0 < R) (v : t.Port) (q : ℝ)
    (hq : q ∈ Icc (relayLaunchFirst t v) (portTime t v))
    (S : HousingTensor G) (P : HousingPacketFamily c R ι) (i : ι)
    (level : Option (LevelIndex d R s₀)) (armed : Bool)
    (z : VaryingInletLabel t ι (2 * guard d R)) (rest : Z.spectators.E) (rotor : E.frame.body.E)
    (rem : (A.launch v q hq).frame.rem.E) {ε ε' : ℝ} :
    let O := A.launch v q hq
    let move : VaryingInletMove A hR ι := .launch v q hq i
    let out := move.guardedTarget (2 * guard d R) z
    let before := varyingInletColumn S P level armed z rest rotor
    let after := varyingInletColumn S P level armed out rest rotor
    (‖before.field - O.frame.V (axisOccupation O.active (z.val.word i)) rem‖ ≤ ε) →
    (‖O.frame.V (axisOccupation O.active (out.val.word i)) rem - after.field‖ ≤ ε') →
    ‖(scheduledLaunchPulse A pose hR v).applied q before.vector - after.vector‖ ≤
      (ε + ε') * ‖rest‖ * ‖rotor‖ := by
  dsimp only
  intro hbefore hafter
  let O := A.launch v q hq
  let g := scheduledLaunchPulse A pose hR v
  let occ := axisOccupation O.active (z.val.word i)
  let dest := contactLaunchTarget O z.val.stock occ
  let move : VaryingInletMove A hR ι := .launch v q hq i
  let out := move.guardedTarget (2 * guard d R) z
  let before := varyingInletColumn S P level armed z rest rotor
  let after := varyingInletColumn S P level armed out rest rotor
  let put := fun n r => placed E (O.frame.V n rem) (Z.sector armed (loanUp d R level) r rest) rotor
  have hact : g.applied q (put occ z.val.stock) = put dest.1 dest.2 := by
    have h := scheduledLaunchPulse_action A pose hR v q hq armed (loanUp d R level)
      z.val.stock rest rotor occ rem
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
  rw [hocc, ← hstock] at hact
  have h := flightColumnError g q before.field (O.frame.V occ rem)
    (O.frame.V (axisOccupation O.active (out.val.word i)) rem) after.field
    (Z.sector armed (loanUp d R level) z.val.stock rest)
    (Z.sector armed (loanUp d R level) out.val.stock rest) rotor hact
  rw [LinearIsometry.norm_map, LinearIsometry.norm_map, ← add_mul] at h
  exact h.trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add hbefore hafter) (norm_nonneg rest)) (norm_nonneg rotor)

/-- Applied receive error on the same varying stock chart, with the actual
guide remainder number and capped counter output. -/
theorem varyingInlet_read_applied_error (A : ScheduledFlightOpenings L J H δ guide)
    (pose : Frame E) (hR : 0 < R) (hm : ∀ q, 0 ≤ L.m q) (v : t.Port) (q : ℝ)
    (hq : q ∈ Icc (relayReadFirst L v) (L.recv v))
    (S : HousingTensor G) (P : HousingPacketFamily c R ι) (i : ι)
    (level : Option (LevelIndex d R s₀)) (armed : Bool) (z : VaryingInletLabel t ι (2 * guard d R))
    (h : (A.activeGuide v q hq).rem.E) (hh : (A.activeGuide v q hq).remainder (z.val.guideTail v) h = h)
    (rest : J.rest.E) (rotor : E.frame.body.E) (rem : (A.read v q hq).frame.rem.E) {ε ε' : ℝ} :
    let O := A.read v q hq
    let B := A.activeGuide v q hq
    let move : VaryingInletMove A hR ι := .read v q hq i
    let out := move.guardedTarget (2 * guard d R) z
    let spectator := fun k digit => J.slots.V digit (J.split.pair (B.V k h) rest)
    let before := varyingInletColumn S P level armed z (spectator (z.val.guideCount v) z.val.digit) rotor
    let after := varyingInletColumn S P level armed out (spectator (out.val.guideCount v) out.val.digit) rotor
    (‖before.field - O.frame.V (axisOccupation O.active (z.val.word i)) rem‖ ≤ ε) →
    (‖O.frame.V (axisOccupation O.active (out.val.word i)) rem - after.field‖ ≤ ε') →
    ‖(scheduledReadPulse A pose hR hm v).applied q before.vector - after.vector‖ ≤
      (ε + ε') * (‖h‖ * ‖rest‖) * ‖rotor‖ := by
  dsimp only
  intro hbefore hafter
  let O := A.read v q hq
  let B := A.activeGuide v q hq
  let g := scheduledReadPulse A pose hR hm v
  let move : VaryingInletMove A hR ι := .read v q hq i
  let out := move.guardedTarget (2 * guard d R) z
  let occ := axisOccupation O.active (z.val.word i)
  let dest := contactReadTarget O occ (z.val.guideCount v) z.val.digit (z.val.guideTail v)
  let spectator := fun k digit => J.slots.V digit (J.split.pair (B.V k h) rest)
  let before := varyingInletColumn S P level armed z (spectator (z.val.guideCount v) z.val.digit) rotor
  let after := varyingInletColumn S P level armed out (spectator (out.val.guideCount v) out.val.digit) rotor
  let int := Z.sector armed (loanUp d R level) z.val.stock
  have hword : out.val.word i = dest.1 O.active := updatePacketOccupation_at ..
  have hguide : out.val.guideCount v = dest.2.1 := Function.update_self ..
  have hdigit : out.val.digit = dest.2.2 := rfl
  have hactive := (z.val.component_le_word i).trans (z.val.word_le_total.trans z.property)
  have hocc : dest.1 = axisOccupation O.active (out.val.word i) := by
    rw [hword]
    exact (contactReadTarget_axis O hactive (z.val.guideCount v) z.val.digit (z.val.guideTail v)).1
  obtain ⟨digitOut, hd, hact⟩ := scheduledReadPulse_action A pose hR hm v q hq
    armed (loanUp d R level) z.val.stock rest rotor occ rem (z.val.guideCount v) z.val.digit h
      (z.val.guideTail v) hh
  have he : digitOut = dest.2.2 := Fin.ext hd
  subst digitOut
  change g.applied q (placed E (O.frame.V occ rem) (int (spectator (z.val.guideCount v) z.val.digit)) rotor) =
    placed E (O.frame.V dest.1 rem) (int (spectator dest.2.1 dest.2.2)) rotor at hact
  rw [hocc, ← hguide, ← hdigit] at hact
  have he := flightColumnError g q before.field (O.frame.V occ rem)
    (O.frame.V (axisOccupation O.active (out.val.word i)) rem) after.field
    (int (spectator (z.val.guideCount v) z.val.digit)) (int (spectator (out.val.guideCount v) out.val.digit))
    rotor hact
  have hs (k m) : ‖int (spectator k m)‖ = ‖h‖ * ‖rest‖ := by
    simp only [int, spectator, LinearIsometry.norm_map, Witness.pairNorm]
  rw [hs, hs, ← add_mul] at he
  exact he.trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add hbefore hafter) (mul_nonneg (norm_nonneg h) (norm_nonneg rest)))
    (norm_nonneg rotor)

end QG.Scalar.Records
