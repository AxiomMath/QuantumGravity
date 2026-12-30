import QG.Scalar.BlackHoles.Records.Histories.ContactBlockTransport
import QG.Scalar.BlackHoles.Records.OpticalTransport.CompactFlightGates
import QG.Scalar.BlackHoles.Records.OpticalTransport.GuardedRelay

/-! The installed flight exchanges on the actual retained contact rows. -/

noncomputable section
open Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Recognition
open QG.Canonical.BH.Driven QG.Canonical.RelayBank
open private launchLabels launchLabels_involutive readCore readCore_involutive
  from QG.Scalar.BlackHoles.Records.OpticalTransport.CompactFlightGates

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}
  {t : Schedule F d R s₀} {E : Base x d R} {f : Factors x} {b : Radius}
  {p : Body.Calibration b} {M : Body.Assignment f p} {C δ : ℝ}
  {G : Housing M d R s₀ C δ} {T : Ports E t} {H : HousingTensor G} {P : PortBank T}
  {L : Route t} {harm : Harmonics} {u v : t.Port} {q : ℝ}

private theorem contact_write_off (number : PortOccupations t) (hvu : v ≠ u)
    (k : ℕ) (j : Fin (relays d R + 1)) : number.write u 0 k v j = number v j := by
  simp [PortOccupations.write, hvu]

/-- Distinct ports have independent literal stock writes, even when
`Fin.last (relays d R)` is the same slot number as the contact slot. -/
theorem contact_write_commutes (number : PortOccupations t) (hvu : v ≠ u)
    (k m : ℕ) (j : Fin (relays d R + 1)) :
    (number.write u 0 k).write v j m = (number.write v j m).write u 0 k := by
  funext a i
  by_cases h₁ : a = v ∧ i = j
  · obtain ⟨rfl, rfl⟩ := h₁
    simp [PortOccupations.write, hvu]
  · by_cases h₂ : a = u ∧ i = 0
    · simp [PortOccupations.write, h₂, Ne.symm hvu]
    · simp [PortOccupations.write, h₁, h₂]

/-- A change of an earlier stock slot lands in an orthogonal copy of the
later active block, independently of all the spectator vectors. -/
theorem contactBlock_orthogonal_of_earlier_stock (hvu : v ≠ u)
    {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a) (number number' : PortOccupations t)
    (j : Fin (relays d R + 1)) (hn : number v j ≠ number' v j)
    (soft soft' : H.modes.E) (rest rest' : P.spectators.E) (rotor rotor' : E.frame.body.E)
    (k l : ContactBlockIndex u a label) :
    ⟪(contactBlockColumn u ha hl number soft rest rotor k).vector,
      (contactBlockColumn u ha hl number' soft' rest' rotor' l).vector⟫_ℂ = 0 := by
  rw [jointColumn_inner, ite_eq_right]
  intro he
  apply hn
  have h := congrArg (fun a : Option (LevelIndex d R s₀) × Bool × PortOccupations t => a.2.2 v j) he
  simpa only [contactBlockColumn, contact_write_off number hvu, contact_write_off number' hvu] using h

/-- The guard of an earlier relay uses only its two literal stock slots. -/
theorem contact_hop_commutes (number : PortOccupations t) (hvu : v ≠ u)
    (k : ℕ) (j : Fin (relays d R)) :
    hop (number.write u 0 k) v j = (hop number v j).write u 0 k := by
  rw [hop, contact_write_off number hvu, contact_write_off number hvu, hop]
  split_ifs with h
  · rw [contact_write_commutes number hvu, contact_write_commutes (number.write v j.castSucc _) hvu]
  · rfl

/-- The physical housed field of a retained row is independent of the
stock slots, guide register and rotor. -/
def contactBlockField (H : HousingTensor G) (u : t.Port) {a label : ℕ}
    (ha : a ≤ s₀) (hl : label < D d R a) (soft : H.modes.E)
    (k : ContactBlockIndex u a label) : x.H.E :=
  let r := contactRowLevel u ha hl k
  x.J (G.V r.1.val (ket r.2) (H.softIso soft))

/-- Reached-column supplier for one earlier aperture and the complete
retained block. The occupation is common across the literal rows.
For each row the same aperture remainder is used before and after
the exchange, while the two housing soft inputs are each common across
the block. This statement is in the physical field Hilbert space. -/
structure ContactOpeningFields {aperture : ℝ} {a label : ℕ}
    (A : Opening x harm L v q aperture δ) (H : HousingTensor G) (u : t.Port)
    (ha : a ≤ s₀) (hl : label < D d R a)
    (soft soft' : H.modes.E) (n n' : (↥d.list × Fin A.n) → ℕ) where
  remainder : ContactBlockIndex u a label → A.frame.rem.E
  incoming : ∀ k, contactBlockField H u ha hl soft k = A.frame.V n (remainder k)
  outgoing : ∀ k, contactBlockField H u ha hl soft' k = A.frame.V n' (remainder k)

/-- The earlier launch's exact branch before inserting the selected
contact occupation. It keeps the complete aperture occupation sum. -/
def contactLaunchTarget {aperture : ℝ} (A : Opening x harm L v q aperture δ)
    (number : PortOccupations t) (n : (↥d.list × Fin A.n) → ℕ) :
    ((↥d.list × Fin A.n) → ℕ) × PortOccupations t :=
  let j := Fin.last (relays d R)
  if (∑ i, n i) + number v j ≤ guard d R then
    (changeNumber n A.active (number v j), number.write v j (n A.active))
  else (n, number)

/-- Writing a chosen contact row has no effect on the earlier launch
branch or on its field output. -/
theorem contactLaunchTarget_write (A : Opening x harm L v q 1 δ)
    (hvu : v ≠ u) (number : PortOccupations t) (n : (↥d.list × Fin A.n) → ℕ) (k : ℕ) :
    contactLaunchTarget A (number.write u 0 k) n =
      ((contactLaunchTarget A number n).1, (contactLaunchTarget A number n).2.write u 0 k) := by
  simp only [contactLaunchTarget, contact_write_off number hvu]
  split_ifs
  · rw [contact_write_commutes number hvu]
  · rfl

private theorem contactLaunchTarget_involutive (A : Opening x harm L v q 1 δ)
    (number : PortOccupations t) (n : (↥d.list × Fin A.n) → ℕ) :
    let out := contactLaunchTarget A number n
    contactLaunchTarget A out.2 out.1 = (n, number) := by
  have he (number : PortOccupations t) (n : (↥d.list × Fin A.n) → ℕ) :
      launchLabels A (n, true, true, number) =
        ((contactLaunchTarget A number n).1, true, true, (contactLaunchTarget A number n).2) := by
    simp only [launchLabels, contactLaunchTarget]
    split_ifs <;> rfl
  have h := launchLabels_involutive A (n, true, true, number)
  rw [he, he] at h
  exact congrArg (fun a => (a.1, a.2.2.2)) h

/-- The earlier launch takes every row to the corresponding row of the
target copy of the same active contact block. Its guides, counter,
remainder and rotor in the stock spectator are untouched. -/
theorem contactLaunch_applied_rows (A : Opening x harm L v q 1 δ)
    (hvu : v ≠ u) (g : Pulse E.kit.H) (hg : sends A P g)
    {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a)
    (number : PortOccupations t) (n : (↥d.list × Fin A.n) → ℕ)
    (soft soft' : H.modes.E) (rest : P.spectators.E) (rotor : E.frame.body.E)
    (fields : ContactOpeningFields A H u ha hl soft soft' n (contactLaunchTarget A number n).1) :
    ∀ k, g.applied q (contactBlockColumn u ha hl number soft rest rotor k).vector =
      (contactBlockColumn u ha hl (contactLaunchTarget A number n).2 soft' rest rotor k).vector := by
  intro k
  let rb := loanUp d R (some (contactRowLevel u ha hl k))
  let put := fun n r => placed E (A.frame.V n (fields.remainder k)) (P.sector true rb r rest) rotor
  change g.applied q (placed E (contactBlockField H u ha hl soft k)
      (P.sector true rb (number.write u 0 k.val) rest) rotor) =
    placed E (contactBlockField H u ha hl soft' k)
      (P.sector true rb ((contactLaunchTarget A number n).2.write u 0 k.val) rest) rotor
  rw [fields.incoming, fields.outgoing]
  have h := hg true rb (number.write u 0 k.val) rest rotor n (fields.remainder k)
  have he : g.applied q (put n (number.write u 0 k.val)) =
      put (contactLaunchTarget A (number.write u 0 k.val) n).1
        (contactLaunchTarget A (number.write u 0 k.val) n).2 := by
    dsimp only [contactLaunchTarget]
    exact h.trans (by split_ifs <;> rfl)
  rw [contactLaunchTarget_write A hvu] at he
  exact he

/-- Counter output of the literal earlier receive. The bound comes from the
installed cap, and the branch includes the actual guide remainder number
and every nonactive aperture occupation. -/
def contactReadTarget {aperture : ℝ} (A : Opening x harm L v q aperture δ)
    (n : (↥d.list × Fin A.n) → ℕ) (k : ℕ) (m : Fin (s₀ + 1)) (tail : ℕ) :
    ((↥d.list × Fin A.n) → ℕ) × ℕ × Fin (s₀ + 1) :=
  let other := tail + ∑ i ∈ Finset.univ.erase A.active, n i
  let r := receiveAll (t.freq v) s₀ (guard d R) other (n A.active) k m.val
  (changeNumber n A.active r.1, r.2.1,
    ⟨r.2.2, Nat.lt_succ_of_le (receiveAll_counter_le _ _ _ _ _ _ _ (Nat.le_of_lt_succ m.isLt))⟩)

private theorem contactReadTarget_involutive (A : Opening x harm L v q 4 δ)
    (n : (↥d.list × Fin A.n) → ℕ) (k : ℕ) (m : Fin (s₀ + 1)) (tail : ℕ) :
    let out := contactReadTarget A n k m tail
    contactReadTarget A out.1 out.2.1 out.2.2 tail = (n, k, m) :=
  readCore_involutive A.active (t.freq v) s₀ (guard d R) tail (n, k, m)

variable {Tape₀ : Tape} {D₀ : Receiver t L Tape₀} {Y : Engine E}
  {U : Lines Y D₀} {counter : Spectrum U.other} {digit : ℕ → U.other.E}

/-- A changed counter digit likewise gives orthogonal registered copies
even if the written stock slots agree. -/
theorem contactBlock_orthogonal_of_counter (J : Registers P U counter digit)
    {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a) (number number' : PortOccupations t)
    {m m' : Fin (s₀ + 1)} (hm : m ≠ m')
    (g g' : U.guides.E) (z z' : J.rest.E) (soft soft' : H.modes.E)
    (rotor rotor' : E.frame.body.E) (k l : ContactBlockIndex u a label) :
    ⟪(contactBlockColumn u ha hl number soft (J.slots.V m (J.split.pair g z)) rotor k).vector,
      (contactBlockColumn u ha hl number' soft' (J.slots.V m' (J.split.pair g' z')) rotor' l).vector⟫_ℂ = 0 := by
  rw [jointColumn_inner]
  split
  · change ⟪soft, soft'⟫_ℂ *
      (⟪J.slots.V m (J.split.pair g z), J.slots.V m' (J.split.pair g' z')⟫_ℂ * ⟪rotor, rotor'⟫_ℂ) = 0
    rw [J.slots.orthogonal m m' hm, zero_mul, mul_zero]
  · rfl

/-- The earlier read changes only the prescribed field axis and guide
occupation and counter digit. It conserves the full stock configuration and
retains the same guide remainder and the same registered spectator. -/
theorem contactRead_applied_rows (A : Opening x harm L v q 4 δ)
    (J : Registers P U counter digit) {guide : ℕ → U.guides.E}
    (B : Guide U v q guide) (g : Pulse E.kit.H) (hg : receives A J B g)
    {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a) (number : PortOccupations t)
    (n : (↥d.list × Fin A.n) → ℕ) (kGuide : ℕ) (m : Fin (s₀ + 1)) (tail : ℕ)
    (h : B.rem.E) (hh : B.remainder tail h = h) (z : J.rest.E) (rotor : E.frame.body.E)
    (soft soft' : H.modes.E)
    (fields : ContactOpeningFields A H u ha hl soft soft' n (contactReadTarget A n kGuide m tail).1) :
    let out := contactReadTarget A n kGuide m tail
    let rest := J.slots.V m (J.split.pair (B.V kGuide h) z)
    let rest' := J.slots.V out.2.2 (J.split.pair (B.V out.2.1 h) z)
    ∀ k, g.applied q (contactBlockColumn u ha hl number soft rest rotor k).vector =
      (contactBlockColumn u ha hl number soft' rest' rotor k).vector := by
  dsimp only
  intro k
  let rb := loanUp d R (some (contactRowLevel u ha hl k))
  let rest := J.slots.V m (J.split.pair (B.V kGuide h) z)
  let out := contactReadTarget A n kGuide m tail
  let rest' := J.slots.V out.2.2 (J.split.pair (B.V out.2.1 h) z)
  change g.applied q (placed E (contactBlockField H u ha hl soft k)
      (P.sector true rb (number.write u 0 k.val) rest) rotor) =
    placed E (contactBlockField H u ha hl soft' k)
      (P.sector true rb (number.write u 0 k.val) rest') rotor
  rw [fields.incoming, fields.outgoing]
  obtain ⟨m', hm', hact⟩ := hg true rb (number.write u 0 k.val) z rotor n
    (fields.remainder k) kGuide m h tail hh
  have he : m' = out.2.2 := Fin.ext hm'
  subst m'
  exact hact

/-- Unlike the aperture exchanges, an earlier installed relay needs no
compatibility supplier for the reached field or the guide factors. -/
theorem contactRelay_applied_rows (hvu : v ≠ u) (j : Fin (relays d R))
    {start stop : ℝ} (hs : start < stop)
    {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a) (number : PortOccupations t)
    (soft : H.modes.E) (rest : P.spectators.E) (rotor : E.frame.body.E) :
    ∀ k, (relayPulse P v j hs).applied q (contactBlockColumn u ha hl number soft rest rotor k).vector =
      (contactBlockColumn u ha hl (hop number v j) soft rest rotor k).vector := by
  intro k
  let w := contactBlockField H u ha hl soft k
  let rb := loanUp d R (some (contactRowLevel u ha hl k))
  change (relayPulse P v j hs).applied q (placed E w (P.sector true rb (number.write u 0 k.val) rest) rotor) =
    placed E w (P.sector true rb ((hop number v j).write u 0 k.val) rest) rotor
  rw [relayPulse_exchange, contact_hop_commutes number hvu]

/-- The literal earlier launch generator preserves the sum of the source
and target contact copies and commutes with the sampled emit generator
on that sum. -/
theorem contactLaunch_swap_transport (hR : 0 < R) (draw : Draw t)
    (A : Opening x harm L v q 1 δ) (hvu : v ≠ u)
    (g : Pulse E.kit.H) (hs : positiveSwap g) (hg : sends A P g)
    {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a)
    (number : PortOccupations t) (n : (↥d.list × Fin A.n) → ℕ)
    (soft soft' : H.modes.E) (rest : P.spectators.E) (rotor : E.frame.body.E)
    (fields : ContactOpeningFields A H u ha hl soft soft' n (contactLaunchTarget A number n).1) :
    let row := fun k => (contactBlockColumn u ha hl number soft rest rotor k).vector
    let row' := fun k =>
      (contactBlockColumn u ha hl (contactLaunchTarget A number n).2 soft' rest rotor k).vector
    let emit := installedContactPulse (H := H) (P := P) hR u draw
    let S := Submodule.span ℂ (range row) ⊔ Submodule.span ℂ (range row')
    ∀ w ∈ S, g.op q w ∈ S ∧
      ∀ s, g.op q (emit.op s w) = emit.op s (g.op q w) := by
  dsimp only
  let out := contactLaunchTarget A number n
  have hr : contactLaunchTarget A out.2 out.1 = (n, number) := contactLaunchTarget_involutive A number n
  have hfields : ContactOpeningFields A H u ha hl soft' soft out.1
      (contactLaunchTarget A out.2 out.1).1 := by
    rw [hr]
    exact ⟨fields.remainder, fields.outgoing, fields.incoming⟩
  have hrows := contactLaunch_applied_rows A hvu g hg ha hl number n soft soft' rest rotor fields
  have hback := contactLaunch_applied_rows A hvu g hg ha hl out.2 out.1 soft' soft rest rotor hfields
  simp only [hr] at hback
  exact contactBlock_swap_invariant hR u draw ha hl number out.2 soft soft' rest rest rotor g hs q hrows hback

/-- The analogous exact relation for an earlier read, with the complete
registered guide and counter output of the installation. Since the read
law leaves the whole stock configuration unchanged, the relation needs
no separate distinct-port hypothesis on stock slots. -/
theorem contactRead_swap_transport (hR : 0 < R) (draw : Draw t)
    (A : Opening x harm L v q 4 δ) (J : Registers P U counter digit)
    {guide : ℕ → U.guides.E} (B : Guide U v q guide)
    (g : Pulse E.kit.H) (hs : positiveSwap g) (hg : receives A J B g)
    {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a) (number : PortOccupations t)
    (n : (↥d.list × Fin A.n) → ℕ) (kGuide : ℕ) (m : Fin (s₀ + 1)) (tail : ℕ)
    (h : B.rem.E) (hh : B.remainder tail h = h) (z : J.rest.E) (rotor : E.frame.body.E)
    (soft soft' : H.modes.E)
    (fields : ContactOpeningFields A H u ha hl soft soft' n (contactReadTarget A n kGuide m tail).1) :
    let out := contactReadTarget A n kGuide m tail
    let rest := J.slots.V m (J.split.pair (B.V kGuide h) z)
    let rest' := J.slots.V out.2.2 (J.split.pair (B.V out.2.1 h) z)
    let row := fun k => (contactBlockColumn u ha hl number soft rest rotor k).vector
    let row' := fun k => (contactBlockColumn u ha hl number soft' rest' rotor k).vector
    let emit := installedContactPulse (H := H) (P := P) hR u draw
    let S := Submodule.span ℂ (range row) ⊔ Submodule.span ℂ (range row')
    ∀ w ∈ S, g.op q w ∈ S ∧
      ∀ s, g.op q (emit.op s w) = emit.op s (g.op q w) := by
  dsimp only
  let out := contactReadTarget A n kGuide m tail
  have hr : contactReadTarget A out.1 out.2.1 out.2.2 tail = (n, kGuide, m) :=
    contactReadTarget_involutive A n kGuide m tail
  have hfields : ContactOpeningFields A H u ha hl soft' soft out.1
      (contactReadTarget A out.1 out.2.1 out.2.2 tail).1 := by
    rw [hr]
    exact ⟨fields.remainder, fields.outgoing, fields.incoming⟩
  have hrows := contactRead_applied_rows A J B g hg ha hl number n kGuide m tail h hh z rotor soft soft' fields
  have hback := contactRead_applied_rows A J B g hg ha hl number out.1 out.2.1 out.2.2 tail
    h hh z rotor soft' soft hfields
  dsimp only at hback
  simp only [hr] at hback
  exact contactBlock_swap_invariant hR u draw ha hl number number soft soft' _ _ rotor g hs q hrows hback

end QG.Scalar.Records
