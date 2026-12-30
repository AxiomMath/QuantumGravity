import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightOpeningNumberGraph

/-! Off-port guide tags from the same occupied vector in the original guide charts. -/

noncomputable section
open scoped Classical InnerProductSpace
open Set

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness
open QG.Canonical.BH.Driven QG.Canonical.RelayBank

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t}
variable {E : Base x d R} {T : Ports E t} {P : Tape} {D₀ : Receiver t L P}
variable {Y : Engine E} {Z : PortBank T} {U : Lines Y D₀} {counter : Spectrum U.other}
variable {digit : ℕ → U.other.E} {J : Registers Z U counter digit}

abbrev FlightGuideWord (t : Schedule F d R s₀) := t.Port → ℕ × ℕ

abbrev FlightOffGuideWord (u : t.Port) := {v : t.Port // v ≠ u} → ℕ × ℕ

def FlightGuideWord.off (w : FlightGuideWord t) (u : t.Port) : FlightOffGuideWord u :=
  fun v => w v.val

def FlightOffGuideWord.fill {u : t.Port} (w : FlightOffGuideWord u) (n : ℕ × ℕ) : FlightGuideWord t :=
  fun v => if h : v = u then n else w ⟨v,h⟩

@[simp] theorem FlightOffGuideWord.fill_at {u : t.Port} (w : FlightOffGuideWord u) (n : ℕ × ℕ) :
    w.fill n u = n := dite_eq_left rfl

@[simp] theorem FlightOffGuideWord.fill_off {u : t.Port} (w : FlightOffGuideWord u) (n : ℕ × ℕ) :
    (w.fill n).off u = w :=
  funext fun v => dite_eq_right v.property

@[simp] theorem FlightGuideWord.off_fill (w : FlightGuideWord t) (u : t.Port) :
    (w.off u).fill (w u) = w := by
  funext v
  by_cases h : v = u
  · subst v
    exact FlightOffGuideWord.fill_at _ _
  · exact dite_eq_right h

variable {dates : t.Port → ℝ} {guide : t.Port → ℕ → U.guides.E}
variable (B : ∀ u, Guide U u (dates u) (guide u))

/-- A single original guide chart represents the same occupied guide
family, with one remainder for all active occupations in that port. -/
structure FlightGuideFactor (vector : FlightGuideWord t → U.guides.E)
    {u : t.Port} {q : ℝ} {g : ℕ → U.guides.E} (A : Guide U u q g) where
  remainder : ℕ → FlightOffGuideWord u → A.rem.E
  tail : ∀ n off, A.remainder n (remainder n off) = remainder n off
  factor : ∀ w, A.V (w u).1 (remainder (w u).2 (w.off u)) = vector w

/-- Compatibility of the original per-port guide charts on one physical
occupied family. In each port the remainder carries its own tail and all
other ports, and is independent of the active occupation in that port. -/
structure FlightJointGuideOccupation where
  vector : FlightGuideWord t → U.guides.E
  port : ∀ u, FlightGuideFactor vector (B u)
  norm_le_one : ∀ w, ‖vector w‖ ≤ 1

namespace FlightJointGuideOccupation

variable {B} (Q : FlightJointGuideOccupation B)

private theorem vector_orthogonal_at (u : t.Port) {w w' : FlightGuideWord t}
    (hne : w u ≠ w' u) : ⟪Q.vector w,Q.vector w'⟫_ℂ = 0 := by
  rw [← (Q.port u).factor w, ← (Q.port u).factor w']
  let v := (Q.port u).remainder (w u).2 (w.off u)
  let v' := (Q.port u).remainder (w' u).2 (w'.off u)
  change ⟪(B u).V (w u).1 v,(B u).V (w' u).1 v'⟫_ℂ = 0
  by_cases h : (w u).1 = (w' u).1
  · have ht : (w u).2 ≠ (w' u).2 := fun he => hne (Prod.ext h he)
    have hN : (w u).1 + (w u).2 ≠ (w' u).1 + (w' u).2 := by omega
    let N := U.number u
    let a := (B u).V (w u).1 v
    let a' := (B u).V (w' u).1 v'
    have hp : N.P {(((w u).1 + (w u).2 : ℕ) : ℝ)} a = a := by
      rw [show a = (B u).V (w u).1 v from rfl, (B u).whole, (Q.port u).tail]
    have hp' : N.P {(((w' u).1 + (w' u).2 : ℕ) : ℝ)} a' = a' := by
      rw [show a' = (B u).V (w' u).1 v' from rfl, (B u).whole, (Q.port u).tail]
    change ⟪a,a'⟫_ℂ = 0
    calc
      _ = ⟪N.P {(((w u).1 + (w u).2 : ℕ) : ℝ)} a,
        N.P {(((w' u).1 + (w' u).2 : ℕ) : ℝ)} a'⟫_ℂ := by rw [hp, hp']
      _ = ⟪a, (N.P {(((w u).1 + (w u).2 : ℕ) : ℝ)} *
          N.P {(((w' u).1 + (w' u).2 : ℕ) : ℝ)}) a'⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, (wholeCountSector_star N _).isSelfAdjoint.adjoint_eq]
        rfl
      _ = 0 := by simp only [wholeCountSector_disjoint N hN, zero_apply, inner_zero_right]
  · exact (B u).orthogonal _ _ h _ _

/-- Orthogonality is a consequence of at least one changed literal port
occupation. Distinct active occupations use the guide's columns; with
the same active occupation, changed tails use the true whole-port PVM. -/
theorem vector_orthogonal {w w' : FlightGuideWord t} (h : w ≠ w') :
    ⟪Q.vector w,Q.vector w'⟫_ℂ = 0 := by
  obtain ⟨u, hu⟩ : ∃ u, w u ≠ w' u := not_forall.mp (fun he => h (funext he))
  exact Q.vector_orthogonal_at u hu

variable {u : t.Port} {q : ℝ} {g : ℕ → U.guides.E} {A : Guide U u q g}

private theorem factor_fill (V : FlightGuideFactor Q.vector A)
    (tail active : ℕ) (tag : FlightOffGuideWord u) :
    A.V active (V.remainder tail tag) = Q.vector (tag.fill (active, tail)) := by
  simpa using V.factor (tag.fill (active, tail))

/-- The physical spectator tag is the pair of occupations at every
other port. Use the same registered remainder and rotor at every pivot. -/
def openingPlacement (V : FlightGuideFactor Q.vector A) (rest : J.rest.E) (rotor : E.frame.body.E) :
    FlightOpeningPlacement J A (FlightOffGuideWord u) where
  remainder r := V.remainder r.guideTail r.spectatorTag
  rest _ := rest
  rotor _ := rotor
  guideTail r := V.tail r.guideTail r.spectatorTag
  spectatorsSeparated := by
    intro r s h
    have hw : r.spectatorTag.fill (0,r.guideTail) ≠ s.spectatorTag.fill (0,s.guideTail) :=
      fun he => h (by
        have hx := congrArg (fun w : FlightGuideWord t => w.off u) he
        simpa only [FlightOffGuideWord.fill_off] using hx)
    have hz : ⟪V.remainder r.guideTail r.spectatorTag, V.remainder s.guideTail s.spectatorTag⟫_ℂ = 0 := by
      rw [← (A.V 0).inner_map_map, Q.factor_fill V, Q.factor_fill V]
      exact Q.vector_orthogonal hw
    rw [hz, zero_mul, zero_mul]

theorem openingPlacement_norm_le (V : FlightGuideFactor Q.vector A) (rest : J.rest.E) (rotor : E.frame.body.E)
    (hn : ‖rest‖ * ‖rotor‖ ≤ 1) (r : FlightOpeningTag t (FlightOffGuideWord u)) :
    ‖(Q.openingPlacement V rest rotor).remainder r‖ *
      ‖(Q.openingPlacement V rest rotor).rest r‖ *
      ‖(Q.openingPlacement V rest rotor).rotor r.spectatorTag‖ ≤ 1 := by
  change ‖V.remainder r.guideTail r.spectatorTag‖ * ‖rest‖ * ‖rotor‖ ≤ 1
  have h : ‖V.remainder r.guideTail r.spectatorTag‖ ≤ 1 := by
    rw [← (A.V 0).norm_map, Q.factor_fill V]
    exact Q.norm_le_one _
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_right h (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
    (by rwa [one_mul])

variable {ι : Type}

def writtenGuideWord (z : ReachedPacketLabel t ι) : FlightGuideWord t :=
  fun u => (z.guideCount u, z.guideTail u)

def writtenGuideOff (u : t.Port) (cap : ℕ) (z : VaryingInletLabel t ι cap) : FlightOffGuideWord u :=
  (writtenGuideWord z.val).off u

theorem writtenGuideOff_identifies (u : t.Port) (cap : ℕ) (z z' : VaryingInletLabel t ι cap)
    (h : writtenGuideOff u cap z = writtenGuideOff u cap z') (v : t.Port) (hv : v ≠ u) :
    (z.val.guideCount v, z.val.guideTail v) = (z'.val.guideCount v, z'.val.guideTail v) :=
  congrFun h ⟨v,hv⟩

theorem openingPlacement_spectator (V : FlightGuideFactor Q.vector A) (rest : J.rest.E) (rotor : E.frame.body.E)
    (cap : ℕ) (armed loaned : Bool) (z : VaryingInletLabel t ι cap) :
    (Q.openingPlacement V rest rotor).spectator
      (varyingInletOpeningTag armed loaned u cap (writtenGuideOff u cap) z) =
        J.slots.V z.val.digit (J.split.pair (Q.vector (writtenGuideWord z.val)) rest) := by
  change J.slots.V z.val.digit (J.split.pair (A.V (z.val.guideCount u)
    (V.remainder (z.val.guideTail u) ((writtenGuideWord z.val).off u))) rest) = _
  rw [show A.V (z.val.guideCount u) (V.remainder (z.val.guideTail u)
      ((writtenGuideWord z.val).off u)) = Q.vector (writtenGuideWord z.val) from
    V.factor (writtenGuideWord z.val)]

end FlightJointGuideOccupation

end QG.Scalar.Records
