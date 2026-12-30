import QG.Scalar.BlackHoles.Records.OpticalTransport.OpeningColumnComparison
import QG.Scalar.BlackHoles.Records.OpticalTransport.ScheduledFlightPulses

/-! Transfer of exact compact launch and receive actions to ordinary
physical wave columns on the same stock and spectator states. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Recognition Witness
open QG.Canonical.BH.Driven QG.Canonical.RelayBank

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {E : Base x d R} {T : Ports E t}
variable {L : Route t} {H : Harmonics} {δ q : ℝ} {u : t.Port} {P : Tape}
variable {D : Receiver t L P} {Y : Engine E}

private theorem axisOccupation_at {ι : Type} (i : ι) (n : ℕ) : axisOccupation i n i = n :=
  Pi.single_eq_same (M := fun _ => ℕ) i n

private theorem axisOccupation_off {ι : Type} {i j : ι} (h : j ≠ i) (n : ℕ) :
    axisOccupation i n j = 0 := Pi.single_eq_of_ne (M := fun _ => ℕ) h n

private theorem axisOccupation_change {ι : Type} (i : ι) (n m : ℕ) :
    changeNumber (axisOccupation i n) i m = axisOccupation i m := by
  classical
  funext j
  by_cases hj : j = i
  · subst j
    simp [changeNumber, axisOccupation_at]
  · simp [changeNumber, Function.update_of_ne hj, axisOccupation, Pi.single_eq_of_ne hj]

private theorem placed_diff (v w : x.H.E) (z : E.internal.E) (y : E.frame.body.E) :
    ‖placed E v z y - placed E w z y‖ = ‖v - w‖ * (‖z‖ * ‖y‖) := by
  let M := (pairWith E.kit.split (E.extras.pair z y))
  change ‖E.placed (M v) - E.placed (M w)‖ = _
  rw [← E.placed.map_sub, LinearIsometryEquiv.norm_map, ← M.map_sub]
  change ‖E.kit.split.pair (v - w) (E.extras.pair z y)‖ = _
  rw [pairNorm, pairNorm]

private theorem pulse_applied_norm_le (g : Pulse E.kit.H) (q : ℝ) (v : E.kit.H.E) :
    ‖g.applied q v‖ ≤ ‖v‖ := by
  have h := boundedNorm (g.Z q) (forwardBB 1 1) zero_le_one fun e => (forwardNorm 1 1 e).le
  calc
    _ ≤ ‖g.applied q‖ * ‖v‖ := (g.applied q).le_opNorm v
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right h (norm_nonneg v)
    _ = _ := one_mul _

private theorem flightColumnError (g : Pulse E.kit.H) (q : ℝ)
    (v v' w' w : x.H.E) (z z' : E.internal.E) (y : E.frame.body.E)
    (hact : g.applied q (placed E v' z y) = placed E w' z' y) :
    ‖g.applied q (placed E v z y) - placed E w z' y‖ ≤
      (‖v - v'‖ * ‖z‖ + ‖w' - w‖ * ‖z'‖) * ‖y‖ := by
  calc
    _ ≤ ‖g.applied q (placed E v z y) - g.applied q (placed E v' z y)‖ +
        ‖placed E w' z' y - placed E w z' y‖ := by
      rw [← hact]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖placed E v z y - placed E v' z y‖ + ‖placed E w' z' y - placed E w z' y‖ := by
      rw [← (g.applied q).map_sub]
      gcongr
      exact pulse_applied_norm_le g q _
    _ = _ := by rw [placed_diff, placed_diff]; ring

/-- The exact launch law transports the ordinary vacuum and the ordinary
outgoing mode with only the two field-column errors. Other rails and the
frame vector are unchanged. -/
theorem sends_ordinary_error (A : Opening x H L u q 1 δ) (Z : PortBank T)
    (g : Pulse E.kit.H) (hAct : sends A Z g)
    (a b : Bool) (r : PortOccupations t) (z : Z.spectators.E) (y : E.frame.body.E)
    (v₀ : A.frame.rem.E) (w : x.H.E)
    (hguard : r u (Fin.last (relays d R)) ≤ guard d R) :
    let j := Fin.last (relays d R)
    let n := r u j
    ‖g.applied q (placed E x.o (Z.sector a b r z) y) -
      placed E w (Z.sector a b (r.write u j 0) z) y‖ ≤
    (‖x.o - A.frame.V 0 v₀‖ + ‖A.frame.V (axisOccupation A.active n) v₀ - w‖) * ‖z‖ * ‖y‖ := by
  dsimp only
  let j := Fin.last (relays d R)
  let n := r u j
  have hOn : (∑ i : ↥d.list × Fin A.n, (0 : (↥d.list × Fin A.n) → ℕ) i) + n ≤ guard d R := by
    simpa only [Pi.zero_apply, Finset.sum_const_zero, zero_add] using hguard
  have hOccupation : changeNumber (0 : (↥d.list × Fin A.n) → ℕ) A.active n =
      axisOccupation A.active n := by
    rw [← axisOccupation_change A.active 0 n]
    simp [axisOccupation]
  have h := hAct a b r z y 0 v₀
  dsimp only at h
  rw [ite_eq_left hOn, hOccupation, Pi.zero_apply] at h
  change g.applied q (placed E (A.frame.V 0 v₀) (Z.sector a b r z) y) =
    placed E (A.frame.V (axisOccupation A.active n) v₀) (Z.sector a b (r.write u j 0) z) y at h
  simpa only [LinearIsometry.norm_map, add_mul] using
    flightColumnError g q x.o (A.frame.V 0 v₀) (A.frame.V (axisOccupation A.active n) v₀) w
      (Z.sector a b r z) (Z.sector a b (r.write u j 0) z) y h

/-- The receive estimate acts on the same counter and guide columns as
`receives`. The guard keeps the full guide spectator number `j`. -/
theorem receives_ordinary_error (A : Opening x H L u q 4 δ) {Z : PortBank T}
    {U : Lines Y D} {counter : Spectrum U.other} {digit : ℕ → U.other.E}
    (J : Registers Z U counter digit) {guide : ℕ → U.guides.E} (G : Guide U u q guide)
    (g : Pulse E.kit.H) (hAct : receives A J G g)
    (a b : Bool) (r : PortOccupations t) (z : J.rest.E) (y : E.frame.body.E)
    (v₀ : A.frame.rem.E) (l k : ℕ) (m : Fin (s₀+1)) (h : G.rem.E) (j : ℕ)
    (hj : G.remainder j h = h) (v w : x.H.E) :
    let s := receiveAll (t.freq u) s₀ (guard d R) j l k m.val
    let put := fun e k p => placed E e (Z.sector a b r (J.slots.V p (J.split.pair (G.V k h) z))) y
    ∃ p : Fin (s₀+1), p.val = s.2.2 ∧
      ‖g.applied q (put v k m) - put w s.2.1 p‖ ≤
        (‖v - A.frame.V (axisOccupation A.active l) v₀‖ +
          ‖A.frame.V (axisOccupation A.active s.1) v₀ - w‖) * (‖h‖ * ‖z‖) * ‖y‖ := by
  have hzero : ∑ i ∈ Finset.univ.erase A.active, axisOccupation A.active l i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hne : i ≠ A.active := Finset.ne_of_mem_erase hi
    exact axisOccupation_off hne l
  obtain ⟨p, hp, he⟩ := hAct a b r z y (axisOccupation A.active l) v₀ k m h j hj
  simp only [hzero, add_zero, axisOccupation_at, axisOccupation_change] at hp he
  dsimp only
  refine ⟨p, hp, ?_⟩
  let s := receiveAll (t.freq u) s₀ (guard d R) j l k m.val
  let z' k p := Z.sector a b r (J.slots.V p (J.split.pair (G.V k h) z))
  have hn (k : ℕ) (p : Fin (s₀+1)) : ‖z' k p‖ = ‖h‖ * ‖z‖ := by
    simp only [z', LinearIsometry.norm_map, pairNorm]
  convert flightColumnError g q v (A.frame.V (axisOccupation A.active l) v₀)
    (A.frame.V (axisOccupation A.active s.1) v₀) w (z' k m) (z' s.2.1 p) y he using 1
  rw [hn, hn, add_mul]

end QG.Scalar.Records
