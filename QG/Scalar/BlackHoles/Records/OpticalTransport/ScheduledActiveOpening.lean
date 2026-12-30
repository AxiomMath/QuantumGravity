import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightActiveOpening
import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightOccupationError

/-! The occupied-column estimates on the literal scheduled openers. -/

noncomputable section
open Filter Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Recognition Witness
open QG.Canonical.AppliedControls QG.Canonical.BH.Driven QG.Canonical.RelayBank
open private axisOccupation_at axisOccupation_off axisOccupation_change flightColumnError from
  QG.Scalar.BlackHoles.Records.OpticalTransport.FlightOccupationError

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {E : Base x d R} {T : Ports E t}
variable {L : Route t} {H : Harmonics} {δ : ℝ} {P : Tape} {D : Receiver t L P} {Y : Engine E}
variable {Z : PortBank T} {U : Lines Y D} {counter : Spectrum U.other}
variable {digit : ℕ → U.other.E} {guide : t.Port → ℝ → ℕ → U.guides.E}
variable {J : Registers Z U counter digit}

/-- The number-graph and radial costs for one occupied physical column. -/
def TransportedOpeningColumns.cost {u : t.Port} {q y : ℝ}
    {A : Opening x H L u q y δ} {f : Wave} {ε : ℝ}
    (W : TransportedOpeningColumns A f ε) (n : ℕ) : ℝ :=
  δ * (Real.sqrt ((1 + (n : ℝ)) ^ 3) * ‖W.remainder‖) + (n : ℝ) * ε

private theorem axisOccupation_sum {ι : Type} [Fintype ι] (i : ι) (n : ℕ) :
    (∑ j, axisOccupation i n j) = n := by
  rw [Finset.sum_eq_single i]
  · exact axisOccupation_at i n
  · exact fun _ _ h => axisOccupation_off h n
  · simp

/-- Both scheduled pulse fields use the same uniform occupied comparison
with the normalized slit-cut transport. -/
theorem eventually_scheduledFlight_activeOpening_columns (d : Mesh) (U₀ : Refinement)
    (B M : ℝ) :
    ∃ C ≥ 0, ∀ᶠ R : ℝ in atTop,
      ∀ {F : Barrier} {s₀ : ℕ} (t : Schedule F d R s₀)
        (hR : 0 < R) (hgap : gap d R ≤ bandwidth R)
        (optics : Optics (drivenAperture d hR hgap)), massLevel d R s₀ ≤ B * R →
        let L := drivenRoute t U₀ hR optics
        ∀ {c : Constants} {x : Realized c} {E : Base x d R} {T : Ports E t}
          {Y : Engine E} {P : Tape} {D : Receiver t L P} {Z : PortBank T}
          {U : Lines Y D} {counter : Spectrum U.other} {digit : ℕ → U.other.E}
          {J : Registers Z U counter digit} {H : Harmonics} {δ : ℝ}
          {guide : t.Port → ℝ → ℕ → U.guides.E} (A : ScheduledFlightOpenings L J H δ guide)
          (u : t.Port) (q : ℝ),
          let f := normalizedCutTransport L hR (L.m q) (packet_positiveBand L hR u q)
          (∀ hq : q ∈ Icc (relayLaunchFirst t u) (portTime t u),
            Nonempty (TransportedOpeningColumns (A.launch u q hq) f (C * R ^ (-M)))) ∧
          (∀ hq : q ∈ Icc (relayReadFirst L u) (L.recv u),
            Nonempty (TransportedOpeningColumns (A.read u q hq) f (C * R ^ (-M)))) := by
  obtain ⟨C, hC, h⟩ := eventually_drivenFlight_activeOpening_columns d U₀ B M
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with R h
  intro F s₀ t hR hgap optics hmass
  dsimp only
  intro c x E T Y P D Z U counter digit J H δ guide A u q
  exact ⟨fun hq => h t hR hgap optics hmass u q 1 (Or.inl ⟨rfl, hq⟩) (A.launch u q hq),
    fun hq => h t hR hgap optics hmass u q 4 (Or.inr ⟨rfl, hq⟩) (A.read u q hq)⟩

/-- Actual launch swaps a pure active field occupation with the final
stock slot throughout the scheduled pulse. The two comparison columns
are built with one installed opening remainder. -/
theorem scheduledLaunchPulse_occupied_error (A : ScheduledFlightOpenings L J H δ guide)
    (pose : Frame E) (hR : 0 < R) (u : t.Port) (q : ℝ)
    (hq : q ∈ Icc (relayLaunchFirst t u) (portTime t u))
    {f : Wave} {ε : ℝ} (W : TransportedOpeningColumns (A.launch u q hq) f ε)
    (a b : Bool) (r : PortOccupations t) (z : Z.spectators.E) (y : E.frame.body.E)
    (l : ℕ) (hguard : l + r u (Fin.last (relays d R)) ≤ guard d R) :
    let j := Fin.last (relays d R)
    let k := r u j
    ∃ v w, nWave x H (t.lineAt u) f l v ∧ nWave x H (t.lineAt u) f k w ∧
      ‖(scheduledLaunchPulse A pose hR u).applied q (placed E v (Z.sector a b r z) y) -
        placed E w (Z.sector a b (r.write u j l) z) y‖ ≤
        (W.cost l + W.cost k) * ‖z‖ * ‖y‖ := by
  dsimp only
  let O := A.launch u q hq
  let j := Fin.last (relays d R)
  let k := r u j
  obtain ⟨v, hv, hc⟩ := W.columnError l
  obtain ⟨w, hw, hd⟩ := W.columnError k
  have h := scheduledLaunchPulse_action A pose hR u q hq a b r z y
    (axisOccupation O.active l) W.remainder
  dsimp only at h
  rw [axisOccupation_sum, ite_eq_left hguard, axisOccupation_change, axisOccupation_at] at h
  refine ⟨v, w, hv, hw, ?_⟩
  have hstep := flightColumnError (scheduledLaunchPulse A pose hR u) q v
    (O.frame.V (axisOccupation O.active l) W.remainder)
    (O.frame.V (axisOccupation O.active k) W.remainder) w
    (Z.sector a b r z) (Z.sector a b (r.write u j l) z) y h
  rw [LinearIsometry.norm_map, LinearIsometry.norm_map, ← add_mul,
    norm_sub_rev v] at hstep
  exact hstep.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add hc hd) (norm_nonneg z)) (norm_nonneg y))

/-- The bare physical launch from `x.o` has the separate cost of aligning
that input with the installed zero column. The outgoing comparison uses
the original transported wave supplied by the column estimate. -/
theorem scheduledLaunchPulse_vacuum_error (A : ScheduledFlightOpenings L J H δ guide)
    (pose : Frame E) (hR : 0 < R) (u : t.Port) (q : ℝ)
    (hq : q ∈ Icc (relayLaunchFirst t u) (portTime t u))
    {f : Wave} {ε : ℝ} (W : TransportedOpeningColumns (A.launch u q hq) f ε)
    (a b : Bool) (r : PortOccupations t) (z : Z.spectators.E) (y : E.frame.body.E)
    (hguard : r u (Fin.last (relays d R)) ≤ guard d R) :
    let j := Fin.last (relays d R)
    let k := r u j
    ∃ w, nWave x H (t.lineAt u) f k w ∧
      ‖(scheduledLaunchPulse A pose hR u).applied q (placed E x.o (Z.sector a b r z) y) -
        placed E w (Z.sector a b (r.write u j 0) z) y‖ ≤
        (‖x.o - (A.launch u q hq).frame.V 0 W.remainder‖ + W.cost k) * ‖z‖ * ‖y‖ := by
  dsimp only
  obtain ⟨w, hw, hc⟩ := W.columnError (r u (Fin.last (relays d R)))
  refine ⟨w, hw, ?_⟩
  have he := sends_ordinary_error (A.launch u q hq) Z (scheduledLaunchPulse A pose hR u)
    (scheduledLaunchPulse_action A pose hR u q hq) a b r z y W.remainder w hguard
  dsimp only at he
  exact he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl hc) (norm_nonneg z)) (norm_nonneg y))

/-- Actual read applies the guard and finite cap to the pure active
occupations and to the resolved guide remainder. Both field columns
use the same opening remainder and both guide columns use the same
guide remainder. -/
theorem scheduledReadPulse_occupied_error (A : ScheduledFlightOpenings L J H δ guide)
    (pose : Frame E) (hR : 0 < R) (hm : ∀ q, 0 ≤ L.m q) (u : t.Port) (q : ℝ)
    (hq : q ∈ Icc (relayReadFirst L u) (L.recv u))
    {f : Wave} {ε : ℝ} (W : TransportedOpeningColumns (A.read u q hq) f ε)
    (a b : Bool) (r : PortOccupations t) (z : J.rest.E) (y : E.frame.body.E)
    (l k : ℕ) (m : Fin (s₀+1)) (h : (A.activeGuide u q hq).rem.E) (j : ℕ)
    (hj : (A.activeGuide u q hq).remainder j h = h) :
    let G := A.activeGuide u q hq
    let s := receiveAll (t.freq u) s₀ (guard d R) j l k m.val
    let put := fun v n p => placed E v (Z.sector a b r (J.slots.V p (J.split.pair (G.V n h) z))) y
    ∃ p : Fin (s₀+1), p.val = s.2.2 ∧
      ∃ v w, nWave x H (t.lineAt u) f l v ∧ nWave x H (t.lineAt u) f s.1 w ∧
        ‖(scheduledReadPulse A pose hR hm u).applied q (put v k m) - put w s.2.1 p‖ ≤
          (W.cost l + W.cost s.1) * (‖h‖ * ‖z‖) * ‖y‖ := by
  dsimp only
  let G := A.activeGuide u q hq
  let s := receiveAll (t.freq u) s₀ (guard d R) j l k m.val
  obtain ⟨v, hv, hc⟩ := W.columnError l
  obtain ⟨w, hw, hd⟩ := W.columnError s.1
  obtain ⟨p, hp, he⟩ := receives_ordinary_error (A.read u q hq) J G
    (scheduledReadPulse A pose hR hm u) (scheduledReadPulse_action A pose hR hm u q hq)
    a b r z y W.remainder l k m h j hj v w
  refine ⟨p, hp, v, w, hv, hw, ?_⟩
  dsimp only at he
  rw [norm_sub_rev v] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add hc hd) (mul_nonneg (norm_nonneg h) (norm_nonneg z)))
      (norm_nonneg y))

end QG.Scalar.Records
