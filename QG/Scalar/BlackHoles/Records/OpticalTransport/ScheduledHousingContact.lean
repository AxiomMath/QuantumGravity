import QG.Scalar.BlackHoles.Records.Outgoing.HousingOpeningColumns
import QG.Scalar.BlackHoles.Records.OpticalTransport.ScheduledActiveOpening

/-! Approximate transport of reached housed contact rows on the literal
launch and read calendars. -/

noncomputable section
open Filter Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Recognition Witness
open QG.Canonical.AppliedControls QG.Canonical.BH.Driven QG.Canonical.CompactModes QG.Canonical.RelayBank
open private axisOccupation_at axisOccupation_change flightColumnError from
  QG.Scalar.BlackHoles.Records.OpticalTransport.FlightOccupationError
open private axisOccupation_sum from QG.Scalar.BlackHoles.Records.OpticalTransport.ScheduledActiveOpening

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
  {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t} {H : Harmonics}
  {u v : t.Port} {q δ : ℝ}
  {f : Factors x} {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
  {C : ℝ} {G : Housing M d R s₀ C δ}
  {E : Base x d R} {T : Ports E t} {P : Tape} {D₀ : Receiver t L P} {Y : Engine E}
  {Z : PortBank T} {U : Lines Y D₀} {counter : Spectrum U.other}
  {digit : ℕ → U.other.E} {guide : t.Port → ℝ → ℕ → U.guides.E}
  {J : Registers Z U counter digit}

private theorem contactLaunchTarget_axis (O : Opening x H L v q 1 δ)
    (number : PortOccupations t) {n : ℕ} (hn : n ≤ 2 * guard d R) :
    let out := contactLaunchTarget O number (axisOccupation O.active n)
    let m := out.1 O.active
    out.1 = axisOccupation O.active m ∧ m ≤ 2 * guard d R := by
  dsimp only [contactLaunchTarget]
  split_ifs with h
  · rw [axisOccupation_change]
    dsimp only
    rw [axisOccupation_at]
    rw [axisOccupation_sum] at h
    exact ⟨rfl, by omega⟩
  · dsimp only
    rw [axisOccupation_at]
    exact ⟨rfl, hn⟩

private theorem contactReadTarget_axis (O : Opening x H L v q 4 δ)
    {n : ℕ} (hn : n ≤ 2 * guard d R) (guideCount : ℕ) (m : Fin (s₀ + 1)) (tail : ℕ) :
    let out := contactReadTarget O (axisOccupation O.active n) guideCount m tail
    let r := out.1 O.active
    out.1 = axisOccupation O.active r ∧ r ≤ 2 * guard d R := by
  dsimp only [contactReadTarget]
  rw [axisOccupation_change, axisOccupation_at, axisOccupation_at]
  refine ⟨rfl, ?_⟩
  unfold receiveAll
  split_ifs with h
  · dsimp only [receive]
    split_ifs <;> dsimp only <;> omega
  · exact hn

/-- The actual earlier launch approximately transports every reached
housing row into the literal target stock configuration with one common
outgoing soft state. The incoming state may be the housing vacuum or an
identified occupied column of the same transported wave. -/
theorem scheduledLaunchPulse_housingContact_error (A : ScheduledFlightOpenings L J H δ guide)
    (pose : Frame E) (hR : 0 < R) (v : t.Port) (q : ℝ)
    (hq : q ∈ Icc (relayLaunchFirst t v) (portTime t v))
    {ε : ℝ} (W : TransportedOpeningColumns (A.launch v q hq)
      (normalizedCutTransport L hR (L.m q) (packet_positiveBand L hR v q)) ε)
    (S : HousingTensor G) (u : t.Port) (hvu : v ≠ u)
    {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a)
    (number : PortOccupations t) (rest : Z.spectators.E) (rotor : E.frame.body.E)
    (soft : S.modes.E) (n : ℕ) (hn : n ≤ 2 * guard d R)
    (hsoft : nWave x H (t.lineAt v)
      (normalizedCutTransport L hR (L.m q) (packet_positiveBand L hR v q)) n (x.J (S.softIso soft)))
    (K K' : ContactBlockIndex u a label → ℝ) :
    let O := A.launch v q hq
    let occ := axisOccupation O.active n
    let out := contactLaunchTarget O number occ
    let m := out.1 O.active
    (∀ k, numberGraph x (housingContactOpeningOrdinary O hR W S u ha hl n k) (K k)) →
    (∀ k, numberGraph x (housingContactOpeningOrdinary O hR W S u ha hl m k) (K' k)) →
    ∃ soft' : S.modes.E,
      nWave x H (t.lineAt v) (normalizedCutTransport L hR (L.m q) (packet_positiveBand L hR v q))
        m (x.J (S.softIso soft')) ∧ (m = n → soft' = soft) ∧
      ∀ k, ‖(scheduledLaunchPulse A pose hR v).applied q
          (contactBlockColumn u ha hl number soft rest rotor k).vector -
        (contactBlockColumn u ha hl out.2 soft' rest rotor k).vector‖ ≤
        ((δ * K k + (n : ℝ) * ε) + (δ * K' k + (m : ℝ) * ε)) * ‖rest‖ * ‖rotor‖ := by
  dsimp only
  intro hK hK'
  let O := A.launch v q hq
  let occ := axisOccupation O.active n
  let out := contactLaunchTarget O number occ
  let m := out.1 O.active
  obtain ⟨hm, hcap⟩ := contactLaunchTarget_axis O number hn
  obtain ⟨soft', hsoft'⟩ := housingSoft_nWave_exists S W.comparisonUnit.1
    (Filter.Eventually.of_forall (normalizedCutTransport_housing_frequency (H := H) L hR
      (L.m q) (packet_positiveBand L hR v q) (t.lineAt v))) hcap
  refine ⟨soft', hsoft', fun he => housingSoft_nWave_unique S (he ▸ hsoft') hsoft, fun k => ?_⟩
  let r := contactRowLevel u ha hl k
  let rem := housingOpeningRemainder O (housingContactHigh S u ha hl k)
  let put := fun a n => placed E (O.frame.V a rem) (Z.sector true (loanUp d R (some r)) n rest) rotor
  have hact := scheduledLaunchPulse_action A pose hR v q hq true (loanUp d R (some r))
    (number.write u 0 k.val) rest rotor occ rem
  have he : (scheduledLaunchPulse A pose hR v).applied q (put occ (number.write u 0 k.val)) =
      put (contactLaunchTarget O (number.write u 0 k.val) occ).1
        (contactLaunchTarget O (number.write u 0 k.val) occ).2 := by
    dsimp only [contactLaunchTarget]
    exact hact.trans (by split_ifs <;> rfl)
  rw [contactLaunchTarget_write O hvu] at he
  change _ = put out.1 (out.2.write u 0 k.val) at he
  rw [show out.1 = axisOccupation O.active m from hm] at he
  have hi := housingContactOpening_error O hR W S u ha hl soft n hsoft k (K k) (hK k)
  have ho := housingContactOpening_error O hR W S u ha hl soft' m hsoft' k (K' k) (hK' k)
  have h := flightColumnError (scheduledLaunchPulse A pose hR v) q
    (contactBlockField S u ha hl soft k) (O.frame.V occ rem)
    (O.frame.V (axisOccupation O.active m) rem) (contactBlockField S u ha hl soft' k)
    (Z.sector true (loanUp d R (some r)) (number.write u 0 k.val) rest)
    (Z.sector true (loanUp d R (some r)) (out.2.write u 0 k.val) rest) rotor he
  rw [LinearIsometry.norm_map, LinearIsometry.norm_map, ← add_mul, norm_sub_rev
    (contactBlockField S u ha hl soft k)] at h
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (add_le_add hi ho) (norm_nonneg rest)) (norm_nonneg rotor))

/-- The actual earlier read approximately transports the same housing rows
with one outgoing soft state. The guide remainder, stock, registered
spectator and rotor are fixed and the digit is the capped receive output. -/
theorem scheduledReadPulse_housingContact_error (A : ScheduledFlightOpenings L J H δ guide)
    (pose : Frame E) (hR : 0 < R) (hmean : ∀ q, 0 ≤ L.m q) (v : t.Port) (q : ℝ)
    (hq : q ∈ Icc (relayReadFirst L v) (L.recv v))
    {ε : ℝ} (W : TransportedOpeningColumns (A.read v q hq)
      (normalizedCutTransport L hR (L.m q) (packet_positiveBand L hR v q)) ε)
    (S : HousingTensor G) (u : t.Port)
    {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a)
    (number : PortOccupations t) (guideCount : ℕ) (digitIn : Fin (s₀ + 1)) (tail : ℕ)
    (h : (A.activeGuide v q hq).rem.E) (hh : (A.activeGuide v q hq).remainder tail h = h)
    (z : J.rest.E) (rotor : E.frame.body.E)
    (soft : S.modes.E) (n : ℕ) (hn : n ≤ 2 * guard d R)
    (hsoft : nWave x H (t.lineAt v)
      (normalizedCutTransport L hR (L.m q) (packet_positiveBand L hR v q)) n (x.J (S.softIso soft)))
    (K K' : ContactBlockIndex u a label → ℝ) :
    let O := A.read v q hq
    let B := A.activeGuide v q hq
    let occ := axisOccupation O.active n
    let out := contactReadTarget O occ guideCount digitIn tail
    let m := out.1 O.active
    let rest := J.slots.V digitIn (J.split.pair (B.V guideCount h) z)
    let rest' := J.slots.V out.2.2 (J.split.pair (B.V out.2.1 h) z)
    (∀ k, numberGraph x (housingContactOpeningOrdinary O hR W S u ha hl n k) (K k)) →
    (∀ k, numberGraph x (housingContactOpeningOrdinary O hR W S u ha hl m k) (K' k)) →
    ∃ soft' : S.modes.E,
      nWave x H (t.lineAt v) (normalizedCutTransport L hR (L.m q) (packet_positiveBand L hR v q))
        m (x.J (S.softIso soft')) ∧ (m = n → soft' = soft) ∧
      ∀ k, ‖(scheduledReadPulse A pose hR hmean v).applied q
          (contactBlockColumn u ha hl number soft rest rotor k).vector -
        (contactBlockColumn u ha hl number soft' rest' rotor k).vector‖ ≤
        ((δ * K k + (n : ℝ) * ε) + (δ * K' k + (m : ℝ) * ε)) * (‖h‖ * ‖z‖) * ‖rotor‖ := by
  dsimp only
  intro hK hK'
  let O := A.read v q hq
  let B := A.activeGuide v q hq
  let occ := axisOccupation O.active n
  let out := contactReadTarget O occ guideCount digitIn tail
  let m := out.1 O.active
  let rest := J.slots.V digitIn (J.split.pair (B.V guideCount h) z)
  let rest' := J.slots.V out.2.2 (J.split.pair (B.V out.2.1 h) z)
  obtain ⟨hm, hcap⟩ := contactReadTarget_axis O hn guideCount digitIn tail
  obtain ⟨soft', hsoft'⟩ := housingSoft_nWave_exists S W.comparisonUnit.1
    (Filter.Eventually.of_forall (normalizedCutTransport_housing_frequency (H := H) L hR
      (L.m q) (packet_positiveBand L hR v q) (t.lineAt v))) hcap
  refine ⟨soft', hsoft', fun he => housingSoft_nWave_unique S (he ▸ hsoft') hsoft, fun k => ?_⟩
  let r := contactRowLevel u ha hl k
  let rem := housingOpeningRemainder O (housingContactHigh S u ha hl k)
  let int := Z.sector true (loanUp d R (some r)) (number.write u 0 k.val)
  obtain ⟨digitOut, hdigit, hact⟩ := scheduledReadPulse_action A pose hR hmean v q hq
    true (loanUp d R (some r)) (number.write u 0 k.val) z rotor occ rem guideCount digitIn h tail hh
  have hd : digitOut = out.2.2 := Fin.ext hdigit
  subst digitOut
  have he : (scheduledReadPulse A pose hR hmean v).applied q
      (placed E (O.frame.V occ rem) (int rest) rotor) =
      placed E (O.frame.V out.1 rem) (int rest') rotor := hact
  rw [show out.1 = axisOccupation O.active m from hm] at he
  have hi := housingContactOpening_error O hR W S u ha hl soft n hsoft k (K k) (hK k)
  have ho := housingContactOpening_error O hR W S u ha hl soft' m hsoft' k (K' k) (hK' k)
  have hstep := flightColumnError (scheduledReadPulse A pose hR hmean v) q
    (contactBlockField S u ha hl soft k) (O.frame.V occ rem)
    (O.frame.V (axisOccupation O.active m) rem) (contactBlockField S u ha hl soft' k)
    (int rest) (int rest') rotor he
  have hr : ‖int rest‖ = ‖h‖ * ‖z‖ := by simp only [int, rest, LinearIsometry.norm_map, pairNorm]
  have hr' : ‖int rest'‖ = ‖h‖ * ‖z‖ := by simp only [int, rest', LinearIsometry.norm_map, pairNorm]
  rw [hr, hr', ← add_mul, norm_sub_rev (contactBlockField S u ha hl soft k)] at hstep
  exact hstep.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (add_le_add hi ho) (mul_nonneg (norm_nonneg h) (norm_nonneg z))) (norm_nonneg rotor))

end QG.Scalar.Records
