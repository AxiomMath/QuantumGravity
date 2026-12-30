import QG.Scalar.BlackHoles.Records.OpticalTransport.CompactFlightGates
import QG.Scalar.BlackHoles.Records.OpticalTransport.ArmedOpticalLocality

/-! Positive launch and receive pulses on the closed windows of the relay calendar. -/

noncomputable section
open Set Filter
open scoped Classical InnerProductSpace Topology
namespace QG.Scalar.Records
open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Recognition Witness
open QG.Canonical.AppliedControls QG.Canonical.BH.Driven QG.Canonical.RelayBank

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {E : Base x d R} {T : Ports E t}
variable {L : Route t} {H : Harmonics} {δ : ℝ} {P : Tape} {D : Receiver t L P} {Y : Engine E}

/-- Use the specified gate at the two endpoints as well as the interior.
Outside the window the reference action is the identity. -/
def flightWindowGate {a b : ℝ}
    (U : ∀ q ∈ Icc a b, Unitary E.unsituated E.unsituated) (q : ℝ) :
    Unitary E.unsituated E.unsituated :=
  if h : q ∈ Icc a b then U q h else LinearIsometryEquiv.refl ℂ _

private theorem flightWindowGate_involutive {a b : ℝ}
    (U : ∀ q ∈ Icc a b, Unitary E.unsituated E.unsituated)
    (hU : ∀ q h, Function.Involutive (U q h)) (q : ℝ) :
    Function.Involutive (flightWindowGate U q) := by
  by_cases hq : q ∈ Icc a b
  · rw [flightWindowGate, dite_eq_left hq]
    exact hU q hq
  · rw [flightWindowGate, dite_eq_right hq]
    intro v
    rfl

/-- The placed spectral logarithm of the two-cycle at each schedule date,
weighted by the existing smooth normalized envelope. -/
def flightWindowPulse (pose : Frame E) {a b : ℝ} (hab : a < b)
    (U : ∀ q ∈ Icc a b, Unitary E.unsituated E.unsituated) : Pulse E.kit.H where
  first := a
  last := b
  inside := hab
  shape := contactEnvelope hab
  envelope := contactEnvelope_smoothDensity hab
  Z q := (positivePulse (placeFlightGate pose (flightWindowGate U q)) hab
    (contactEnvelope hab) (contactEnvelope_smoothDensity hab)).Z q
  branch q := (positivePulse (placeFlightGate pose (flightWindowGate U q)) hab
    (contactEnvelope hab) (contactEnvelope_smoothDensity hab)).branch q

theorem flightWindowPulse_applied (pose : Frame E) {a b : ℝ} (hab : a < b)
    (U : ∀ q ∈ Icc a b, Unitary E.unsituated E.unsituated) (q : ℝ) :
    (flightWindowPulse pose hab U).applied q = unitaryOp (placeFlightGate pose (flightWindowGate U q)) :=
  positiveUnitaryLog_applied _

theorem flightWindowPulse_positiveSwap (pose : Frame E) {a b : ℝ} (hab : a < b)
    (U : ∀ q ∈ Icc a b, Unitary E.unsituated E.unsituated)
    (hU : ∀ q h, Function.Involutive (U q h)) : positiveSwap (flightWindowPulse pose hab U) := by
  intro q
  let V := placeFlightGate pose (flightWindowGate U q)
  let S := positiveUnitaryLog V
  have hV : Function.Involutive V := placeFlightGate_involutive pose _ (flightWindowGate_involutive U hU q)
  have hlog : logValue S = (Real.pi / 2) • (1 - unitaryOp V) := by
    ext v
    have h := installed_log_of_two_cycle S (positiveUnitaryLog_branch V) v (by
      rw [positiveUnitaryLog_applied]
      exact hV v)
    rw [positiveUnitaryLog_applied] at h
    rw [show (Real.pi / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl] at h
    simpa only [smul_apply, sub_apply, one_apply_eq_self, Complex.coe_smul] using h
  rw [flightWindowPulse_applied]
  change contactEnvelope hab q • logValue S =
    (Real.pi / 2 * contactEnvelope hab q) • (1 - unitaryOp V)
  rw [hlog, smul_smul, mul_comm (contactEnvelope hab q)]

open private frame_attach_eq_tensorPull from QG.Scalar.BlackHoles.Records.OpticalTransport.ArmedOpticalLocality

private theorem attach_flightGate (pose : Frame E) (U : Unitary E.unsituated E.unsituated) :
    pose.attach (unitaryOp U) = unitaryOp (placeFlightGate pose U) := by
  let J := transportSplit pose.tensor E.placed.symm
  apply onTotal (pairTotal J)
  rintro ⟨v,y⟩
  change pose.attach (unitaryOp U) (E.placed (pose.tensor.pair v y)) =
    placeFlightGate pose U (E.placed (pose.tensor.pair v y))
  rw [pose.attach_simple]
  simp only [placeFlightGate, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply,
    QG.Scalar.Integration.splitUnitary_pair]
  rfl

private theorem attach_flightGenerator (pose : Frame E) (U : Unitary E.unsituated E.unsituated) (r : ℝ) :
    pose.attach (r • (1 - unitaryOp U)) = r • (1 - unitaryOp (placeFlightGate pose U)) := by
  let J := transportSplit pose.tensor E.placed.symm
  rw [frame_attach_eq_tensorPull]
  change (J.left.pull.restrictScalars ℝ) (r • (1 - unitaryOp U)) = _
  rw [map_smul]
  change r • J.left.pull (1 - unitaryOp U) = _
  rw [map_sub, J.left.total, ← frame_attach_eq_tensorPull, attach_flightGate]

theorem flightWindowPulse_compact (pose : Frame E) {a b : ℝ} (hab : a < b)
    (U : ∀ q ∈ Icc a b, Unitary E.unsituated E.unsituated)
    (hU : ∀ q h, Function.Involutive (U q h)) (region : Algebra x.H)
    (hlocal : ∀ q h, 1 - unitaryOp (U q h) ∈ generated
      (E.localFrame.left.pull '' region ∪ Set.range E.localFrame.right.pull)) :
    pose.compact region (flightWindowPulse pose hab U).op := by
  refine ⟨fun q => (Real.pi / 2 * contactEnvelope hab q) • (1 - unitaryOp (flightWindowGate U q)), ?_⟩
  intro q
  constructor
  · rw [flightWindowPulse_positiveSwap pose hab U hU, flightWindowPulse_applied, attach_flightGenerator]
    rfl
  · intro B hB
    apply Commute.smul_left
    by_cases hq : q ∈ Icc a b
    · rw [flightWindowGate, dite_eq_left hq]
      exact hlocal q hq B hB
    · rw [flightWindowGate, dite_eq_right hq]
      have hid : unitaryOp (LinearIsometryEquiv.refl ℂ E.unsituated.E) = 1 := rfl
      rw [hid, sub_self]
      exact Commute.zero_left B

/-- Norm continuity of the placed axes on the scheduled interval suffices
for global norm continuity of the switched pulse, since the smooth density
has support strictly inside that interval. -/
theorem flightWindowPulse_continuous (pose : Frame E) {a b : ℝ} (hab : a < b)
    (U : ∀ q ∈ Icc a b, Unitary E.unsituated E.unsituated)
    (hU : ∀ q h, Function.Involutive (U q h))
    (hcont : ContinuousOn (fun q => unitaryOp (placeFlightGate pose (flightWindowGate U q))) (Icc a b)) :
    Continuous (flightWindowPulse pose hab U).op := by
  let g := flightWindowPulse pose hab U
  have hf : g.op = fun q => (Real.pi / 2 * g.shape q) •
      (1 - unitaryOp (placeFlightGate pose (flightWindowGate U q))) := by
    funext q
    rw [flightWindowPulse_positiveSwap pose hab U hU, flightWindowPulse_applied]
  rw [show (flightWindowPulse pose hab U).op = g.op from rfl, hf]
  have hshape := (g.envelope.1 0).continuous
  have hinside : ContinuousOn (fun q => (Real.pi / 2 * g.shape q) •
      (1 - unitaryOp (placeFlightGate pose (flightWindowGate U q)))) (Icc a b) :=
    (continuous_const.mul hshape).continuousOn.smul (continuousOn_const.sub hcont)
  rw [continuous_iff_continuousAt]
  intro q
  by_cases hq : q ∈ Ioo a b
  · exact (hinside q (Ioo_subset_Icc_self hq)).continuousAt
      (Filter.mem_of_superset (Ioo_mem_nhds hq.1 hq.2) Ioo_subset_Icc_self)
  · have hn : q ∉ tsupport g.shape := fun hs => hq (g.envelope.2.2.2 hs)
    have hev : ∀ᶠ y in 𝓝 q, y ∉ tsupport g.shape :=
      (isClosed_closure : IsClosed (tsupport g.shape)).isOpen_compl.mem_nhds hn
    have hzero : ContinuousAt (fun _ : ℝ => (0 : Op E.kit.H)) q := continuousAt_const
    refine hzero.congr (hev.mono fun y hy => ?_)
    change 0 = (Real.pi / 2 * g.shape y) • (1 - unitaryOp (placeFlightGate pose (flightWindowGate U y)))
    rw [image_eq_zero_of_notMem_tsupport hy, mul_zero, zero_smul]

variable (L) in
/-- The moving openings are furnished on the calendar windows with a single
compact conjugation per aperture. This is the optical hardware input. -/
structure ScheduledFlightOpenings {Z : PortBank T} {U : Lines Y D} {counter : Spectrum U.other}
    {digit : ℕ → U.other.E} (J : Registers Z U counter digit) (H : Harmonics) (δ : ℝ)
    (guide : t.Port → ℝ → ℕ → U.guides.E) where
  sender : QG.Canonical.CompactModes.Control x δ
  receiver : QG.Canonical.CompactModes.Control x δ
  launch : ∀ u q, q ∈ Icc (relayLaunchFirst t u) (portTime t u) → Opening x H L u q 1 δ
  read : ∀ u q, q ∈ Icc (relayReadFirst L u) (L.recv u) → Opening x H L u q 4 δ
  launchControl : ∀ u q hq, (launch u q hq).control = sender
  readControl : ∀ u q hq, (read u q hq).control = receiver
  activeGuide : ∀ u q, q ∈ Icc (relayReadFirst L u) (L.recv u) → Guide U u q (guide u q)

section Scheduled

variable {Z : PortBank T} {U : Lines Y D} {counter : Spectrum U.other}
variable {digit : ℕ → U.other.E} {guide : t.Port → ℝ → ℕ → U.guides.E}
variable {J : Registers Z U counter digit}
variable (A : ScheduledFlightOpenings L J H δ guide)

def scheduledLaunchPulse (pose : Frame E) (hR : 0 < R) (u : t.Port) : Pulse E.kit.H :=
  flightWindowPulse pose (relayLaunch_margin t hR u).2 (fun q hq => relativeLaunchGate (A.launch u q hq) Z)

def scheduledReadPulse (pose : Frame E) (hR : 0 < R) (hm : ∀ q, 0 ≤ L.m q) (u : t.Port) : Pulse E.kit.H :=
  flightWindowPulse pose (relayRead_margin L hR hm u).2
    (fun q hq => relativeReadGate J (A.activeGuide u q hq) (A.read u q hq))

theorem scheduledLaunchPulse_action (pose : Frame E) (hR : 0 < R) (u : t.Port)
    (q : ℝ) (hq : q ∈ Icc (relayLaunchFirst t u) (portTime t u)) :
    sends (A.launch u q hq) Z (scheduledLaunchPulse A pose hR u) := by
  intro a b r z y n v
  rw [scheduledLaunchPulse, flightWindowPulse_applied, flightWindowGate, dite_eq_left hq]
  let B := A.launch u q hq
  have ha (v' : x.H.E) (z' : E.internal.E) :
      E.placed (pose.tensor.pair (E.localFrame.pair v' z') y) = placed E v' z' y :=
    congrArg E.placed (pose.simple v' z' y)
  have hl := relativeLaunchGate_apply B Z a b r z n v
  dsimp only at hl
  change placeFlightGate pose (relativeLaunchGate B Z)
    (placed E (B.frame.V n v) (Z.sector a b r z) y) = _
  rw [placeFlightGate_apply, hl]
  simp only [apply_ite (fun w => E.placed (pose.tensor.pair w y)), ha]
  rfl

theorem scheduledReadPulse_action (pose : Frame E) (hR : 0 < R) (hm : ∀ q, 0 ≤ L.m q)
    (u : t.Port) (q : ℝ) (hq : q ∈ Icc (relayReadFirst L u) (L.recv u)) :
    receives (A.read u q hq) J (A.activeGuide u q hq) (scheduledReadPulse A pose hR hm u) := by
  intro a b r z y n v k m h j hj
  obtain ⟨p,hp,ha⟩ := relativeReadGate_apply J (A.activeGuide u q hq) (A.read u q hq)
    a b r z n v k m h j hj
  refine ⟨p,hp,?_⟩
  rw [scheduledReadPulse, flightWindowPulse_applied, flightWindowGate, dite_eq_left hq]
  change placeFlightGate pose (relativeReadGate J (A.activeGuide u q hq) (A.read u q hq))
    (placed E ((A.read u q hq).frame.V n v)
      (Z.sector a b r (J.slots.V m (J.split.pair ((A.activeGuide u q hq).V k h) z))) y) = _
  dsimp only at ha
  rw [placeFlightGate_apply, ha, pose.simple]
  rfl

theorem scheduledLaunchPulse_positiveSwap (pose : Frame E) (hR : 0 < R) (u : t.Port) :
    positiveSwap (scheduledLaunchPulse A pose hR u) :=
  flightWindowPulse_positiveSwap _ _ _ (fun _ _ => relativeFlightGate_involutive _ _ _ _)

theorem scheduledReadPulse_positiveSwap (pose : Frame E) (hR : 0 < R) (hm : ∀ q, 0 ≤ L.m q) (u : t.Port) :
    positiveSwap (scheduledReadPulse A pose hR hm u) :=
  flightWindowPulse_positiveSwap _ _ _ (fun _ _ => relativeFlightGate_involutive _ _ _ _)

theorem scheduledLaunchPulse_compact (pose : Frame E) (hR : 0 < R) (u : t.Port) :
    pose.compact (supportedLabels x {p | (1-0.3)*Lw d R*c.length ≤ ‖p‖ ∧ ‖p‖ ≤ (1+0.3)*Lw d R*c.length})
      (scheduledLaunchPulse A pose hR u).op :=
  flightWindowPulse_compact _ _ _ (fun _ _ => relativeFlightGate_involutive _ _ _ _) _
    (fun q hq => relativeLaunchGate_local (A.launch u q hq) Z J.total)

theorem scheduledReadPulse_compact (pose : Frame E) (hR : 0 < R) (hm : ∀ q, 0 ≤ L.m q) (u : t.Port) :
    pose.compact (supportedLabels x {p | (4-0.3)*Lw d R*c.length ≤ ‖p‖ ∧ ‖p‖ ≤ (4+0.3)*Lw d R*c.length})
      (scheduledReadPulse A pose hR hm u).op :=
  flightWindowPulse_compact _ _ _ (fun _ _ => relativeFlightGate_involutive _ _ _ _) _
    (fun q hq => relativeReadGate_local J (A.activeGuide u q hq) (A.read u q hq))

variable {f : Factors x} {b : Radius} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {C : ℝ} {G : Housing M d R s₀ C δ}

/-- The same fixed bank now has the constructed launch and read pulses
on all the verified windows. -/
def scheduledFlightBank (pose : Frame E) (h : HousingTensor G) (hR : 0 < R) (on : ℝ)
    (hm : ∀ q, 0 ≤ L.m q) (move guides : Pulse E.kit.H)
    (optical : ℝ → Op E.kit.H) : Bank E t :=
  chronologicalRelayBank pose h Z hR on move guides (scheduledLaunchPulse A pose hR)
    (scheduledReadPulse A pose hR hm) optical

theorem scheduledFlightBank_chronology (pose : Frame E) (h : HousingTensor G) (hR : 0 < R) (on : ℝ)
    (hm : ∀ q, 0 ≤ L.m q) (move guides : Pulse E.kit.H) (optical : ℝ → Op E.kit.H) :
    RelayBankChronology L (scheduledFlightBank A pose h hR on hm move guides optical) (relayTestTime t) :=
  chronologicalRelayBank_certificate pose h Z hR on move guides L hm _ _ optical
    (fun _ => ⟨rfl,rfl⟩) (fun _ => ⟨rfl,rfl⟩)

/-- The two exchange generators and the armed belt generator establish the
three compact-access conclusions together on the scheduled bank. -/
theorem scheduledFlightBank_access (pose : Frame E) (h : HousingTensor G) (hR : 0 < R) (on : ℝ)
    (hm : ∀ q, 0 ≤ L.m q) (move guides : Pulse E.kit.H) (belt : Belt x H L δ)
    (scalar : ℝ) (ramp : ℝ → ℝ) :
    let B := scheduledFlightBank A pose h hR on hm move guides (armedBeltGenerator belt Z scalar ramp)
    let aperture := fun y : ℝ => supportedLabels x
      {p | (y-0.3)*Lw d R*c.length ≤ ‖p‖ ∧ ‖p‖ ≤ (y+0.3)*Lw d R*c.length}
    (∀ u, B.pose.compact (aperture 1) (B.launch u).op ∧ B.pose.compact (aperture 4) (B.read u).op) ∧
      B.pose.compact (supportedLabels x {p | Lw d R*c.length/4 ≤ ‖p‖ ∧ ‖p‖ ≤ 8*Lw d R*c.length})
        B.optical :=
  ⟨fun u => ⟨scheduledLaunchPulse_compact A pose hR u, scheduledReadPulse_compact A pose hR hm u⟩,
    armedBeltGenerator_compact pose belt Z scalar ramp⟩

end Scheduled
end QG.Scalar.Records
