import QG.Scalar.BlackHoles.Records.Outgoing.ExactJointGates
import QG.Scalar.BlackHoles.Records.Outgoing.SampledMixerGate
import QG.Scalar.BlackHoles.Records.Outgoing.SampledContactGate
import QG.Scalar.BlackHoles.Records.Outgoing.InstalledPinControl
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! Predetermined portwise mixers and contacts, with envelopes chosen
from the literal schedule before the local words are sampled. -/

noncomputable section
open Set MeasureTheory
open scoped Classical ContDiff

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open QG.Canonical.AppliedControls QG.Canonical.BH.Driven

private def contactBump {a b : ℝ} (h : a < b) : ContDiffBump ((a + b) / 2) :=
  ⟨(b - a) / 8, (b - a) / 4, by linarith, by linarith⟩

/-- The normalized pulse envelope with strict support inside its time
interval. Its construction is independent of any word or input state. -/
def contactEnvelope {a b : ℝ} (h : a < b) : ℝ → ℝ := (contactBump h).normed volume

theorem contactEnvelope_smoothDensity {a b : ℝ} (h : a < b) :
    smoothDensity (contactEnvelope h) a b := by
  let bump := contactBump h
  refine ⟨fun _ => bump.contDiff_normed, bump.nonneg_normed, bump.integral_normed, ?_⟩
  rw [contactEnvelope, (contactBump h).tsupport_normed_eq]
  intro q hq
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hq
  change -((b - a) / 4) ≤ q - (a + b) / 2 ∧ q - (a + b) / 2 ≤ (b - a) / 4 at hq
  exact ⟨by linarith [hq.1], by linarith [hq.2]⟩

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}
variable {t : Schedule F d R s₀} {E : Base x d R} {T : Ports E t}
variable {f : Factors x} {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
variable {C δ : ℝ} {G : Housing M d R s₀ C δ}

def contactStart (t : Schedule F d R s₀) (u : t.Port) : ℝ :=
  t.date u - τ₀ d * R / t.slots

def contactMiddle (t : Schedule F d R s₀) (u : t.Port) : ℝ :=
  (contactStart t u + t.date u) / 2

private theorem contactTick_positive (d : Mesh) : 0 < τ₀ d := by
  have hv : 0 < d.v := lt_trans (by norm_num : (0 : ℝ) < 3 / 4)
    d.positive.2.2.2.2.1.1
  unfold τ₀
  exact div_pos (by positivity) (mul_pos hv d.positive.2.1)

private theorem contactStart_lt_date (t : Schedule F d R s₀) (hR : 0 < R) (u : t.Port) :
    contactStart t u < t.date u := by
  have ht := contactTick_positive d
  have hn : 0 < (t.slots : ℝ) := by exact_mod_cast t.nonempty
  unfold contactStart
  exact sub_lt_self _ (div_pos (mul_pos ht hR) hn)

theorem contactStart_lt_middle (t : Schedule F d R s₀) (hR : 0 < R) (u : t.Port) :
    contactStart t u < contactMiddle t u := by
  unfold contactMiddle
  linarith [contactStart_lt_date t hR u]

theorem contactMiddle_lt_date (t : Schedule F d R s₀) (hR : 0 < R) (u : t.Port) :
    contactMiddle t u < t.date u := by
  unfold contactMiddle
  linarith [contactStart_lt_date t hR u]

theorem arming_end_le_contactStart (t : Schedule F d R s₀) (hR : 0 < R) (u : t.Port) :
    loadTime R + 3 ≤ contactStart t u := by
  have ht := (contactTick_positive d).le
  have he : contactStart t u = loadTime R + 3 + (u.val : ℝ) * τ₀ d * R / t.slots := by
    unfold contactStart Schedule.date
    ring
  rw [he]
  exact le_add_of_nonneg_right (div_nonneg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ht) hR.le) (Nat.cast_nonneg _))

private theorem armingWindow_order (R : ℝ) : loadTime R + 2 < loadTime R + 3 := by linarith

/-- This bank fixes the exact body arm and return gates and the entire
word-indexed mixer and emitter library. The flight and boundary
interfaces use the supplied hardware on the same kit. -/
def exactBodyBank (pose : Frame E) (H : HousingTensor G) (P : PortBank T)
    (hR : 0 < R) {returnStart returnEnd : ℝ} (hret : returnStart < returnEnd)
    (on stop : ℝ) (move guides : Pulse E.kit.H)
    (chain : t.Port → Fin (relays d R) → Pulse E.kit.H)
    (launch read : t.Port → Pulse E.kit.H) (optical : ℝ → Op E.kit.H) :
    Bank E t where
  pose := pose
  ports := T
  portBank := P
  armed := canonicalArmingOperator P
  move := move
  guides := guides
  arm := positivePulse (armingGate H P) (armingWindow_order R)
    (contactEnvelope (armingWindow_order R)) (contactEnvelope_smoothDensity _)
  reset := positivePulse (returnGate H P) hret (contactEnvelope hret)
    (contactEnvelope_smoothDensity _)
  mix u a := wordMixerPulse H P u a (contactStart_lt_middle t hR u)
    (contactEnvelope (contactStart_lt_middle t hR u)) (contactEnvelope_smoothDensity _)
  emit u a := wordContactPulse H P u a hR (contactMiddle_lt_date t hR u)
    (contactEnvelope (contactMiddle_lt_date t hR u)) (contactEnvelope_smoothDensity _)
  fixedWindows u a b :=
    ⟨wordMixerPulse_sameEnvelope H P u a b _ _ _, wordContactPulse_sameEnvelope H P u a b hR _ _ _⟩
  chain := chain
  launch := launch
  read := read
  loan := installedPinControl E G on returnEnd stop
  optical := optical

theorem exactBodyBank_windows (pose : Frame E) (H : HousingTensor G) (P : PortBank T)
    (hR : 0 < R) {returnStart returnEnd : ℝ} (hret : returnStart < returnEnd)
    (on stop : ℝ) (move guides : Pulse E.kit.H)
    (chain : t.Port → Fin (relays d R) → Pulse E.kit.H)
    (launch read : t.Port → Pulse E.kit.H) (optical : ℝ → Op E.kit.H) :
    let B := exactBodyBank pose H P hR hret on stop move guides chain launch read optical
    B.arm.window (loadTime R + 2) (loadTime R + 3) ∧
      B.reset.window returnStart returnEnd ∧
      ∀ u a, (B.mix u a).window (contactStart t u) (B.emit u a).first ∧
        (B.emit u a).last = t.date u := by
  exact ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, fun u a => ⟨⟨le_rfl, le_rfl⟩, rfl⟩⟩

/-- Coherent column estimates for the literal selected pulses at all
operating dates and on every sampled word. -/
theorem exactBodyBank_applied (pose : Frame E) (H : HousingTensor G) (P : PortBank T)
    (hR : 0 < R) {returnStart returnEnd : ℝ} (hret : returnStart < returnEnd)
    (on stop : ℝ) (move guides : Pulse E.kit.H)
    (chain : t.Port → Fin (relays d R) → Pulse E.kit.H)
    (launch read : t.Port → Pulse E.kit.H) (optical : ℝ → Op E.kit.H)
    (z : Draw t) (hδ : 0 ≤ δ) :
    let B := exactBodyBank pose H P hR hret on stop move guides chain launch read optical
    JointColumn.applied H P B.arm JointColumn.armedVector δ ∧
      JointColumn.applied H P B.reset JointColumn.returned δ ∧
      ∀ u, JointColumn.applied H P (B.mix u (z u)) (JointColumn.mixed u z) δ ∧
        JointColumn.applied H P (B.emit u (z u)) (JointColumn.emitted u z) δ :=
  ⟨armingPulse_applied H P _ _ _ hδ, returnPulse_applied H P _ _ _ hδ,
    fun u => ⟨wordMixerPulse_applied H P u z _ _ _ hδ,
      wordContactPulse_applied H P u z hR _ _ _ hδ⟩⟩

/-- The fixed log branches are those of the same bank used in the
time-dependent generator. -/
def exactBodyBank_logTracks (pose : Frame E) (H : HousingTensor G) (P : PortBank T)
    (hR : 0 < R) {returnStart returnEnd : ℝ} (hret : returnStart < returnEnd)
    (on stop : ℝ) (move guides : Pulse E.kit.H)
    (chain : t.Port → Fin (relays d R) → Pulse E.kit.H)
    (launch read : t.Port → Pulse E.kit.H) (optical : ℝ → Op E.kit.H)
    (z : Draw t) (hδ : 0 ≤ δ) :
    let B := exactBodyBank pose H P hR hret on stop move guides chain launch read optical
    LogTracks H P B.arm JointColumn.armedVector δ ×
      LogTracks H P B.reset JointColumn.returned δ ×
      (∀ u, LogTracks H P (B.mix u (z u)) (JointColumn.mixed u z) δ ×
        LogTracks H P (B.emit u (z u)) (JointColumn.emitted u z) δ) :=
  ⟨armingPulse_tracks H P _ _ _ hδ, returnPulse_tracks H P _ _ _ hδ,
    fun u => ⟨wordMixerPulse_tracks H P u z _ _ _ hδ,
      wordContactPulse_tracks H P u z hR _ _ _ hδ⟩⟩

theorem exactBodyBank_smooth (pose : Frame E) (H : HousingTensor G) (P : PortBank T)
    (hR : 0 < R) {returnStart returnEnd : ℝ} (hret : returnStart < returnEnd)
    (on stop : ℝ) (move guides : Pulse E.kit.H)
    (chain : t.Port → Fin (relays d R) → Pulse E.kit.H)
    (launch read : t.Port → Pulse E.kit.H) (optical : ℝ → Op E.kit.H) (n : ℕ) :
    let B := exactBodyBank pose H P hR hret on stop move guides chain launch read optical
    ContDiff ℝ n B.arm.op ∧ ContDiff ℝ n B.reset.op ∧ ContDiff ℝ n B.loan ∧
      ∀ u a, ContDiff ℝ n (B.mix u a).op ∧ ContDiff ℝ n (B.emit u a).op := by
  refine ⟨positivePulse_op_smooth _ _ _ _ n, positivePulse_op_smooth _ _ _ _ n,
    (installedPinControl_smooth E G on returnEnd stop).of_le (by simp), ?_⟩
  intro u a
  exact ⟨positivePulse_op_smooth _ _ _ _ n, positivePulse_op_smooth _ _ _ _ n⟩

/-- The bank keeps its pin on through the end of the selected return.
The empty-sector estimate is on the entire soft subspace. -/
theorem exactBodyBank_installedPin (pose : Frame E) (H : HousingTensor G) (P : PortBank T)
    (hR : 0 < R) {returnStart returnEnd : ℝ} (hret : returnStart < returnEnd)
    {on stop : ℝ} (move guides : Pulse E.kit.H)
    (chain : t.Port → Fin (relays d R) → Pulse E.kit.H)
    (launch read : t.Port → Pulse E.kit.H) (optical : ℝ → Op E.kit.H)
    (hon : on < loadTime R + 2) (hr : loadTime R + 2 ≤ returnEnd)
    (hstop : returnEnd < stop) (hsoft : ‖G.correction * projector (emptySoftIso H)‖ ≤ δ) :
    let B := exactBodyBank pose H P hR hret on stop move guides chain launch read optical
    InstalledPin H P B.reset stop B.loan :=
  installedPinControl_certificate H P _ hon hr hstop hsoft

end QG.Scalar.Records
