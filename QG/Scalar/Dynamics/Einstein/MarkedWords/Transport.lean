import QG.Scalar.Dynamics.Einstein.Fluctuations.JointColumns
import QG.Scalar.Fields.Operators.MarkedComovingStone
import QG.Scalar.Fields.Returns.Laws.Concentration

/-! Signed transport before and after the physical insertion. We work on
a sequence of marked histories so that the controlled input may vary
with the mark and with the macroscopic length. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein
open ScalarModel Boson Fields

set_option autoImplicit false

variable {H : Hilbert} {E : Spectrum H} {L : ℕ → ℝ}

/-- The two traversals of a signed flight at a moving cut. The true
unitary U and the tangent implementer V include the same scalar phase.
Only the forward norm comparison is required. -/
structure JointTransport (E : Spectrum H) (L : ℕ → ℝ)
    (U V : ℕ → Unitary H H) : Prop where
  forward : ∀ v, JointColumn E L v → JointColumn E L (fun n => U n (v n))
  backward : ∀ v, JointColumn E L v → JointColumn E L (fun n => (U n).symm (v n))
  leading : ∀ v, JointColumn E L v → JointColumn E L (fun n => V n (v n))
  reverse : ∀ v, JointColumn E L v → JointColumn E L (fun n => (V n).symm (v n))
  close : ∀ v, JointColumn E L v →
    Tendsto (fun n => ‖U n (v n) - V n (v n)‖) atTop (𝓝 0)

variable {U V U' V' : ℕ → Unitary H H}

theorem JointTransport.inverse (h : JointTransport E L U V) :
    JointTransport E L (fun n => (U n).symm) (fun n => (V n).symm) := by
  refine ⟨h.backward, h.forward, h.reverse, h.leading, fun v hv => ?_⟩
  refine (h.close _ (h.backward _ hv)).congr fun n => ?_
  rw [LinearIsometryEquiv.apply_symm_apply, ← (V n).norm_map
    ((U n).symm (v n) - (V n).symm (v n)), map_sub, LinearIsometryEquiv.apply_symm_apply,
    norm_sub_rev]

theorem JointTransport.trans (h : JointTransport E L U V) (k : JointTransport E L U' V') :
    JointTransport E L (fun n => (U n).trans (U' n)) (fun n => (V n).trans (V' n)) := by
  refine ⟨fun v hv => k.forward _ (h.forward v hv), fun v hv => h.backward _ (k.backward v hv),
    fun v hv => k.leading _ (h.leading v hv), fun v hv => h.reverse _ (k.reverse v hv), ?_⟩
  intro v hv
  have hlim := (h.close _ hv).add (k.close _ (h.leading _ hv))
  rw [zero_add] at hlim
  apply squeeze_zero (fun _ => norm_nonneg _) _ hlim
  intro n
  simp only [LinearIsometryEquiv.trans_apply]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (U' n (V n (v n))) _).trans ?_
  rw [← map_sub, LinearIsometryEquiv.norm_map]

variable {c : Constants} {x : Realized c}

/-- The cut identification at entry. It fixes the assigned ground state. -/
def cutEntry (x : Realized c) (L : ℝ) := (x.F.scaling L).trans x.J

theorem cutEntry_vacuum (hJ : x.J x.o = x.o) {L : ℝ} (hL : 0 < L) :
    cutEntry x L x.o = x.o := by
  rw [cutEntry, LinearIsometryEquiv.trans_apply, scaling_vacuum x hL, hJ]

/-- Undo the physical displacement at a fitted exit in cut coordinates. -/
def cutFrame (w : Field x) (L : ℝ) (y : Amp) : Unitary x.H x.H :=
  (cutEntry x L).trans (w.W (L • dilate L (toAmp c y)))

def cutRun (w : Field x) (L : ℝ) (h : History) (y : Amp) : Unitary x.H x.H :=
  ((cutEntry x L).trans (run w L h)).trans (cutFrame w L y).symm

/-- Probe insertion at zero centre before the common displacement.
The output stays controlled at each fixed joint order. -/
def CutInsertion (w : Field x) (S : Sectors x.H) (L : ℕ → ℝ) (f : Amp) : Prop :=
  let E := S.jointEnergy c.hbar 1
  ∀ v, JointColumn E L v → ∃ a b : ℕ → x.H.E,
    JointColumn E L b ∧
    (∀ᶠ n in atTop, Graph (w.freeΦ f).operator (v n) (a n) ∧
      Graph (w.Φ (dilate (L n) f)).operator (cutEntry x (L n) (v n))
        (cutEntry x (L n) (b n))) ∧
    Tendsto (fun n => ‖b n - a n‖) atTop (𝓝 0)

/-- A mark has a single fitted centre and implementer before any probe
or incoming column is specified. The fitted inverse is tested strongly
on the original one-particle space. -/
def MarkTransport (w : Field x) (e : Canonical.Background x)
    (S : Sectors x.H) (T : History → Tangent) (L : ℕ → ℝ) (h : ℕ → History) : Prop :=
  ∃ (y : ℕ → Amp) (V : ℕ → Unitary x.H x.H),
    (∀ n, Amplitude (y n)) ∧
    Tendsto (fun n => normAmp (y n - Canonical.follow e (h n))) atTop (𝓝 0) ∧
    (∀ n, Amplitude (toAmp c (y n))) ∧
    JointTransport (S.jointEnergy c.hbar 1) L (fun n => cutRun w (L n) (h n) (y n)) V ∧
    ∀ f, Probe c f → ∃ g : ℕ → Amp, (∀ n, Amplitude (g n)) ∧
      Tendsto (fun n => normAmp (g n - (T (h n)).inverse f)) atTop (𝓝 0) ∧
      ∀ n (s : ℝ) z, S.displacement (s • f) (V n z) = V n (S.displacement (s • g n) z)

end QG.Scalar.Dynamics.Einstein
