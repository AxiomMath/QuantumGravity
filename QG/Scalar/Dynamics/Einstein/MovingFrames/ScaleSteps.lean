import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleSecond
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleTerminal
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleEntry
import QG.Scalar.Dynamics.Einstein.MovingFrames.MovingPrefix
import QG.Scalar.Dynamics.Einstein.MovingFrames.OperatedUniform

/-! The twice-operated test of a marked word from the signed flights
between consecutive cuts. The choice of annulus, evaluation time,
incident column and left test vector can all vary with the scale. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {A : Shear c} {S : Sectors x.H} {B : WhiteBasis}
    {w : Field x} {W : ℝ → Unitary x.H x.H}
    {s : ResponseScale} {b : ℕ → ℝ} {Y : ℕ → History → ℝ → Amp}

def scaleCutStart (c : Constants) (d : History) (i : ℕ) (Y : ℕ → History → ℝ → Amp)
    (b : ℕ → ℝ) (n : ℕ) (t : ℝ) : Amp :=
  Y n (d.take i) (b n+t) + energyData c (((scaled (b n+t) d)[i]?).getD (0,0)).1

def scaleCutEnd (d : History) (i : ℕ) (Y : ℕ → History → ℝ → Amp)
    (b : ℕ → ℝ) (n : ℕ) (t : ℝ) : Amp :=
  Y n (d.take (i+1)) (b n+t)

/-- The same short step at its current strength for the comparison and
at the varying strength for the phase-cancelled ideal variations. -/
def ScaleStep (w : Field x) (W : ℝ → Unitary x.H x.H) (s : ResponseScale) (T : ℝ)
    (y z : ℕ → ℝ → Amp) : Prop :=
  let D (σ : ℝ → Unitary x.H x.H) (n : ℕ) (t : ℝ) :=
    responseCutStep w σ (s.L n) T (y n t) (z n t)
  ScaleTransport x.F.energy s (fun n => D x.wait n 0) (fun n => D W n 0) ∧
    ScaleMoving x.F.energy s (D W)

structure ScalePath (w : Field x) (W : ℝ → Unitary x.H x.H) (s : ResponseScale)
    (b : ℕ → ℝ) (Y : ℕ → History → ℝ → Amp) (d : History) : Prop where
  start : ∀ n t, Y n [] t = 0
  valid : ∀ i ≤ d.length, ∀ᶠ n in atTop, ∀ᶠ h in 𝓝 (0 : ℝ),
    Amplitude (toAmp c (Y n (d.take i) (b n+h)))
  last : ∀ᶠ n in atTop, ∀ᶠ h in 𝓝 (0 : ℝ), X 0 (Y n d (b n+h))
  steps : ∀ i < d.length, ScaleStep w W s (waitTime d i)
    (scaleCutStart c d i Y b) (scaleCutEnd d i Y b)

private theorem waitTime_scaled (b : ℝ) (d : History) {i : ℕ} (hi : i < d.length) :
    waitTime (scaled b d) i = waitTime d i := by
  simp [waitTime, scaled, hi]

theorem ScalePath.prefix {d : History} (h : ScalePath w W s b Y d)
    (hx : x.θ.boundary = A.boundary S B)
    (hJ : ComovingPrice x x.J) (hJ' : ComovingPrice x x.J.symm) :
    (∀ i ≤ d.length, ScalePrefixAt w W s b (fun n k => Y n k (b n)) (d.take i)) ∧
      ScaleMoving x.F.energy s (fun n t =>
        responseCutPrefix w W (s.L n) (b n+t) d (Y n d (b n+t))) := by
  have hEntry := response_scale_entry x s hJ hJ'
  have hAt (i : ℕ) (hi : i ≤ d.length) :
      ∀ᶠ n in atTop, Amplitude (toAmp c (Y n (d.take i) (b n))) := by
    filter_upwards [h.valid i hi] with n hn
    simpa only [add_zero] using hn.self_of_nhds
  constructor
  · have hSteps := response_scale_prefix w W s b d (fun n k => Y n k (b n)) hx hEntry
      (fun n => h.start n (b n)) hAt
    have hAll := hSteps (fun i hi => by
      simpa only [scaleCutStart, scaleCutEnd, add_zero, waitTime_scaled _ d hi] using
        (h.steps i hi).1)
    exact fun i hi => ⟨hAt i hi,hAll i hi⟩
  · apply response_moving_prefix w W s b d Y hx hEntry h.start h.valid
    intro i hi
    simpa only [scaleCutStart,scaleCutEnd,waitTime_scaled _ d hi] using (h.steps i hi).2

/-- A single subpower budget for all annuli and all signed dates,
from the graph comparisons step by step on the two clocks. -/
theorem response_operated_of_steps (w : Field x) (W : ℝ → Unitary x.H x.H)
    {e : Canonical.Background x} (a : TestsAtMarks) (ha : FixedList a)
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    {f : Factors x} (hAssigned : Assigned x f) (hBounds : QG.Canonical.FactorBounds f)
    (hJ : ComovingPrice x x.J) (hJ' : ComovingPrice x x.J.symm)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hJets : ResponsePhaseJets e a (responseCentrePhase a Y c) b)
    (hPath : ∀ R : ℕ → ℝ, ∀ hR : ∀ᶠ n in atTop, 1 ≤ R n ∧ R n ≤ L n ^ (2/3 : ℝ),
      ∀ t : ℕ → ℝ, (∀ n, t n ∈ Icc (0 : ℝ) 1) → ∀ p ∈ a,
        ScalePath w W ⟨L,R,hL,hR⟩ (fun n => b n*t n) Y p.1) :
    ∃ M : ℕ → ℝ, subpower atTop L M 0 ∧
      ∀ᶠ n in atTop, 0 ≤ M n ∧ ResponseOperated w a (L n) (b n) (M n)
        (responseCentrePhase a Y c n) := by
  apply response_operated_uniform w a L b _ hL
  intro R t v hR ht hv
  let s : ResponseScale := ⟨L,R,hL,hR⟩
  have hBand : ∀ᶠ n in atTop, ∀ᵐ r ∂x.F.energy.law (v n), r ≤ 2 * s.R n :=
    hv.mono fun _ hn => hn.mono fun _ hr => hr.2.1
  have hStep (p) (hp : p ∈ a) := (hPath R hR t ht p hp).prefix hx hJ hJ'
  apply response_scale_terminal w a ha A S B hx hF hAssigned hBounds s
    (fun n => b n*t n) v hBand _
  apply response_scale_second w W hx hF a hJets t ht (fun p hp => (hStep p hp).1)
    _ (fun p hp => (hStep p hp).2) (ScaleColumn.band x s v hBand)
  intro p hp
  have h := hPath R hR t ht p hp
  filter_upwards [h.last,h.valid p.1.length le_rfl] with n hn hy
  filter_upwards [hn,hy] with r hr hr'
  exact ⟨hr,by simpa only [List.take_length] using hr'⟩

end QG.Scalar.Fields
