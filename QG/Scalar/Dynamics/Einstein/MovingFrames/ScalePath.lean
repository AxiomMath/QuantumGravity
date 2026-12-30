import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleBetween
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleClock
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleShrink
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseLow

/-! `sp:II:dy:ideal` and `sp:II:dy:medium`. The comparison in particle coordinates is free
on the small ball. Only the two local changes of coordinates depend on the current
strength. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Fields
open ScalarModel Boson

set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {S : Sectors x.H}
    {e : Canonical.Background x} {a : TestsAtMarks} {Y : ℕ → History → ℝ → Amp}
    {L r : ℕ → ℝ} {K : ℝ}

/-- The strength-dependent particle centre immediately after a kick.
Each change of frame is evaluated locally, on both sides of the wait.
Its inverse removes the opposite action. -/
def ResponseChanges (w : Field x) (f : Factors x) (S : Sectors x.H) (a : TestsAtMarks)
    (L r : ℕ → ℝ) (K : ℝ) (Y : ℕ → History → ℝ → Amp) : Prop :=
  (∀ n u, Y n [] u = 0) ∧
  ∀ mark ∈ a, let d := mark.1
    ∀ b : ℕ → ℝ, (∀ᶠ n in atTop, |b n| ≤ r n) →
      (∀ i ≤ d.length, ∀ᶠ n in atTop, ∀ᶠ t in 𝓝 (0 : ℝ),
        let y := Y n (d.take i) (b n+t)
        X 0 y ∧ Amplitude (toAmp c y)) ∧
      ∀ i < d.length, ∃ (p : ℕ → ℝ → Amp) (M : ℕ → ℝ), (∀ m, 0 ≤ M m) ∧
        (∀ᶠ n in atTop, SmoothEnergy (p n 0) ∧ (∀ m, xNorm m (p n 0) ≤ M m) ∧
          xNorm 2 (p n 0) ≤ K * |b n| ∧ ∀ᶠ t in 𝓝 (0 : ℝ), Amplitude (toAmp c (p n t))) ∧
        ∀ (R : ℕ → ℝ) (hL : Tendsto L atTop atTop)
          (hR : ∀ᶠ n in atTop, 1 ≤ R n ∧ R n ≤ L n ^ (2/3 : ℝ)),
          let s : ResponseScale := ⟨L,R,hL,hR⟩
          ScaleMoving x.F.energy s (fun n t =>
            responseChange w f S (L n) (scaleCutStart c d i Y b n t) (p n t)) ∧
          ScaleMoving x.F.energy s (fun n t =>
            responseChange w f S (L n) (scaleCutEnd d i Y b n t) (freeFlight (waitTime d i) (p n t)))

def ResponseFrames (w : Field x) (e : Canonical.Background x) (f : Factors x)
    (S : Sectors x.H) (a : TestsAtMarks) : Prop :=
  ∀ L, Tendsto L atTop atTop → ∃ r Y, ResponseCentres w e a L r Y ∧
    ∃ K ≥ (0 : ℝ), ResponseChanges w f S a L r K Y

theorem ResponseChanges.path (h : ResponseChanges w f S a L r K Y)
    (hF : x.F = S.fock c.hbar) (hAssigned : Assigned x f)
    {stage : ℝ → ℕ} {ε : ℝ} (hClock : ResponseSoftClockAt f S stage ε)
    {q : ℕ → ℝ} (hqr : ∀ n, q n ≤ r n)
    (hStage : ∀ n, ∀ u : ℝ, |u| ≤ q n → ∀ z : Amp, X 2 z → xNorm 2 z ≤ K * |u| →
      xNorm 1 z ^ 2 * (1 + (stage ((L n)^5) : ℝ)) ≤ ε)
    (hL : Tendsto L atTop atTop) {R : ℕ → ℝ}
    (hR : ∀ᶠ n in atTop, 1 ≤ R n ∧ R n ≤ L n ^ (2/3 : ℝ))
    {b : ℕ → ℝ} (hb : ∀ᶠ n in atTop, |b n| ≤ q n)
    (mark : History × Label) (hm : mark ∈ a) :
    ScalePath w (responseFreeWait f) ⟨L,R,hL,hR⟩ b Y mark.1 := by
  obtain ⟨hValid,hAt⟩ := h.2 mark hm b (hb.mono fun n hn => hn.trans (hqr n))
  refine ⟨h.1,fun i hi => (hValid i hi).mono fun _ hn => hn.mono fun _ h => h.2,?_,?_⟩
  · simpa only [List.take_length] using
      (hValid mark.1.length le_rfl).mono fun _ hn => hn.mono fun _ h => h.1
  intro i hi
  obtain ⟨p,M,hM,hp,hFrames⟩ := hAt i hi
  obtain ⟨h₁,h₂⟩ := hFrames R hL hR
  refine response_scale_between w f S hF hAssigned _ _ _ _ p
    (hp.mono fun _ hn => hn.2.2.2) (hClock _ M hM (fun n => p n 0) ?_ _) h₁ h₂
  filter_upwards [hp,hb] with n hn hbn
  exact ⟨hn.1,hn.2.1,hn.2.2.2.self_of_nhds,hStage n _ hbn _ (hn.1 2) hn.2.2.1⟩

/-- The calibrated radial product pays the exact clock cost for every
signed time, with one radius for all marks, annuli and test vectors. -/
theorem response_fit_of_changes {A : Shear c} {B : WhiteBasis}
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    (hAssigned : Assigned x f) (hBounds : QG.Canonical.FactorBounds f)
    (hJ : ComovingPrice x x.J) (hJ' : ComovingPrice x x.J.symm)
    {win : Canonical.RadialDelay.Windows} (hClock : ResponseSoftClock f S win.stage)
    (ha : FixedList a) (h : ResponseFrames w e f S a) :
    ResponseFit w e a := by
  intro L hL
  obtain ⟨r,Y,hCentres,K,hK,hChanges⟩ := h L hL
  obtain ⟨ε,hε,hClock⟩ := hClock
  obtain ⟨q,hq,hqr,hStage⟩ := hCentres.shrink hL win hK hε
  refine ⟨q,Y,hq,fun u hu huq => ?_⟩
  apply response_operated_of_steps w (responseFreeWait f) a ha hx hF hAssigned hBounds
    hJ hJ' hL (hq.jets (tendsto_nhdsWithin_iff.mp hu.2).1 huq)
  intro R hR t ht mark hm
  let b (n : ℕ) := u n * t n
  have hb : ∀ᶠ n in atTop, |b n| ≤ q n := by
    filter_upwards [huq] with n hn
    rw [show b n = u n * t n from rfl, abs_mul,abs_of_nonneg (ht n).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (ht n).2).trans hn
  exact hChanges.path hF hAssigned hClock hqr hStage hL hR hb mark hm

end QG.Scalar.Fields
