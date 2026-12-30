import QG.Scalar.Dynamics.Einstein.MovingFrames.BroadFlight
import QG.Scalar.Dynamics.Einstein.Fluctuations.CentreSmallJets

/-! The moving classical centres needed on the incident bottom band. All three calculations
use the same centres, including at the transition strength. `sp:II:dy:response-fit` and
`sp:II:dy:combined`. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields
open ScalarModel Boson QG.Canonical.BH.RegularFlow

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {c : Constants} {x : Realized c} {L r b : ℕ → ℝ} {w : Field x}
    {e : Canonical.Background x} {s : TestsAtMarks} {y : ℕ → History → ℝ → Amp}

def responseCentrePhase (s : TestsAtMarks) (y : ℕ → History → ℝ → Amp)
    (c : Constants) : ℕ → ℝ → ℝ :=
  fittedResponsePhase c s (fun n d t => coordinates 0 (y n d t))

/-- The small ball is chosen before the signal. The first derivative
is exact there at zero and the third-order error is uniform. -/
structure ResponseJetBall (e : Canonical.Background x) (s : TestsAtMarks)
    (L r : ℕ → ℝ) (y : ℕ → History → ℝ → Amp) : Prop where
  positive : ∀ᶠ n in atTop, 0 < r n
  shrinks : Tendsto r atTop (𝓝 0)
  slow : subpower atTop L (fun n => (r n)⁻¹) 0
  smooth : ∀ a ∈ s,
    let Z := fun n u => coordinates 0 (y n a.1 u)
    let E := fun u => coordinates 0 (Canonical.follow e (scaled u a.1))
    (∀ᶠ n in atTop, ∀ u ∈ Icc (-r n) (r n), ContDiffAt ℝ 3 (Z n) u) ∧
      (∀ᶠ n in atTop, Z n 0 = E 0 ∧ deriv (Z n) 0 = deriv E 0) ∧
      Tendsto (fun n => iteratedDeriv 2 (Z n) 0) atTop (𝓝 (iteratedDeriv 2 E 0)) ∧
      ∃ C : ℕ → ℝ, (∀ᶠ n in atTop, ∀ u ∈ Icc (-r n) (r n), ‖iteratedDeriv 3 (Z n) u‖ ≤ C n) ∧
        Tendsto (fun n => C n * r n) atTop (𝓝 0)

/-- The value comparison on general shrinking signals needs only the
quadratic coefficient and the ordinary-energy waits. -/
structure ResponseCentres (w : Field x) (e : Canonical.Background x) (s : TestsAtMarks)
    (L r : ℕ → ℝ) (y : ℕ → History → ℝ → Amp) : Prop extends ResponseJetBall e s L r y where
  quadratic : ∀ b, SmallSignal L b → ∀ a ∈ s,
    let E := fun u => coordinates 0 (Canonical.follow e (scaled u a.1))
    Tendsto (fun n => ((b n)^2)⁻¹ • (coordinates 0 (y n a.1 (b n)) - b n • deriv E 0))
      atTop (𝓝 ((1/2 : ℝ) • iteratedDeriv 2 E 0))
  flight : ∀ b, SmallSignal L b → ∀ a ∈ s,
    (∀ᶠ n in atTop, X 0 (y n a.1 (b n))) ∧
      ResponseFlight w L b a.1 (fun n d => y n d (b n))

theorem ResponseJetBall.segment (h : ResponseJetBall e s L r y)
    (hRange : ∀ᶠ n in atTop, |b n| ≤ r n) (a : History × Label) (ha : a ∈ s) :
    let Z := fun n u => coordinates 0 (y n a.1 u)
    let E := fun u => coordinates 0 (Canonical.follow e (scaled u a.1))
    (∀ᶠ n in atTop, ∀ u ∈ uIcc 0 (b n), ContDiffAt ℝ 3 (Z n) u) ∧
      (∀ᶠ n in atTop, Z n 0 = E 0 ∧ deriv (Z n) 0 = deriv E 0) ∧
      Tendsto (fun n => iteratedDeriv 2 (Z n) 0) atTop (𝓝 (iteratedDeriv 2 E 0)) ∧
      ∃ C : ℕ → ℝ, (∀ᶠ n in atTop, ∀ u ∈ uIcc 0 (b n), ‖iteratedDeriv 3 (Z n) u‖ ≤ C n) ∧
        Tendsto (fun n => C n * |b n|) atTop (𝓝 0) := by
  obtain ⟨hSmooth,hExact,hSecond,C,hThird,hCost⟩ := h.smooth a ha
  have hSegment : ∀ᶠ n in atTop, uIcc 0 (b n) ⊆ Icc (-r n) (r n) := by
    filter_upwards [hRange,h.positive] with n hn hr
    exact uIcc_subset_Icc ⟨neg_nonpos.mpr hr.le,hr.le⟩ (abs_le.mp hn)
  refine ⟨?_,hExact,hSecond,C,?_,?_⟩
  · filter_upwards [hSegment,hSmooth] with n hs hc u hu
    exact hc u (hs hu)
  · filter_upwards [hSegment,hThird] with n hs hc u hu
    exact hc u (hs hu)
  · apply squeeze_zero_norm' _ hCost
    filter_upwards [h.positive,hRange,hThird] with n hr hn hc
    have hC := (norm_nonneg _).trans (hc 0 ⟨neg_nonpos.mpr hr.le,hr.le⟩)
    rw [Real.norm_of_nonneg (mul_nonneg hC (abs_nonneg _))]
    exact mul_le_mul_of_nonneg_left hn hC

theorem ResponseCentres.jets (h : ResponseCentres w e s L r y)
    (hb : Tendsto b atTop (𝓝 0)) (hRange : ∀ᶠ n in atTop, |b n| ≤ r n) :
    ResponsePhaseJets e s (responseCentrePhase s y c) b := by
  refine response_phase_from_centres e s (Y := fun n d u => coordinates 0 (y n d u)) ?_
  intro a ha
  obtain ⟨hSmooth,hExact,hSecond,C,hThird,hCost⟩ := h.toResponseJetBall.segment hRange a ha
  exact response_centre_small_jets (C := C) hb hSmooth (hExact.mono fun _ e => e.1)
    (hExact.mono fun _ e => e.2) hSecond hThird hCost

theorem ResponseCentres.divided (h : ResponseCentres w e s L r y)
    (hb : SmallSignal L b) :
    Tendsto (fun n =>
      (responseCentrePhase s y c n (b n) - b n * deriv (classicalResponsePhase e s) 0) / (b n)^2)
      atTop (𝓝 (iteratedDeriv 2 (classicalResponsePhase e s) 0 / 2)) :=
  response_phase_quadratic_from_centres e s
    (Y := fun n d u => coordinates 0 (y n d u)) (h.quadratic b hb)

end QG.Scalar.Fields
