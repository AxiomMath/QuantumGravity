import QG.Scalar.Dynamics.Einstein.MovingFrames.MovingChange
import QG.Scalar.Dynamics.Einstein.MovingFrames.LabelFlight
import QG.Scalar.Dynamics.Einstein.MovingFrames.StartLabels
import QG.Scalar.Dynamics.Einstein.Rotations.OuterMotion
import QG.Scalar.Dynamics.Einstein.MovingFrames.StrengthFit
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleShrink

/-! `sp:II:dy:fit`, `sp:II:dy:ideal`. Use the same particle centre at the two ends of each
wait, with free flight between them. The physical cap for the outer word is obtained by
shrinking the ball. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Radiation QG.Canonical.BH.RegularFlow

set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {S : Sectors x.H}
    {A : Shear c} {B : WhiteBasis} {U V : Unitary x.H x.H}
    {a : TestsAtMarks} {L r : ℕ → ℝ} {K : ℝ} {Y : ℕ → History → ℝ → Amp}

/-- The two-colour operator alone between the fitted displacements.
At the vacuum its classical change, including the kick drift, is
quadratic in the control. The coefficient can depend on the length. -/
def ResponseInnerCut (x : Realized c) (A : Shear c) (S : Sectors x.H)
    (U : Unitary x.H x.H) (L b : ℕ → ℝ) (y p : ℕ → ℝ → Amp) : Prop :=
  (∀ᶠ n in atTop, b n = 0 → ∃ C : ℝ, ∀ᶠ t in 𝓝 (0:ℝ),
    ‖coordinates 0 (p n t) - coordinates 0 (y n t)‖ ≤ C * t^2) ∧
  ∀ (R : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hR : ∀ᶠ n in atTop, 1 ≤ R n ∧ R n ≤ L n ^ (2/3 : ℝ)),
    ScaleMoving x.F.energy ⟨L,R,hL,hR⟩
      (fun n t => responseInner A S U (L n) (y n t) (p n t))

/-- The small-ball data for the inner rotations. All coefficient
bounds are on the ordinary amplitudes before dilation. -/
def ResponseRotations (x : Realized c) (A : Shear c) (S : Sectors x.H)
    (U : Unitary x.H x.H) (a : TestsAtMarks) (L r : ℕ → ℝ) (K : ℝ)
    (Y : ℕ → History → ℝ → Amp) : Prop :=
  (∀ n u, Y n [] u = 0) ∧
  ∀ mark ∈ a, let d := mark.1
    ∀ b : ℕ → ℝ, (∀ᶠ n in atTop, |b n| ≤ r n) →
      (∀ i ≤ d.length,
        let g := fun n t => toAmp c (Y n (d.take i) (b n + t))
        ScaleLabelJet L g ∧
        ∀ j, Tendsto (fun n => normAmp (weightAmp (labelWeight j) (g n 0))) atTop (𝓝 0)) ∧
      ∀ i < d.length, ∃ p : ℕ → ℝ → Amp,
        ScaleLabelJet L (fun n t => toAmp c (p n t)) ∧
        (∀ j, Tendsto (fun n => xNorm j (p n 0)) atTop (𝓝 0)) ∧
        (∀ᶠ n in atTop, xNorm 2 (p n 0) ≤ K * |b n|) ∧
        ResponseInnerCut x A S U L b (scaleCutStart c d i Y b) p ∧
        ResponseInnerCut x A S U L b (scaleCutEnd d i Y b)
          (fun n t => freeFlight (waitTime d i) (p n t))

theorem ResponseRotations.short_changes (h : ResponseRotations x A S U a L r K Y)
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    (hA : Assigned x f) (hB : Canonical.FactorBounds f)
    {J₀ : ℝ} (hJ : 0 < J₀) (hLow : NewtonLowSquare f S J₀) (hReg : f.regular = U.trans V)
    (hV : GraphControl x.F.energy V) (hV' : GraphControl x.F.energy V.symm)
    {win : Canonical.RadialDelay.Windows} (hFix : PowerPlacementFix x win V)
    (hr : ∀ᶠ n in atTop, 0 < r n) (hr₀ : Tendsto r atTop (𝓝 0))
    (slow : subpower atTop L (fun n => (r n)⁻¹) 0)
    (hL : Tendsto L atTop atTop) (hK : 0 ≤ K) :
    ∃ q : ℕ → ℝ, (∀ᶠ n in atTop, 0 < q n) ∧ Tendsto q atTop (𝓝 0) ∧
      subpower atTop L (fun n => (q n)⁻¹) 0 ∧ (∀ n, q n ≤ r n) ∧
      ResponseChanges w f S a L q K Y := by
  obtain ⟨ε,hε,hOuter⟩ := response_outer_motion w hF hV hV' hFix
  obtain ⟨q,hq,hq₀,hSlow,hqr,hStage⟩ := response_shrink_radius hr hr₀ slow hL win hK hε
  refine ⟨q,hq,hq₀,hSlow,hqr,h.1,?_⟩
  intro mark hm d b hb
  have hb₀ : Tendsto b atTop (𝓝 0) :=
    squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hb) hq₀
  obtain ⟨hLabels,hWait⟩ := h.2 mark hm b (hb.mono fun n hn => hn.trans (hqr n))
  constructor
  · intro i hi
    have hY := (hLabels i hi).1
    filter_upwards [hY.smooth,hY.valid] with n hs hv
    exact (hs.and hv).mono fun _ ht => ⟨ht.1 0,ht.2⟩
  intro i hi
  obtain ⟨p,hp,hSmall,hSize,hIn,hOut⟩ := hWait i hi
  choose M hM using fun j => (hSmall j).bddAbove_range
  have hMom (n j : ℕ) : xNorm j (p n 0) ≤ M j := hM j (Set.mem_range_self n)
  refine ⟨p,M,fun j => (Real.sqrt_nonneg _).trans (hMom 0 j),?_,?_⟩
  · filter_upwards [hp.smooth,hp.valid,hSize] with n hs hv hn
    exact ⟨hs.self_of_nhds,hMom n,hn,hv⟩
  intro R hL' hR s
  have hSoft : ResponseSoftPoint c win.stage ε M s (fun n => p n 0) := by
    filter_upwards [hp.smooth,hp.valid,hSize,hb] with n hs hv hn hb'
    have hSmooth := hs.self_of_nhds
    exact ⟨hSmooth,hMom n,hv.self_of_nhds,hStage n _ hb' _ (hSmooth 2) hn⟩
  obtain ⟨hy,hySmall⟩ := scale_cut_start_labels (c := c) (Y := Y) hi hL hb₀
    (hLabels i hi.le).1 (hLabels i hi.le).2
  obtain ⟨hz,hzSmall⟩ := hLabels (i+1) hi
  exact ⟨response_moving_change w hx hF hA hB hJ hLow hReg hy hySmall
      (hIn.2 R hL' hR) (hOuter s M p hSoft hp),
    response_moving_change w hx hF hA hB hJ hLow hReg hz hzSmall
      (hOut.2 R hL' hR) (hOuter s M _ (hSoft.flight (waitTime d i)) (hp.flight _))⟩

theorem ResponseRotations.changes (h : ResponseRotations x A S U a L r K Y)
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    (hA : Assigned x f) (hB : Canonical.FactorBounds f)
    {J₀ : ℝ} (hJ : 0 < J₀) (hLow : NewtonLowSquare f S J₀) (hReg : f.regular = U.trans V)
    (hV : GraphControl x.F.energy V) (hV' : GraphControl x.F.energy V.symm)
    {win : Canonical.RadialDelay.Windows} (hFix : PowerPlacementFix x win V)
    {e : Canonical.Background x} (hBall : ResponseJetBall e a L r Y)
    (hL : Tendsto L atTop atTop) (hK : 0 ≤ K) :
    ∃ q, ResponseJetBall e a L q Y ∧ ResponseChanges w f S a L q K Y := by
  obtain ⟨q,hq,hq₀,hSlow,hqr,hChanges⟩ :=
    h.short_changes (w := w) hx hF hA hB hJ hLow hReg hV hV' hFix
      hBall.positive hBall.shrinks hBall.slow hL hK
  exact ⟨q,hBall.restrict hq hq₀ hSlow hqr,hChanges⟩

end QG.Scalar.Fields
