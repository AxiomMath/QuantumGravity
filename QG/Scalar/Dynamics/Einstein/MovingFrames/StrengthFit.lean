import QG.Scalar.Dynamics.Einstein.MovingFrames.ScalePath
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleFlight
import QG.Scalar.Dynamics.Einstein.Response.HistoryQuadratic
import QG.Scalar.Dynamics.Einstein.MovingFrames.SplitStrength
import QG.Scalar.Dynamics.Einstein.MovingFrames.SpliceFlight

/-! `sp:II:dy:fit` and `sp:II:small-columns`. On the short interval the signed graph bound
is the radius-one case of the clock comparison. The larger-strength comparison only uses
sequences with subpower reciprocal. A small signal may visit both intervals infinitely
often. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.RegularFlow

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
    {f : Factors x} {S : Sectors x.H} {a : TestsAtMarks} {L r : ℕ → ℝ}
    {Y : ℕ → History → ℝ → Amp}

/-- Above the short ball it suffices to fit the physical history in
the unweighted energy norm, before taking the scalar response. -/
def ResponseOuter (w : Field x) (e : Canonical.Background x) (a : TestsAtMarks)
    (L : ℕ → ℝ) (Y : ℕ → History → ℝ → Amp) : Prop :=
  ∀ b, SmallSignal L b → subpower atTop L (fun n => (b n)⁻¹) 0 →
    ∀ mark ∈ a, let d := mark.1
      (∀ᶠ n in atTop, X 0 (Y n d (b n))) ∧
        Tendsto (fun n => xNorm 0 (Y n d (b n) - Canonical.follow e (scaled (b n) d)) /
          (b n)^2) atTop (𝓝 0) ∧
        ResponseFlight w L b d (fun n k => Y n k (b n))

theorem ResponseJetBall.centres (h : ResponseJetBall e a L r Y)
    (hF : x.F = S.fock c.hbar) (hAssigned : Assigned x f)
    {win : Canonical.RadialDelay.Windows} (hClock : ResponseSoftClock f S win.stage)
    {K : ℝ} (hK : 0 ≤ K) (hChanges : ResponseChanges w f S a L r K Y)
    (hOuter : ResponseOuter w e a L Y) (hL : Tendsto L atTop atTop) :
    ResponseCentres w e a L r Y := by
  obtain ⟨ε,hε,hClock⟩ := hClock
  obtain ⟨q,hq,hqr,hStage⟩ := h.shrink hL win hK hε
  have hUnit : ∀ᶠ n in atTop, 1 ≤ (1 : ℝ) ∧ 1 ≤ L n ^ (2/3 : ℝ) :=
    (hL.eventually_ge_atTop 1).mono fun _ hn => ⟨le_rfl,Real.one_le_rpow hn (by norm_num)⟩
  have fit (b : ℕ → ℝ) (hb : SmallSignal L b) (mark : History × Label) (hm : mark ∈ a) :
      let d := mark.1
      let E := fun u => coordinates 0 (Canonical.follow e (scaled u d))
      Tendsto (fun n => ((b n)^2)⁻¹ • (coordinates 0 (Y n d (b n)) - b n • deriv E 0))
        atTop (𝓝 ((1/2 : ℝ) • iteratedDeriv 2 E 0)) ∧
      (∀ᶠ n in atTop, X 0 (Y n d (b n))) ∧
        ResponseFlight w L b d (fun n k => Y n k (b n)) := by
    intro d E
    obtain ⟨u,v,hu,hv,hShort,hSlow,hbuv⟩ :=
      response_split_strength hb hq.positive hq.shrinks hq.slow
    obtain ⟨huX,huFlight⟩ :=
      (hChanges.path hF hAssigned hClock hqr hStage hL (R := fun _ => 1)
        hUnit hShort mark hm).flight (fun _ => rfl)
    obtain ⟨hSmooth,hExact,hSecond,C,hThird,hCost⟩ := hq.segment hShort mark hm
    have huNe : ∀ᶠ n in atTop, u n ≠ 0 := hu.2.eventually self_mem_nhdsWithin
    have huFit := response_jet_quadratic huNe hSmooth
      (hExact.mono fun _ h0 => h0.1.trans (response_history_zero e d))
      (hExact.mono fun _ h0 => h0.2) hSecond hThird hCost
    obtain ⟨hvX,hvClose,hvFlight⟩ := hOuter v hv hSlow mark hm
    have hvFit := response_history_quadratic e d hv.2 hvX hvClose
    refine ⟨tendsto_def.mpr ?_,?_,ResponseFlight.splice (Y := Y) hL huFlight hvFlight hbuv⟩
    · intro U hU
      filter_upwards [huFit.eventually hU,hvFit.eventually hU] with n hn hn'
      change U (((b n)^2)⁻¹ • (coordinates 0 (Y n d (b n)) - b n • deriv E 0))
      rcases hbuv n with he | he
      · rw [he]
        exact hn
      · rw [he]
        exact hn'
    · filter_upwards [huX,hvX] with n hn hn'
      rcases hbuv n with he | he
      · rw [he]
        exact hn
      · rw [he]
        exact hn'
  exact ⟨h,fun b hb m hm => (fit b hb m hm).1,fun b hb m hm => (fit b hb m hm).2⟩

/-- The two changes on the small ball and the ordinary larger-strength
comparison use the same centre at each marked date. -/
def ResponseStrengthFit (w : Field x) (e : Canonical.Background x) (f : Factors x)
    (S : Sectors x.H) (a : TestsAtMarks) : Prop :=
  ∀ L, Tendsto L atTop atTop → ∃ r Y, ResponseJetBall e a L r Y ∧
    ResponseOuter w e a L Y ∧ ∃ K ≥ (0 : ℝ), ResponseChanges w f S a L r K Y

theorem ResponseStrengthFit.frames (h : ResponseStrengthFit w e f S a)
    (hF : x.F = S.fock c.hbar) (hAssigned : Assigned x f)
    {win : Canonical.RadialDelay.Windows} (hClock : ResponseSoftClock f S win.stage) :
    ResponseFrames w e f S a := by
  intro L hL
  obtain ⟨r,Y,hBall,hOuter,K,hK,hChanges⟩ := h L hL
  exact ⟨r,Y,hBall.centres hF hAssigned (win := win) hClock hK hChanges hOuter hL,K,hK,hChanges⟩

end QG.Scalar.Fields
