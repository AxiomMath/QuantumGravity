import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponsePhaseJets
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseShortValue
import QG.Scalar.Dynamics.Einstein.Response.ResponseBroadLow

/-! `sp:II:dy:ideal` and `sp:II:small-columns`. Restrict the differentiated comparison to
one slow ball. Match the phase at its positive endpoint and use the wider, undifferentiated
comparison outside the ball. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {A : Shear c} {S : Sectors x.H} {B : WhiteBasis} {U V : Unitary x.H x.H}
    {e : Canonical.Background x} {a : TestsAtMarks}

/-- The fitted inner changes and their third derivatives are tested
only at strengths inside a shrinking ball with subpower reciprocal. -/
def ResponseShort (x : Realized c) (A : Shear c) (S : Sectors x.H)
    (U : Unitary x.H x.H) (a : TestsAtMarks) : Prop :=
  ∀ L, Tendsto L atTop atTop → ∃ r Y, ResponseControlBall a L r Y ∧
    ∃ K ≥ (0:ℝ), ResponseRotations x A S U a L r K Y

theorem ResponseShort.low (short : ResponseShort x A S U a)
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    (hAssigned : Assigned x f) (hBounds : Canonical.FactorBounds f)
    {J₀ : ℝ} (hJ₀ : 0 < J₀) (hLow : NewtonLowSquare f S J₀)
    (hReg : f.regular = U.trans V)
    (hV : GraphControl x.F.energy V) (hV' : GraphControl x.F.energy V.symm)
    {win : Canonical.RadialDelay.Windows} (hFix : PowerPlacementFix x win V)
    (hClock : ResponseSoftClock f S win.stage)
    (hJ : ComovingPrice x x.J) (hJ' : ComovingPrice x x.J.symm) (hw : ComovingWaits x)
    (ha : FixedList a)
    (broad : ∀ L, Tendsto L atTop atTop → ResponseBroadPhase w e a L) :
    ResponseLowPrice w e a := by
  apply response_low_of_broad w e A S B hx hF hJ' hw a
  intro L hL
  obtain ⟨r,Y,ball,K,hK,rot⟩ := short L hL
  obtain ⟨r',hr',lim,slow,le,changes⟩ := rot.short_changes (w := w) hx hF hAssigned hBounds
    hJ₀ hLow hReg hV hV' hFix ball.positive ball.shrinks ball.slow hL hK
  obtain ⟨ε,hε,clock⟩ := hClock
  obtain ⟨q,hq,limq,slowq,hqr,stage⟩ := response_shrink_radius hr' lim slow hL win hK hε
  have signal : SmallSignal L q := ⟨hL,tendsto_nhdsWithin_iff.mpr
    ⟨limq,hq.mono fun _ hn => hn.ne'⟩⟩
  have one : ∀ᶠ n in atTop, 1 ≤ (1:ℝ) ∧ 1 ≤ (L n)^(2/3:ℝ) :=
    (hL.eventually_ge_atTop 1).mono fun _ hn => ⟨le_rfl,Real.one_le_rpow hn (by norm_num)⟩
  have atRadius : ∀ᶠ n in atTop, |q n| ≤ q n := hq.mono fun _ hn => (abs_of_pos hn).le
  have value := response_short_value hx hF hJ' signal one
    (changes.path hF hAssigned clock hqr stage hL one atRadius)
  have inside {t : ℕ → ℝ} (h : ∀ᶠ n in atTop, |t n| ≤ q n) : ∀ᶠ n in atTop, |t n| ≤ r n :=
    h.mono fun n hn => hn.trans ((hqr n).trans (le n))
  have jets := ball.phase_jets rot (broad L hL) signal slowq (inside atRadius) value
  refine ⟨broad L hL,q,hq,limq,slowq,?_⟩
  intro u hu huq
  have hJets := jets u hu (inside huq)
  obtain ⟨M,hM,op⟩ := response_operated_of_steps w (responseFreeWait f) a ha hx hF
    hAssigned hBounds hJ hJ' hL hJets (by
      intro R hR t ht mark hm
      apply changes.path hF hAssigned clock hqr stage hL hR _ mark hm
      filter_upwards [huq] with n hn
      rw [abs_mul,abs_of_nonneg (ht n).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (ht n).2).trans hn)
  exact ⟨_,M,hJets,hM,op⟩

end QG.Scalar.Fields
