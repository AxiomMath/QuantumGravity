import QG.Scalar.Laboratory.Communication.Offers.PilotCommutation
import QG.Scalar.Laboratory.Communication.Offers.TrialEntry

/-! The relative gate evolution used by dated pilot comparisons. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {D : Ordinary A} {S ε : ℝ} {y : Means ι} {g : List (Step ι)}
  {slots : List (ℝ × ℝ)} {C : Canonical.Timing.Circle D S ε y g slots}

/-- The same gate evolution with the identity at its new input date. -/
def gateFromDate (G : ℝ → Unitary x.H x.H) (b u : ℝ) : Unitary x.H x.H :=
  (G b).symm.trans (G u)

theorem gateFromDate_apply (G : ℝ → Unitary x.H x.H) (b u : ℝ) (v : x.H.E) :
    gateFromDate G b u v = G u ((G b).symm v) := rfl

theorem gateFromDate_at (G : ℝ → Unitary x.H x.H) (b : ℝ) (v : x.H.E) :
    gateFromDate G b b v = v :=
  (G b).apply_symm_apply v

/-- Restarting the path leaves the original gate equation in force. -/
theorem gateDerivative_fromDate {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (b : ℝ) :
    GateDerivative C (gateFromDate G b) :=
  fun u v => hG u ((G b).symm v)

/-- At the read date the dated pilot displacement commutes with the
whole signed relative gate on the original ordinary space. -/
theorem datedPilot_trialColumnAt_commutes (C : Canonical.Timing.Circle D S ε y g slots)
    (hUse : uses C (StageParity.drive D S))
    (hSep : ∀ k : Fin g.length, QG.Scalar.Laboratory.labStepSeparated (g.get k))
    (J : Unitary x.H x.H) (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J)
    (p : Finset ι) (hSlots : ∀ k : Fin g.length, ∀ i ∈ p, i ∉ gateSlots (g.get k))
    (z : Means ι) (t a : ℝ) (hOff : ∀ i ∉ p, z i (a / S) = 0)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (v : x.H.E) :
    x.F.D (datedPilotLabel A z (a / S)) (trialColumnAt G S t a v) =
      trialColumnAt G S t a (x.F.D (datedPilotLabel A z (a / S)) v) := by
  have hComm := gateDerivative_commute_datedPilot C hUse hSep J hJ p hSlots z (a / S) hOff
    (gateDerivative_fromDate hG (t / S)) (gateFromDate_at G (t / S)) (a / S)
  exact DFunLike.congr_fun hComm.eq v

end QG.Scalar.Measurements.Laboratory
