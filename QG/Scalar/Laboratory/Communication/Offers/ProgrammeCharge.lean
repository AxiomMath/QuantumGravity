import QG.Scalar.Laboratory.Communication.Controllers.ChargeAllowance
import QG.Scalar.Laboratory.Communication.Offers.ProgrammeCosts

/-! Charge bounds on all reduced presentations of the signed programme. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Recognition
open ScalarModel.Lab (Compared Dials Opening Pilot)
open Canonical.Timing (ComparedTrial Fresh StockBand lowColumn lowWait)

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι} {j q m : ℕ} {ε D K r : ℝ} {U : StockBand A j ε}
  {V : Set (Op x.H)} {ρ τ : State x.H}

/-- The charge radius is shared by the bare stock, the main openings,
and every trial whose number of register inputs fits the flag allowance. -/
structure ProgrammeCharge (U : StockBand A j ε) (V : Set (Op x.H))
    (ρ : State x.H) (r : ℝ) : Prop where
  before : ∀ {t a : ℝ}, t ≤ 4 * physicalS j → a ∈ Icc (-physicalS j) t →
    ∀ {σ : State x.H}, Reduced (waitMap x ((a + physicalS j) * c.length)) ρ σ →
    chargeError x σ (c.mass * baseMass j, 0) r
  main : ∀ {L : Pilot ι} {W : Dials A L} {o : Opening A} {n : ℕ} {tag : ℤ} {t stop : ℝ}
    (M : Compared U.D o W n (physicalS j) tag t),
    t ∈ Icc (-physicalS j) stop → stop ≤ 4 * physicalS j →
    (∀ l f, M.row l f ∈ V) →
    ∀ {a : ℝ}, a ∈ Icc t stop →
    ∀ {input : State (Register ScalarModel.Lab.Letter)} {σ : State x.H},
      Reduced (waitMap x ((t + physicalS j) * c.length)) ρ o.supply.stock →
      Reduced (o.localOutput (a-t)) input σ →
      chargeError x σ (c.mass * baseMass j, 0) r
  trial : ∀ {β : Type} [Fintype β] {press : β → (ι → ℕ) → ι → ℕ}
    {L : Pilot ι} {W : Dials A L} {o : Fresh A press} {n : ℕ} {tag : ℤ} {t stop : ℝ}
    (M : ComparedTrial U.D o W n (physicalS j) tag t),
    Fintype.card β ≤ Fintype.card ScalarModel.Lab.Flag →
    t ∈ Icc (-physicalS j) stop → stop ≤ 4 * physicalS j →
    (∀ l f, M.row l f ∈ V) →
    ∀ {a : ℝ}, a ∈ Icc t stop →
    ∀ {input : State (Register β)} {σ : State x.H},
      Reduced (waitMap x ((t + physicalS j) * c.length)) ρ o.supply.stock →
      Reduced (o.output (a-t)) input σ →
      chargeError x σ (c.mass * baseMass j, 0) r

/-- On a fixed band, the radial estimates of the identity and single
rows supply the remaining hypotheses of the signed charge estimates. -/
theorem ProgrammeCosts.charge (hCost : ProgrammeCosts U q V ρ τ) (hj : 2 ≤ j)
    (hm : m ≤ q) (hD : 0 ≤ D) (hResidual : ChargeResidualBound x m K)
    (hRadial : ∀ Q ∈ returns V, ∀ t ∈ Icc (-physicalS j) (4 * physicalS j),
      ∀ h, |h| ≤ 5 * physicalS j → ProjectedRadialBudget U (afterRow U τ Q t h) D)
    (hBare : costChargeBudget U q 1 D K ≤ r^2)
    (hFlagged : ∀ {β : Type} [Fintype β], Fintype.card β ≤ Fintype.card ScalarModel.Lab.Flag →
      (Fintype.card β : ℝ) * (costChargeBudget U q 1 D K + costChargeBudget U q 1 D K) ≤ r^2) :
    ProgrammeCharge U V ρ r := by
  have hS : 0 ≤ physicalS j := by unfold physicalS; positivity
  have hOpen {t stop a : ℝ} (ht : t ∈ Icc (-physicalS j) stop)
      (hStop : stop ≤ 4 * physicalS j) (ha : a ∈ Icc t stop) (Q : Op x.H) (hQ : Q ∈ V) :
      ProjectedRadialBudget U (fun i X => lowWait U X (a-t) (Q (lowColumn U τ t i X))) D :=
    hRadial Q (.inr (.inl hQ)) t ⟨ht.1, ht.2.trans hStop⟩ (a-t)
      (abs_le.mpr ⟨by linarith only [ha.1, hS], by linarith only [ht.1, ha.2, hStop]⟩)
  refine ⟨?_, ?_, ?_⟩
  · intro t a ht ha σ hOut
    have hMomentum := hRadial 1 (mem_insert _ _) a ⟨ha.1, ha.2.trans ht⟩ 0
      (by simpa only [abs_zero] using mul_nonneg (by norm_num) hS)
    rw [afterRow_one] at hMomentum
    exact before_chargeError_of_costThrough U hj hm hD hResidual (hCost.before t ht)
      ha hOut hMomentum hBare
  · intro L W o n tag t stop M ht hStop hRows a ha input σ hStock hOut
    have hCard : Fintype.card ScalarModel.Lab.Letter ≤ Fintype.card ScalarModel.Lab.Flag := by
      rw [show Fintype.card ScalarModel.Lab.Flag = Fintype.card ScalarModel.Lab.Letter + 1 from Fintype.card_option]
      exact Nat.le_succ _
    exact operated_chargeError_of_costThrough U hj hm hD hD hResidual
      (hCost.main M ht hStop hRows) ha hStock hOut
      (fun d l => by simpa only [ite_self] using hOpen ht hStop ha _ (hRows l (if d then some l else none)))
      (hFlagged hCard)
  · intro β _ press L W o n tag t stop M hCard ht hStop hRows a ha input σ hStock hOut
    exact trialOperated_chargeError_of_costThrough U hj hm hD hD hResidual
      (hCost.trial M ht hStop hRows) ha hStock hOut
      (fun d l => by simpa only [ite_self] using hOpen ht hStop ha _ (hRows l (if d then some l else none)))
      (hFlagged hCard)

/-- The radial target is fixed before the dyad and the stock. For the
same programme costs it gives the desired radius at every reduced output. -/
theorem eventually_programmeCharge {c : Constants} {x : Realized c}
    (q m : ℕ) (hq : 2 ≤ q) (hm : m ≤ q) (K ε : ℝ) (hε : 0 < ε)
    (hResidual : ChargeResidualBound x m K) :
    ∃ D > (0 : ℝ), ∀ᶠ j : ℕ in atTop,
      ∀ {w : Field x} {ι : Type} {A : OscFrame w ι} {ε₀ : ℝ} (U : StockBand A j ε₀),
        ‖U.kernel‖ ≤ (j : ℝ) →
        ∀ {V : Set (Op x.H)} {ρ τ : State x.H}, ProgrammeCosts U q V ρ τ →
        (∀ Q ∈ returns V, ∀ t ∈ Icc (-physicalS j) (4 * physicalS j),
          ∀ h, |h| ≤ 5 * physicalS j → ProjectedRadialBudget U (afterRow U τ Q t h) D) →
        ProgrammeCharge U V ρ (ε/4*c.mass) := by
  obtain ⟨D, hD, h⟩ := eventually_chargeAllowance (x := x) q hq K ε hε
  refine ⟨D, hD, ?_⟩
  filter_upwards [h] with j hStage
  intro w ι A ε₀ U hKernel V ρ τ hCost hRadial
  obtain ⟨hBare,hFlagged⟩ := hStage.2 U hKernel
  exact hCost.charge hStage.1 hm hD.le hResidual hRadial hBare hFlagged

end QG.Scalar.Measurements.Laboratory
