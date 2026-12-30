import QG.Scalar.Laboratory.Communication.WorkingSpace.FlightMonitor
import QG.Scalar.Laboratory.Communication.WorkingSpace.WorkingSpectator
import QG.Scalar.Laboratory.Communication.WorkingSpace.CentredFollows

/-! One physical spectator for all centred flights, before and after
any row. The carrier phase depends only on the read date. -/

noncomputable section

open Set
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel Canonical.Timing
open ScalarModel.Lab (centres)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι} {j : ℕ} {δ : ℝ}

def flightPhase (j : ℕ) (a : ℝ) : ℂ := cis (-baseMass j * (a + physicalS j))

theorem flightPhase_norm (j : ℕ) (a : ℝ) : ‖flightPhase j a‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

def WorkingTransfer (U : StockBand A j δ) (q : ℕ)
    (rows : Set (Op x.H)) (τ : State x.H) (G : Unitary x.H x.H)
    (R : Op U.D.rem) (B : ℝ) : Prop :=
  ∀ Q ∈ returns rows, ∀ t ∈ Icc (-physicalS j) (4 * physicalS j),
    ∀ h : ℝ, |h| ≤ 5 * physicalS j → ∀ (a : ℝ) (v : ℕ → x.H.E),
    costThrough U q a v (afterRow U τ Q t h) →
      centreColumnError v (fun i => flightPhase j a • G (workingSpectator U.D.toColumns R
        (lowWait U centres h (Q (lowWait U centres (t + physicalS j) (τ.vec i)))))) ≤
          ENNReal.ofReal B

end QG.Scalar.Measurements.Laboratory
