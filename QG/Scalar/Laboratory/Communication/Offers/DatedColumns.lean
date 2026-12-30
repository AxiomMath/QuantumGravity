import QG.Scalar.Laboratory.Communication.Offers.PilotOffer
import QG.Scalar.Laboratory.Communication.Offers.DatedOfferCover
import QG.Scalar.Laboratory.Communication.Offers.TrialEntry

/-! The physical columns at a fixed reading date use one normalized
vacant state for every input letter and both retained flags. -/

noncomputable section

open Set
open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {n : ℕ}
  {A : OscFrame w (StageIndex n)} {β : Type}

def DatedBefore (D : Ordinary A) (j : ℕ) (y : Means (StageIndex n))
    (J : Unitary x.H x.H) (G : ℝ → Unitary x.H x.H) (ρ : State x.H) (a δ : ℝ) : Prop :=
  ∃ σ : State x.H, (∀ i, σ.vec i ∈ range (D.V 0)) ∧
    centreColumnError (bareColumn ρ j a)
      (fun i => J (x.F.D (datedPilotLabel A y (a / physicalS j)) (G (a / physicalS j) (σ.vec i)))) ≤
        ENNReal.ofReal (clockProjectionBudget n 32 δ)

def DatedBranches (D : Ordinary A) (j : ℕ) (y : Means (StageIndex n))
    (J : Unitary x.H x.H) (G : ℝ → Unitary x.H x.H) (ρ : State x.H) (t a δ : ℝ)
    (enabled : Bool) (write : β → Iso x.H x.H) (row : β → Option β → Op x.H) : Prop :=
  ∃ σ : State x.H, (∀ i, σ.vec i ∈ range (D.V 0)) ∧
    ∀ l (accept : Bool), let f := if accept then none else some l
      centreColumnError (fun i => x.wait (c.length * (a - t)) (row l f (bareColumn ρ j t i)))
        (fun i => J (x.F.D (datedPilotLabel A y (a / physicalS j))
          (trialColumnAt G (physicalS j) t a (idealPilotRow enabled (write l) l (σ.vec i) f)))) ≤
            ENNReal.ofReal (clockProjectionBudget n 32 δ)

end QG.Scalar.Measurements.Laboratory
