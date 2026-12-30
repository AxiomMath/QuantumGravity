import QG.Scalar.Measurements.Survey.Estimation.SurveyMoments
import QG.Scalar.Measurements.Survey.Apparatus.NativePilotStages

/-! Every presentation of the reached pilot entrance has the same survey bounds. -/

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open QG.Canonical.Stations

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : Canonical.Background x} {χ : Test} {b : ℝ} {H : Harmonics}
  {P : Prior e χ b H} {N : ℕ} {L C : ℝ}
  {k : Scale N} {C₅ : Encoder} {E : Code k C₅}

theorem stationSurveyOccupied (I : Installation w S P k E L C)
    {δ : ℝ} (sound : Sound I δ) (d : Fin 5) (β : P.box)
    (input : State k.Message) {σ : State x.H}
    (reached : Reduced (atPilot (I.pilot d) (I.write β)) input σ)
    (accurate : Accuracy (I.pilot d) β σ) :
    ∀ ρ, Reduced (atPilot (I.pilot d) (I.write β)) input ρ →
      PilotPrice (I.pilot d) ρ (stateMean (I.write β).field x.D.energy) ∧
      Accuracy (I.pilot d) β ρ ∧
      ∀ M, (I.pilot d).disk ∈ M → (I.get d).placementLoss β M ρ ≤ δ := by
  intro ρ hρ
  have hProbabilities : (I.pilot d).probability ρ = (I.pilot d).probability σ := by
    funext r
    exact congrArg Complex.re ((hρ _).trans (reached _).symm)
  refine ⟨QG.Scalar.Laboratory.NativePilotAdmission.live_price_of_sound I sound d β input hρ, ?_,
    placement_of_trial ((sound β).2 d).1 hρ⟩
  simpa only [Accuracy, PilotPlan.rms, hProbabilities] using accurate

end QG.Scalar.Measurements.Stations
