import QG.Scalar.Measurements.Survey.Estimation.PilotRefinementPhysicalRates
import QG.Scalar.Measurements.Survey.Estimation.SeedSurvey
import QG.Scalar.Measurements.Survey.Estimation.SurveyAccuracy

/-! Occupied moments, retained placement and the survey on a selected box. -/

noncomputable section
open Filter Metric Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open QG.ScalarModel.Stations (frequency)
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open Canonical.Stations
open Geometry.Dirichlet (StationaryEnergy)

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : Canonical.Background x} {χ : Test} {hχ : Completion χ}
  {b τ C : ℝ} {center : Param} {H : Harmonics}
  {P : Prior e χ b H} {N : ℕ} {L : ℝ} {T : PilotPlan w P N L C}

/-- Convert the terminal second moment on the actual record distribution
including all unsuccessful fits. -/
theorem accuracy_of_terminal_moment (T : PilotPlan w P N L C) (β : P.box) (σ : State x.H)
    {M : ℝ} (hC : Real.sqrt M ≤ C)
    (hConv : Real.sqrt M / (Real.pi * (c.G / 2)) +
      (P.center.1 + P.radius) / (Real.pi * (c.G / 2) * c.G) ≤ C)
    (hMoment : recordMoment T.records (T.probability σ) (refinementError T 2 β) 2 ≤
      M * (pilotDecay N 4)^2) :
    Accuracy T β σ := by
  apply accuracy_of_parameter_rms T β σ _ hC hConv
  change Real.sqrt (recordMoment T.records (T.probability σ) (refinementError T 2 β) 2) ≤ _
  have h₄ : pilotDecay N 4 = (N:ℝ)^(-4:ℤ) := pilotDecay_nat N 4
  refine (Real.sqrt_le_sqrt hMoment).trans_eq ?_
  rw [Real.sqrt_mul' _ (sq_nonneg _), h₄, Real.sqrt_sq (zpow_nonneg (Nat.cast_nonneg N) _)]

/-- The same trial bound holds for any representation of the occupied
state. Only the outcome probabilities enter the placement loss. -/
theorem placement_of_trial {k : Scale N} {C₅ : Encoder} {E : Code k C₅}
    {A : Slots P k} {β : P.box} {D : Reader w S A T} {W : Writer w S P A E β L C}
    {decode : TripleDecoders D E} {δ : ℝ} (trial : OnTrial D W decode δ)
    {ρ : State k.Message} {σ : State x.H} (hσ : Reduced (atPilot T W) ρ σ) :
    ∀ M, T.disk ∈ M → D.placementLoss β M σ ≤ δ := by
  intro M hd
  obtain ⟨σ',hσ',hLoss⟩ := trial.2.2.2.2.1 M hd ρ
  have he : T.probability σ = T.probability σ' := by
    funext r
    exact congrArg Complex.re ((hσ _).trans (hσ' _).symm)
  unfold Reader.placementLoss
  rw [he]
  exact hLoss

/-- On a working network the only new probabilistic input to the survey
is a second moment on the occupied marginal, with conversion slack.
The same mask bounds and state also suffice for the interior conclusion. -/
theorem SeedBox.survey_of_terminal_moment (B : SeedBox e hχ b τ center)
    (A : StationaryEnergy c) (hLift : e.lift = A.lift) (hRadius : e.radius ≤ A.radius)
    {hτ : 0 < τ}
    {V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C}
    {I : Band} {hI : I.B ≤ 7*b/8}
    (U : Network w S (B.prior hτ V I hI)) {M : ℝ}
    (hC : Real.sqrt M ≤ U.C)
    (hConv : Real.sqrt M / (Real.pi * (c.G / 2)) +
      (center.1 + B.r) / (Real.pi * (c.G / 2) * c.G) ≤ U.C)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (h : ℝ → ℝ) (m : Fin 6 → ℝ → ℝ) (K : Fin 6 → ℝ) (design : Canonical.PilotSettings.Design)
    (fit : ∀ᶠ n in atTop, ∀ L l d,
      let T := (U.system n L l).pilot d
      T.h₀ = h ∧ T.design = design ∧ Calibrated S T (ε n) ∧
        ∀ i, T.K i = K i * frequency (U.N n) i ∧ (T.arms i 0).sample = m i)
    (moment : ∀ᶠ n in atTop, ∀ L l d β ρ σ,
      let T := (U.system n L l).pilot d
      Reduced (atPilot T ((U.system n L l).write β)) ρ σ →
        recordMoment T.records (T.probability σ) (refinementError T 2 β) 2 ≤
          M * (pilotDecay (U.N n) 4)^2) :
    Survey U := by
  have occupied : ∀ᶠ n in atTop, ∀ L l d β ρ,
      let A := U.system n L l
      let T := A.pilot d
      ∃ σ, Reduced (atPilot T (A.write β)) ρ σ ∧ Accuracy T β σ ∧
        ∀ mask, T.disk ∈ mask → (A.get d).placementLoss β mask σ ≤ U.δ n := by
    filter_upwards [U.delivery,moment] with n hn hm
    intro L l d β ρ
    obtain ⟨trial,_,price⟩ := (hn L l β).2 d
    obtain ⟨σ,hσ,_⟩ := price ρ
    exact ⟨σ,hσ,accuracy_of_terminal_moment _ _ _ hC hConv (hm L l d β ρ σ hσ),
      placement_of_trial trial hσ⟩
  refine ⟨⟨ε,hε,h,m,K,design,?_⟩, B.survey_interior A hLift hRadius U ?_⟩
  · filter_upwards [fit,occupied] with n hf ho
    intro L l d
    obtain ⟨hh,hd,hcal,hk⟩ := hf L l d
    exact ⟨hh,hd,hcal,hk,ho L l d⟩
  · filter_upwards [occupied] with n ho
    intro L l d β ρ
    obtain ⟨σ,hσ,hA,_⟩ := ho L l d β ρ
    exact ⟨σ,hσ,hA⟩

end QG.Scalar.Measurements.Stations
