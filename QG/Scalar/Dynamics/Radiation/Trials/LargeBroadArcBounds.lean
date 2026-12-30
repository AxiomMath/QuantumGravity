import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialArc
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadArcAt
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadPathGradient
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadArcInput
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadArcNormalized
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadLabelPrice
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadImpulseInput

/-! The signed path increment on the chosen radial bank. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral QG.Scalar.Laboratory
open Scattering.RadialRegistration (base before)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)

open Einstein MeasureTheory
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private softBall_weight_flight from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBall
open private normAmp_flight from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost

variable {L b : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ}
    {y g : ℕ → ℝ → Amp} {t : ℝ}
    {U₁ Q : ℕ → ℝ → Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))}
    (hs : SmallSignal L b) (hG : BroadTrialEstimate S trial)
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    (arc : BroadTrialArc S trial L b x B y g t)
    (h : HighExpansion c (uIcc 0 t) L y
        (fun n => (L n)⁻¹ • ∑ i ∈ B n, trial.stages.rows S.design i)
        (fun n f => ∑ i ∈ B n, newtonSignedValue S.design trial.stages f (L n) i) U₁ Q)

include hs hG hFloor hLive arc h

/-- Derivatives and smooth estimates before angular separation. They
apply also to the path used to establish separation itself. -/
theorem broad_arc_dynamics :
    let F (n : ℕ) (s : ℝ) := freeFlight (t-s) (toAmp c (y n s))
    let V (n : ℕ) (s : ℝ) := freeFlight (t-s) ((-1/c.hbar) • g n s)
    let G (n : ℕ) (s : ℝ) := freeFlight (t-s) ((-Complex.I) • toAmp c (g n s))
    (∀ᶠ n in atTop, ∀ s, Amplitude (F n s)) ∧
    (∀ᶠ n in atTop, F n 0 =ᵐ[volume] freeFlight t (x n)) ∧
    (∀ᶠ n in atTop, toAmp c (y n t) - freeFlight t (x n) =ᵐ[volume] F n t - F n 0) ∧
    (∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) t, SmoothEnergy (y n s) ∧
      BroadTrialGradient c (broadTrialEnergy S trial (L n)) (y n s)
        (y n s + (-Complex.I) • toAmp c (g n s))) ∧
    (∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) t, Amplitude (V n s) ∧
      HasDerivAt (fun r => ampLp (F n r)) (ampLp (V n s)) s ∧
      toEnergy c (V n s) =ᵐ[volume] vectorField (G n s)) ∧
    ∀ m, ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) t,
      X m (G n s) ∧ xNorm m (G n s) ≤ C * (b n)^2 := by
  intro F V G
  have hJet := h.arc_line arc.equation
  have hArc : ∀ᶠ n in atTop, ∀ s ∈ uIcc 0 t,
      BroadTrialGradient c (broadTrialEnergy S trial (L n)) (y n s)
        (y n s + (-Complex.I) • toAmp c (g n s)) ∧
      Amplitude (V n s) ∧ HasDerivAt (fun r => ampLp (F n r)) (ampLp (V n s)) s ∧
      toEnergy c (V n s) =ᵐ[volume] vectorField (G n s) := by
    filter_upwards [hJet, arc.equation, hLive, arc.path, hFloor, hs.1.eventually_gt_atTop 0]
      with n hJn hdn hLn hPn hFn hPos s hS
    obtain ⟨K, hJs⟩ := hJn s hS
    have hBank : 0 < L n * xNorm 0 (toEnergy c (x n))^2 :=
      (Real.rpow_pos_of_pos hPos _).trans_le hFn.2
    exact broad_arc_at S trial t hPos (hPn s).1
      (fun r => (arc.entry (fun _ => r)).input.valid n)
      (fun r m => (arc.entry (fun _ => r)).input.weighted n m)
      hBank hLn (hPn s).2.2 hJs (hdn s hS)
  have hAt : ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) t, SmoothEnergy (y n s) ∧
      BroadTrialGradient c (broadTrialEnergy S trial (L n)) (y n s)
        (y n s + (-Complex.I) • toAmp c (g n s)) := by
    filter_upwards [arc.path, hArc] with n hPn hAn s hS
    exact ⟨(hPn s).1, (hAn s hS).1⟩
  have hGradient := broad_path_gradient S trial (g := fun n s => (-Complex.I) • toAmp c (g n s))
    t hs hG arc.entry (arc.continuous.mono fun _ hn => hn.2) hAt
  have hBound : ∀ m, ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc 0 t,
      X m (G n s) ∧ xNorm m (G n s) ≤ C * (b n)^2 := by
    intro m
    obtain ⟨C, hC, hCn⟩ := hGradient m
    refine ⟨C, hC, hCn.mono ?_⟩
    intro n hn s hS
    obtain ⟨hX, hNorm⟩ := hn s hS
    refine ⟨freeFlight_X (t-s) hX, ?_⟩
    simpa only [G, newton_free_flight_xNorm] using hNorm
  have hF : ∀ᶠ n in atTop, ∀ s, Amplitude (F n s) :=
    arc.path.mono fun n hn s => freeFlight_valid (t-s) (hn s).2.1
  have hStart : ∀ᶠ n in atTop, F n 0 =ᵐ[volume] freeFlight t (x n) := by
    filter_upwards [arc.initial] with n hn
    dsimp only [F]
    rw [sub_zero, hn]
    exact (toAmp_toEnergy c (x n)).mono fun k hk => by
      funext i
      simp only [freeFlight, congrFun hk i]
  refine ⟨hF, hStart, ?_, hAt, hArc.mono fun _ hn s hs => (hn s hs).2, hBound⟩
  filter_upwards [hStart] with n hn
  exact hn.mono fun k hk => by
    change toAmp c (y n t) k - freeFlight t (x n) k = F n t k - F n 0 k
    rw [hk]
    simp only [F, sub_self, freeFlight_zero]

/-- The outgoing label pays the quadratic price at every order. Only
the lowest infrared weight is needed on the interaction velocity. -/
theorem broad_arc_bounds {δ : ℝ} (hx : BroadEntry c L b x)
    (hir : ∃ K ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) t,
      normAmp (weightAmp (labelWeight 0) (g n s)) ≤
        K * (broadShareCost S.design.windows δ S.blocks.a L b n * (b n)^2)) :
    let u := fun n => toAmp c (y n t) - freeFlight t (x n)
    let v := fun n => ((b n)^2)⁻¹ • u n
    MiddleInput (fun n => broadShareCost S.design.windows δ S.blocks.a L b n * (b n)^2) u ∧
    (∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, Amplitude (toAmp c (v n)) ∧ normAmp (toAmp c (v n)) ≤ C) ∧
    ∀ m, ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, xNorm m (toEnergy c (v n)) ≤ C := by
  intro u v
  let V (n : ℕ) (s : ℝ) := freeFlight (t-s) ((-1/c.hbar) • g n s)
  have hJet := h.arc_line arc.equation
  obtain ⟨hF, _, hu, _, hDeriv, hBound⟩ :=
    broad_arc_dynamics S trial hs hG hFloor hLive arc h
  have hb : ∀ᶠ n in atTop, b n ≠ 0 := hs.2.eventually self_mem_nhdsWithin
  obtain ⟨hAmp, hEnergy⟩ := broad_arc_normalized hb hF hu hDeriv hBound
  have hVelocity : ∃ K ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc 0 t,
      Amplitude (weightAmp (labelWeight 0) (V n s)) ∧
      normAmp (weightAmp (labelWeight 0) (V n s)) ≤
        K * (broadShareCost S.design.windows δ S.blocks.a L b n * (b n)^2) := by
    obtain ⟨K, hK, hKn⟩ := hir
    refine ⟨|-1/c.hbar| * K, mul_nonneg (abs_nonneg _) hK, ?_⟩
    filter_upwards [hJet, hKn] with n hJn hIRn s hS
    obtain ⟨_, hJs⟩ := hJn s hS
    have hw := hJs.weighted 0
    dsimp only [V]
    rw [softBall_weight_flight, weightAmp_real_smul]
    refine ⟨freeFlight_valid (t-s) (line_valid hw _), ?_⟩
    rw [normAmp_flight, normAmp_real_smul _ hw, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hIRn s hS) (abs_nonneg _)
  have hInfrared := broad_arc_infrared hF hu
    (hDeriv.mono fun _ hn s hS => ⟨(hn s hS).1, (hn s hS).2.1⟩) hVelocity
  have hInput : MiddleInput (fun n => |b n|) u :=
    broad_input_sub (arc.entry (fun _ => t)).input (broad_input_flight hx.input t)
  exact ⟨broad_arc_input hb hInput hInfrared hEnergy, hAmp, hEnergy⟩

end QG.Scalar.Dynamics.Radiation
