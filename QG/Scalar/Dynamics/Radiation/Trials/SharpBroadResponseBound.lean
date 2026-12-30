import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadArcBounds
import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialMotion
import QG.Scalar.Laboratory.Newton.Flow.NewtonFreeFlight
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedLabel

/-! Order-two control of the gradient residual on the chosen signed arc. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral QG.Scalar.Laboratory Einstein
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Geometry (xNorm_eq_of_ae)
open QG.Scalar.Geometry.Dirichlet (x_sub)
open private flight_congr from QG.Scalar.Fields.Returns.Closing.RareReturnWickCubicFactor

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)

/-- The rotating gradient bound controls the unrotated signed gradient
residual uniformly over the same segment. -/
theorem broad_response_bound {L b : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ}
    {z : ℕ → ℝ → Amp} {grad : ℕ → Amp → Amp} {t : ℝ}
    (hs : SmallSignal L b) (hG : BroadTrialEstimate S trial)
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    (arc : BroadTrialArc S trial L b x B z
      (fun n s => newtonSignedLabel c (grad n (z n s) - z n s)) t)
    (tangent : BroadTrialTangent S trial L B z t)
    (hg : ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) t, X 2 (grad n (z n s))) :
    ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) t,
      X 2 (grad n (z n s) - z n s) ∧ xNorm 2 (grad n (z n s) - z n s) ≤ C * (b n)^2 := by
  obtain ⟨U₁, Q, h, _⟩ := tangent
  obtain ⟨_, _, _, hAt, _, hB⟩ :=
    broad_arc_dynamics S trial hs hG hFloor hLive arc h
  obtain ⟨C, hC, hBound⟩ := hB 2
  refine ⟨C, hC, ?_⟩
  filter_upwards [hAt, hBound, hg] with n hAtn hBoundn hgn s hs₀
  let d := grad n (z n s) - z n s
  refine ⟨x_sub (hgn s hs₀) ((hAtn s hs₀).1 2), ?_⟩
  have hLabel : (-Complex.I) • toAmp c (newtonSignedLabel c d) =ᵐ[volume] d := by
    filter_upwards [toAmp_toEnergy c d] with k hk
    change (-Complex.I) • ((Real.sqrt (c.hbar * ‖k‖))⁻¹ •
      (Complex.I • (toEnergy c d) k)) = d k
    rw [smul_comm ((Real.sqrt (c.hbar * ‖k‖))⁻¹) Complex.I]
    change (-Complex.I) • (Complex.I • toAmp c (toEnergy c d) k) = d k
    rw [hk, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have hRotate := flight_congr (t-s) hLabel
  change xNorm 2 d ≤ C * (b n)^2
  rw [← newton_free_flight_xNorm 2 (t-s) d, ← xNorm_eq_of_ae 2 hRotate]
  exact (hBoundn s hs₀).2

end QG.Scalar.Dynamics.Radiation
