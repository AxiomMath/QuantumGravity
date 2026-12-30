import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialArc
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadTrialEnergy
import QG.Scalar.Geometry.Flow.WordNorm

/-! Transfer of the incident gap along a conserved signed trial arc. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral QG.Scalar.Laboratory
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)

set_option autoImplicit false

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)

/-- Conservation of the scalar and flux transfers the incident gap to the
same finite list at every point of the signed segment. -/
theorem broad_trial_gap_transfer {L b : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ}
    {y g : ℕ → ℝ → Amp} {t : ℝ}
    (hs : SmallSignal L b)
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    (arc : BroadTrialArc S trial L b x B y g t)
    (hCons : ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) t,
      broadTrialEnergy S trial (L n) (y n s) = broadTrialEnergy S trial (L n) (y n 0) ∧
        flux (y n s) = flux (y n 0))
    (hGap : ∀ᶠ n in atTop, let y := toEnergy c (x n)
      ‖L n • flux y‖ + 2*(L n)^(9/10:ℝ) ≤ L n*xNorm 0 y^2 +
        L n * (∑ i ∈ B n, newtonSignedValue S.design trial.stages (toAmp c y) (L n) i)) :
    ∀ᶠ n in atTop, ∀ q ∈ uIcc 0 t, ‖L n • flux (y n q)‖ + 2*(L n)^(9/10:ℝ) ≤
      L n*xNorm 0 (y n q)^2 + L n *
        (∑ i ∈ B n, newtonSignedValue S.design trial.stages (toAmp c (y n q)) (L n) i) := by
  filter_upwards [hs.1.eventually_gt_atTop (0 : ℝ), hFloor, hLive, arc.path, arc.initial, hCons, hGap]
    with n hL hFn hBn hPath hInit hCn hGn
  intro q hq
  have hd : 0 < L n * xNorm 0 (toEnergy c (x n))^2 :=
    (Real.rpow_pos_of_pos hL _).trans_le hFn.2
  have hEnergy (s : ℝ) : broadTrialEnergy S trial (L n) (y n s) =
      xNorm 0 (y n s)^2 +
        ∑ i ∈ B n, newtonSignedValue S.design trial.stages (toAmp c (y n s)) (L n) i := by
    rw [xNorm_zero_eq_normAmp]
    exact broad_trial_energy_live S trial hL.le hd hBn (hPath s).2.2
  obtain ⟨hScalar, hFlux⟩ := hCn q hq
  rw [hFlux, ← mul_add, ← hEnergy q, hScalar, hEnergy 0, mul_add, hInit]
  exact hGn

end QG.Scalar.Dynamics.Radiation
