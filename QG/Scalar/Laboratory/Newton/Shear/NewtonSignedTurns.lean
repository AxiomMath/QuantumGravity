import QG.Scalar.Integration.Propagation.RegisteredChosenTrial
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitPositive
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedMotion
import QG.Scalar.Laboratory.Newton.Flow.NewtonTrialCentres
import QG.Scalar.Laboratory.Newton.Shear.NewtonTurnArcs

/-! The seven global Newton trials on the one chosen Einstein fit.
Both exterior colour pairs may use a zero floor. The middle
trajectory supplies the variations on the actual selected rows. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {b : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ}
    (trial : ChosenTrial S.fit completedSectors b widths C)

/-- The two turns use the same endpoints as the scaled differential
equation. The line constant is fixed before asking for an accuracy. -/
def NewtonSignedTurns (s : Schedule) (visible : ℕ) (stage : ℕ → ℕ)
    (K H : Bool → ℕ → ℕ → Op completedHilbert) (near : ℕ → Op completedHilbert)
    (z : Label) (target : Amp) (t : ℝ) (Q : Set Amp) : Prop :=
  ∀ D > (0:ℝ), ∀ ρ > (0:ℝ), ∀ η > (0:ℝ), ∃ p ≥ (17:ℝ), ∃ B ≥ (0:ℝ),
  ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∃ (f : ℝ → Amp) (Y : Amp) (M : ℝ),
    X 67 Y ∧ Amplitude (toAmp c Y) ∧ xNorm 6 (Y - target) ≤ η ∧
    xNorm 67 Y ≤ B ∧ normAmp (toAmp c Y) ≤ B ∧
    0 ≤ M ∧ Real.exp (|t| * M + 1) ≤ L^(1/64:ℝ) ∧
    let θ := 1/(64*p)
    let R := L^(1/(16*p))
    let J := (1+R)^p * Real.exp (|t| * M + 1)
    let x := responseLargeKickCenterLabel (lateShear c) hL (amplitude c.hbar z)
    let y := responseLargeKickCenterLabel (lateShear c) hL (toAmp c Y)
    NewtonColourPair c s visible stage K H near false 0 L p ((1+L^θ)^p)
      ((1+L^θ)^p*L^(1/64:ℝ)) x (f 0) ∧
    NewtonSignedPath S.design trial.stages completedSectors Q D ρ L t p M J f ∧
    NewtonColourPair c s visible stage K H near true 0 L p J (J*L^(1/64:ℝ)) (f t) y

/-- The chosen stages pay the middle scalar and linear tests on all
seven sheared curves. No independent floor on a signed trajectory or
on either colour, and no choice of compact reference, is needed. -/
theorem newton_signed_trials (ha : S.blocks.a ≤ 1) (hslow : ∀ᶠ j in atTop, b j ≤ j)
    {s : Schedule} {visible : ℕ} {stage : ℕ → ℕ}
    {K H : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {F : Chart c} (e : Canonical.Evolution F) (T : History → Tangent) (δ : ℝ)
    (paths : NewtonTrialFits e T δ (fun z _ t => z ≠ 0 →
      NewtonSignedTurns S trial s visible stage K H near z (e.flow (energyData c z) t) t
        (newtonTrialCentres e z t))) :
    NewtonTrialFits e T δ (fun z _ t => z ≠ 0 →
      NewtonTurnFlight s visible stage K H near (lateShear c)
        (c.mass * S.blocks.a) (trial.stages.rows S.design) z (e.flow (energyData c z) t) t) := by
  have hb : Tendsto b atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [trial.unbounded.eventually_ge_atTop (k : ℝ)] with j hj
    exact_mod_cast hj
  have hR : 0 < Real.sqrt (c.mass * S.blocks.a) / 8 :=
    div_pos (Real.sqrt_pos.mpr trial.bounds.scale_pos) (by norm_num)
  have centres := newton_trial_centres S.design trial.stages trial.bounds trial.controls
    trial.positive ha trial.margin hb hslow trial.width completedSectors rfl e T δ hR
  intro a q g E hCal
  filter_upwards [centres a q g E hCal, paths a q g E hCal,
    newton_hit_positive e T δ a q g E hCal] with y fit arcs positive
  intro hα ht z h hz he hn
  obtain ⟨hs,smooth,hf⟩ := positive hα ht z h hz he
  obtain ⟨hQ,compact,bounds,cone⟩ := fit hα ht z h hz he
  obtain ⟨D,hD,ρ,hρ,motion⟩ := newton_signed_motion S.design trial.stages completedSectors
    trial.controls trial.positive trial.margin hb trial.width rfl hQ compact
    (fun w hw => (bounds w hw).2) cone
  refine NewtonTurnArcs.flight ?_ hQ compact hs smooth hf
  intro r hr η hη
  obtain ⟨p,hp,B,hB,late⟩ := arcs hα ht z h hz he hn D hD (min ρ r) (lt_min hρ hr) η hη
  refine ⟨p,hp,B,hB,?_⟩
  filter_upwards [late,motion] with L choose applyMotion
  intro hL
  obtain ⟨f,Y,M,hY,hAmp,hNear,hSize,hNorm,hM,hExp,entry,path,exit⟩ := choose hL
  exact ⟨f,Y,M,hY,hAmp,hNear,hSize,hNorm,hM,hExp,entry,
    applyMotion (by linarith only [hp]) path,exit⟩

end QG.Scalar.Laboratory
