import QG.Scalar.Laboratory.Newton.Probes.NewtonHitEntry
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitExit
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitPositive
import QG.Scalar.Laboratory.Newton.Shear.NewtonTurnFlight

/-! Both fitted positions on the very points of the global flight.
The terminal neighbourhood is fixed before requesting a trajectory. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K H : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {D : Bool → NewtonLocalGroup c} {A : Shear c} {a : ℝ} {O : ℕ → Op completedHilbert}

/-- One compact energy set bounds the last middle label uniformly.
Shrinking the requested terminal tolerance preserves the same path
and pays both local position tests on its actual fitted endpoints. -/
theorem NewtonTurnFlight.toPath {z : Label} {target : Amp} {t : ℝ}
    (flight : NewtonTurnFlight s visible stage K H near A a O z target t)
    (fitted : NewtonHitFitted s visible first stage K near D A)
    (hz : 0 < normAmp (energyData c z)) (ht : SmoothEnergy target)
    (hp : 0 < normAmp target) :
    NewtonTurnPath s visible first stage K H near D A a O z target t := by
  obtain ⟨P,hP,hCompact,paths⟩ := flight
  obtain ⟨T,hT⟩ := hCompact.isBounded.exists_norm_le
  obtain ⟨η₀,hη₀,exit⟩ := fitted.exit ht hp
  refine ⟨P,hP,hCompact,?_⟩
  intro ρ hρ η hη
  obtain ⟨p,hp,b,hb,Q,hQ,motion⟩ := paths ρ hρ (min η η₀) (lt_min hη hη₀)
  refine ⟨p,hp,b,hb,Q,hQ,?_⟩
  filter_upwards [motion,fitted.entry hz hp hb,exit hQ (sq_nonneg (T+ρ)) hb]
    with L move start finish hL
  obtain ⟨f,Y,M,hY,hAmp,hClose,hSize,hNorm,hM,hExp,forward,middle,reverse⟩ := move hL
  have hEnd : normAmp (toEnergy c (f t))^2 ≤ (T+ρ)^2 := by
    obtain ⟨he,⟨u,hu,hNear⟩,_⟩ := middle.2.2 t right_mem_uIcc
    apply pow_le_pow_left₀ (Real.sqrt_nonneg _)
    change normAmp (toEnergy c (f t)) ≤ T + ρ
    rw [← ampLp_norm he]
    refine (norm_le_insert' _ (ampLp u)).trans (add_le_add (hT _ (mem_image_of_mem _ hu)) ?_)
    rw [← ampLp_sub he (hP u hu).1,ampLp_norm (amplitude_sub he (hP u hu).1)]
    exact hNear
  obtain ⟨hFit,hNear⟩ := le_min_iff.mp hClose
  exact ⟨f,Y,M,hY,hAmp,hFit,hSize,hNorm,hM,hExp,forward,middle,reverse,
    start hL forward,finish hL hY hAmp hNear hSize hNorm reverse hEnd⟩

/-- All seven probes use the same position floor. The evolution
itself gives the two nonzero energy targets at small strengths. -/
theorem NewtonHitFitted.trials (fitted : NewtonHitFitted s visible first stage K near D A)
    {C : Chart c} {e : Canonical.Evolution C} {T : History → Tangent} {δ : ℝ}
    (flights : NewtonTrialFits e T δ (fun z _ t => z ≠ 0 →
      NewtonTurnFlight s visible stage K H near A a O z (e.flow (energyData c z) t) t)) :
    NewtonTrialFits e T δ (fun z _ t => z ≠ 0 →
      NewtonTurnPath s visible first stage K H near D A a O z (e.flow (energyData c z) t) t) := by
  intro p q f E hCal
  filter_upwards [flights p q f E hCal, newton_hit_positive e T δ p q f E hCal]
    with y flight positive ha ht z h trial entrance hz
  obtain ⟨hStart,smooth,hEnd⟩ := positive ha ht z h trial entrance
  exact (flight ha ht z h trial entrance hz).toPath fitted hStart smooth hEnd

end QG.Scalar.Laboratory
