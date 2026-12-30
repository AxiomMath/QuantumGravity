import QG.Scalar.Fields.Newton.Evolution.HighInactiveLimit
import QG.Scalar.Fields.Newton.Evolution.HighInactiveMotion
import QG.Scalar.Fields.Newton.Evolution.HighInactivePulse
import QG.Scalar.Geometry.Flow.TangentLaws
import QG.Scalar.Dynamics.Einstein.Response.ResponseHighWait
import QG.Scalar.Dynamics.Einstein.Response.ResponseShareLinear

/-! Einstein response on the high angular miss. The first label
vanishes almost everywhere, so the actual gradient source and both
shear drifts vanish in the physical coordinates. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology Interval

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical QG.Scalar.Dynamics.Radiation QG.Scalar.Dynamics.Einstein
open QG.Canonical.BH.RegularFlow (coordinates)
open QG.Scalar.Geometry (coordinates_zero)
open RadialRegistration (base before)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open private tangent_coordinates_congr from QG.Scalar.Geometry.Flow.TangentLaws
open private inactive_flight_ae_zero inactive_drift_ae_zero from QG.Scalar.Fields.Newton.Evolution.HighInactivePulse

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {X : Realized c}

private theorem high_zero_energy (c : Constants) {u : Amp} (hu : u =ᵐ[volume] 0) :
    toEnergy c u =ᵐ[volume] 0 := by
  filter_upwards [hu] with k hk
  simp [toEnergy,weightedAmp,hk]

private theorem high_zero_source (e : Canonical.Background X) {u : Amp} (hu : Amplitude u)
    (hW : Amplitude (weightAmp (labelWeight 3) u)) (he : u =ᵐ[volume] 0) (T : ℝ) :
    responseFlightSource e u T = 0 := by
  obtain ⟨G,hG,hGeq,_⟩ := vacuum_gradient_extension e
  have hX := (QG.Scalar.Laboratory.newton_energy_label c 2 hu hW).1
  have hRay (s : ℝ) :
      iteratedDeriv 2 (fun b : ℝ =>
        coordinates 2 (e.grad (b • freeFlight s (toEnergy c u)))) 0 = 0 := by
    rw [← vacuumGradientSecond_eq_ray e hG hGeq (freeFlight_X s hX),
      tangent_coordinates_congr 2 (inactive_flight_ae_zero s (high_zero_energy c he)), coordinates_zero]
    exact (iteratedFDeriv ℝ 2 G 0).map_coord_zero (0 : Fin 2) rfl
  simp only [responseFlightSource,hRay,map_zero,intervalIntegral.integral_zero,smul_zero]

/-- The weighted input gives the Einstein response with the exact
free exit whenever this exit is reached. -/
theorem high_inactive_response {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    {σ : Comparison completedHilbert} {pack : Packets (before c σ)} {F : Factors (before c σ)}
    (R₀ : RadialProduct.Data pack A F) (hFlat : R₀.upper.fit.flat = S.fit.flat)
    (hW : R₀.d.windows = S.design.windows) (e : Canonical.Background X)
    {δ : ℝ} (hδ : 0 < δ) {L b : ℕ → ℝ} {x v : ℕ → Amp} {u : Amp}
    (hs : SmallSignal L b) (hx : ResponseShareJet c S.design.windows δ S.blocks.a L b x u v)
    (hGap : ∀ᶠ n in atTop, let y := toEnergy c (x n)
      let d := L n * xNorm 0 y^2
      L n^(99/100:ℝ)/4 ≤ d ∧ d - ‖L n • flux y‖ ≤ L n^(95/100:ℝ))
    (T : ℝ) {P : (ℕ → Amp) → Prop} (hP : P (fun n => freeFlight T (x n))) :
    ResponseHighWait e S.design.windows δ S.blocks.a F completedSectors L b P x u T := by
  have hu := high_inactive_limit hs hδ S.blocks.a_pos hx.entry hx.linear.1 hx.linear.2 hx.first hGap
  have hSource := high_zero_source e hx.linear.1 (hx.linear.2 3) hu T
  have hDrift (l : ℝ) (hl : 1 ≤ l) : responseDriftPart c l u T = 0 := by
    have h₁ := inactive_flight_ae_zero T (inactive_drift_ae_zero (lateShear c) hl hx.linear.1 hu)
    have h₂ := inactive_drift_ae_zero (lateShear c) hl (freeFlight_valid T hx.linear.1) (inactive_flight_ae_zero T hu)
    have h₃ := h₁.sub h₂
    rw [sub_zero] at h₃
    exact (tangent_coordinates_congr 0 (high_zero_energy c h₃)).trans (coordinates_zero _)
  have hMotion := high_inactive_motion S trial R₀ hFlat hW hs.1
    (hs.2.mono_right nhdsWithin_le_nhds) hx.entry hGap T
  refine ⟨_,hP,(hx.entry.flight T).intervals,hMotion.1,?_,?_⟩
  · simp only [sub_self]
    exact broad_input_zero (fun n => broadShareCost S.design.windows δ S.blocks.a L b n * (b n)^2)
  · have h₀ : toEnergy c 0 = 0 := by funext k; simp [toEnergy,weightedAmp]
    apply tendsto_const_nhds.congr'
    filter_upwards [hs.1.eventually_ge_atTop 1] with n hn
    simp only [sub_self,smul_zero,h₀,coordinates_zero,hSource,hDrift _ hn]

end QG.Scalar.Fields
