import QG.Scalar.Fields.Newton.Readings.HighFreeMotion
import QG.Scalar.Fields.Newton.Evolution.HighInactiveFlight
import QG.Scalar.Fields.Newton.Evolution.HighInactiveGraph
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadEntryFlight

/-! Both signs of the installed radial wait in the high angular miss.
The broad comparison and the corrected joint columns use the same free flight. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical QG.Scalar.Dynamics.Radiation
open RadialRegistration (base before)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open private high_inactive_events high_inactive_radius from QG.Scalar.Fields.Newton.Evolution.HighInactiveGraph
open private lowerClock_freeUnitary from QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

private theorem high_inactive_return {H : Hilbert} (U V : Unitary H H)
    {u z : H.E} {l K D T : ℝ} {k : ℕ}
    (hl : 0 < l) (hLarge : 2+2*K*|T| ≤ l) (hD : 0 ≤ D)
    (hNear : ‖u-z‖ ≤ (l^(k+1))⁻¹*D)
    (hWait : ‖U z-V z‖ ≤ K*|l*T| * (l^(k+2))⁻¹*(2*D)) :
    ‖U u-V u‖ ≤ (l^k)⁻¹*D := by
  have h₁ : ‖U u-U z‖ ≤ (l^(k+1))⁻¹*D := by rw [← map_sub,U.norm_map]; exact hNear
  have h₂ : ‖V z-V u‖ ≤ (l^(k+1))⁻¹*D := by
    rw [norm_sub_rev,← map_sub,V.norm_map]
    exact hNear
  calc
    _ ≤ ‖U u-U z‖ + (‖U z-V z‖ + ‖V z-V u‖) :=
      (norm_sub_le_norm_sub_add_norm_sub _ (U z) _).trans
        (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ (V z) _))
    _ ≤ (l^(k+1))⁻¹*D + (K*|l*T| * (l^(k+2))⁻¹*(2*D) + (l^(k+1))⁻¹*D) :=
      add_le_add h₁ (add_le_add hWait h₂)
    _ = (2+2*K*|T|) * ((l^(k+1))⁻¹*D) := by
      rw [abs_mul,abs_of_pos hl,show k+2 = (k+1)+1 by omega,pow_succ _ (k+1)]
      field_simp
      ring
    _ ≤ l * ((l^(k+1))⁻¹*D) := mul_le_mul_of_nonneg_right hLarge (by positivity)
    _ = _ := by rw [pow_succ]; field_simp

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    {σ : Comparison completedHilbert} {pack : Packets (before c σ)} {F : Factors (before c σ)}
    (R₀ : RadialProduct.Data pack A F)

include trial in
/-- On a broad ball the physical wait at laboratory time LT agrees
with the free wait to every inverse power, for every real T. -/
theorem high_inactive_wait (hFlat : R₀.upper.fit.flat = S.fit.flat)
    (hW : R₀.d.windows = S.design.windows)
    {L R D : ℕ → ℝ} {v : ℕ → completedHilbert.E} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : BroadLabels c L y)
    (hI : BroadIntervals c S.design.windows L y) (h : BroadInputs (base c) L R D v)
    (T : ℝ) (k : ℕ) :
    ∀ᶠ n in atTop, let d := L n * xNorm 0 (y n)^2
      let u : (before c σ).H.E :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
      L n^(99/100:ℝ)/4 ≤ d → d - ‖L n • flux (y n)‖ ≤ L n^(95/100:ℝ) →
      ‖pulseRadialWait F (L n*T) u - (before c σ).F.free (L n*T) u‖ ≤ (L n^k)⁻¹ * D n := by
  obtain ⟨K,hK,hFlight⟩ := high_inactive_flight R₀ (2*(k+2))
  filter_upwards [high_inactive_cut S trial hL hy hI h (k+1), h.1,
    hL.eventually high_inactive_radius, hL.eventually_gt_atTop 0,
    hL.eventually_ge_atTop (2+2*K*|T|)] with n cut hv radius hl hLarge
  intro d u hd hGap
  have hD := (norm_nonneg _).trans hv.2.2
  obtain ⟨hd₀,hInv⟩ := radius d hd
  obtain ⟨z,hNear,hzN,hzA,hzB,hzW⟩ := cut hd hGap
  rw [← hW] at hzW
  have hWait := hFlight d hd₀ z (high_inactive_events S R₀ hFlat hzA) hzB hzW (L n*T)
  apply high_inactive_return (pulseRadialWait F (L n*T))
    (lowerClock_freeUnitary (before c σ) (L n*T)) hl hLarge hD hNear
  exact hWait.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hInv (k+2)) (by positivity))
    hzN (norm_nonneg _) (by positivity))

include trial in
/-- The exit uses the transported incident amplitude, without a
change of operating data or a correction to the joint columns. -/
theorem high_inactive_motion (hFlat : R₀.upper.fit.flat = S.fit.flat)
    (hW : R₀.d.windows = S.design.windows)
    {L b : ℕ → ℝ} {x : ℕ → Amp} (hL : Tendsto L atTop atTop)
    (hb : Tendsto b atTop (𝓝 0)) (hx : BroadEntry c L b x)
    (hGap : ∀ᶠ n in atTop, let y := toEnergy c (x n)
      let d := L n * xNorm 0 y^2
      L n^(99/100:ℝ)/4 ≤ d ∧ d - ‖L n • flux y‖ ≤ L n^(95/100:ℝ)) (T : ℝ) :
    BroadMotion (before c σ) completedSectors L (broadFrameLabel c L x)
      (broadFrameLabel c L (fun n => freeFlight T (x n)))
      (fun n => pulseRadialWait F (L n*T)) := by
  obtain ⟨hy,hI⟩ := hx.labels hL hb S.design.windows
  apply high_free_motion (σ := σ) hL _ T
  intro φ hφ R D v hv k
  have hWait := high_inactive_wait S trial R₀ hFlat hW (hL.comp hφ)
    (hy.comp hφ) (hI.comp hφ) hv T k
  filter_upwards [hWait,hφ.eventually hGap,hφ.eventually hy.centre.valid,
    (hL.comp hφ).eventually_gt_atTop 0] with n wait hGap ha hl
  intro entry exit moved free
  let l := L (φ n)
  let a := broadFrameLabel c L x (φ n)
  let U := pulseRadialWait F (l*T)
  let V := (completedSectors.fock c.hbar).free
  have hFree : exit free = V (l*T) (entry (v n)) := by
    unfold exit
    rw [broad_frame_flight]
    change completedSectors.scaling l (completedSectors.displacement (freeFlight T a)
      (V T (v n))) = V (l*T) (completedSectors.scaling l (completedSectors.displacement a (v n)))
    unfold V
    rw [completedSectors.free_scaling c.quantum (show 0 < l from hl),
      completedSectors.free_displacement c.quantum T (show Amplitude a from ha)]
  have he : exit moved = U (entry (v n)) := exit.apply_symm_apply _
  let E : Unitary completedHilbert completedHilbert := exit
  rw [← E.norm_map (moved-free), map_sub]
  change ‖exit moved - exit free‖ ≤ _
  rw [he,hFree]
  exact wait hGap.1 hGap.2

end QG.Scalar.Fields
