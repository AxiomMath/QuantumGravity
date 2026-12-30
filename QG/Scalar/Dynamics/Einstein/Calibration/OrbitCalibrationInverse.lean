import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationLineLimit
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationReference
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationReferenceCompact
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationFamilyEntrance

/-! `sp:I:qu:cal-convergence` and `sp:II:qu:calibration`. The two physical arcs compare to
their own masked lines. Their combined displacement removes the uncut Einstein shear in the
energy norm. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open Scattering Scattering.ParticleCalibration
open Canonical.RadialDelay (Windows)
open QG.Scalar.Geometry (lower_X xNorm_add_le AmpCore)
open QG.Scalar.Geometry.Dirichlet (x_sub amplitude_norm_of_order xNorm_zero_eq_normAmp)
open QG.Scalar.Laboratory (newtonStrongCentre newton_strong_centre newton_energy_label newtonWindowCost)
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {w : ℕ → ℝ} {hw : ∀ j, 0 < w j} {c : Constants}
    {W : Windows} {first i : ℕ} {start D : ℝ} {L : ℕ → ℝ}

open OrbitBank

theorem OrbitWidths.inverse (h : OrbitWidths c hw)
    (cal : Calibration c W start D first (einsteinTable c w hw))
    (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n)
    {r : ℝ} (hr : Small c r) {p : ℕ → Amp} {v : Amp} {y z : ℕ → ℝ → Amp}
    (hp : OrbitCalibrationPoint c L p) (hv : AmpCore c v)
    (hSize : xNorm 6 v ≤ (orbit_reference_small c hr.pos).choose)
    (hClose : Tendsto (fun n => xNorm 2 (toEnergy c (p n) - newtonStrongCentre c v)) atTop (𝓝 0))
    (hy : Family (row W first 0 hw hl) c (r/2) (fun n => toEnergy c (p n)) y)
    (hz : Family (row W first 1 hw hl) c r (fun n => y n (-1)) z) :
    Tendsto (fun n => normAmp (z n (-1) - v)) atTop (𝓝 0) := by
  let a := newtonStrongCentre c v
  let M (i n : ℕ) := OrbitMask.bank W first i (hl n)
  let u (i n : ℕ) := orbitCorrection c (M i n) v
  have hA : X 2 a := ((newton_strong_centre c).choose_spec.2 (hv.1 2)).1
  have hU (i n : ℕ) : X 2 (u i n) := orbit_correction_X c _ _
  have hCap (n : ℕ) := (orbit_reference_small c hr.pos).choose_spec.2 (hv.1 6) hSize (M 0 n) (M 1 n)
  have h₀ : Tendsto (fun n => normAmp (toEnergy c (p n) - a)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => ?_) hClose
    have hX := (newton_energy_label c 2 (hp.entry.input.valid n) (hp.entry.input.weighted n 3)).1
    exact (amplitude_norm_of_order (x_sub hX hA)).2
  have h₁ : Tendsto (fun n => normAmp (y n (-1) - (a - u 0 n))) atTop (𝓝 0) :=
    h.line_limit cal hL hl hr (half_le_self hr.pos.le) hy (fun _ => hA) h₀ v
      (fun n => orbit_correction_centre c (M 0 n) (hv.1 2)) (fun n => (hCap n).1)
      (fun φ hφ _ ht => orbit_reference_first_subsequence c W first (hv.1 2)
        (fun n => hl (φ n)) (hL.comp hφ) ht)
  have h₂ : Tendsto (fun n => normAmp (z n (-1) - (a - u 0 n - u 1 n))) atTop (𝓝 0) :=
    h.line_limit cal hL hl hr le_rfl hz (fun n => x_sub hA (hU 0 n)) h₁ v
      (fun n => orbit_correction_sub c (M 0 n) (M 1 n) (hv.1 2)) (fun n => (hCap n).2)
      (fun φ hφ _ ht => orbit_reference_second_subsequence c W first (hv.1 2)
        (fun n => hl (φ n)) (hL.comp hφ) ht)
  have hSum := h₂.add (orbit_correction_bank_limit c W first (hv.1 2) hl hL)
  rw [add_zero] at hSum
  refine squeeze_zero' (.of_forall fun _ => Real.sqrt_nonneg _) ?_ hSum
  filter_upwards [hz.flow] with n hn
  have hB := x_sub (x_sub hA (hU 0 n)) (hU 1 n)
  have hDiff := x_sub hB (hv.1 2)
  have hNorm := xNorm_add_le (x_sub (lower_X (by decide : 0 ≤ 2) (hn.order (-1) 2).1).1
    (lower_X (by decide) hB).1) (lower_X (by decide : 0 ≤ 2) hDiff).1
  rw [sub_add_sub_cancel,xNorm_zero_eq_normAmp,xNorm_zero_eq_normAmp,
    xNorm_zero_eq_normAmp] at hNorm
  exact hNorm.trans (add_le_add le_rfl (amplitude_norm_of_order hDiff).2)

/-- Select the common small radius and width thresholds before the
window tests. Wider localizations at any stage preserve this result. -/
theorem orbit_calibration_limit (c : Constants) :
    ∃ δ > (0:ℝ), ∃ b : ℕ → ℝ, (∀ j : ℕ, (j:ℝ)+1 ≤ b j) ∧
      ∀ {w : ℕ → ℝ} (hw : ∀ j, 0 < w j), (∀ j, b j ≤ w j) →
      ∀ {W : Windows} {start D : ℝ} {first : ℕ},
      Calibration c W start D first (einsteinTable c w hw) →
      ∀ {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {power : ℕ},
      WindowTests E (newtonWindowCost cost rate) W power →
      (∀ᶠ j in atTop, highStageRate old (orbitCalibrationCost c hw) j ≤ |rate j|) →
      ∀ ρ ≤ δ, OrbitCalibrationLimit W first (einsteinTable c w hw) ρ := by
  obtain ⟨r,hr,hr'⟩ := two_small c
  obtain ⟨d,hd,hEntry⟩ := entrance c hr.pos
  obtain ⟨b,hb,hWidth⟩ := orbit_width_threshold c
  have hRef := (orbit_reference_small c hr.pos).choose_spec.1
  refine ⟨min d _,lt_min hd hRef,b,hb,?_⟩
  intro w hw hPaid W start D first cal E cost rate old power windows price ρ hρ L p v hL hl hp hv hSize _ hClose
  obtain ⟨hIn,hSmall⟩ := le_min_iff.mp (hSize.trans hρ)
  obtain ⟨y,z,hy,hz,h₀,h₁⟩ := two_families cal windows price hL hl hp hr hr' (hEntry hp hv hIn hClose)
  exact ⟨_,_,h₀,h₁,(hWidth w hw hPaid).inverse cal hL hl hr hp hv hSmall hClose hy hz⟩

end QG.Scalar.Dynamics.Einstein
