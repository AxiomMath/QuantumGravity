import QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchSite
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingOrdinary
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingRadialCompact
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingRadialRepair
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingSpectrumOdd
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingSpectrumRepair

/-! The two projected waves may have small radial defects at finite order. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter MeasureTheory Set ScalarModel Boson Canonical QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel.Stations (frequency)
open scoped SchwartzMap

open private ordinary_carriers from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingOrdinary
open private launchSite_scale from QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchSite

set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem projected_radial_scale {N : ℕ} (hN : 1 ≤ (N:ℝ)) {l : ℝ}
    (hl : 1 ≤ l) (hL : l ≤ (N:ℝ)^2) (q n : ℕ) {d : ℝ} (hd : 0 ≤ d)
    (h : (N:ℝ)^(2*q) * (l⁻¹)^3 * d ≤ ((N:ℝ)⁻¹)^(16*n+6)) :
    (l^n)^8 * d ≤ 1 := by
  have hl₀ := zero_lt_one.trans_le hl
  have hN₀ := zero_lt_one.trans_le hN
  have he : (l^n)^8 * l^3 ≤ (N:ℝ)^(16*n+6) := by
    rw [← pow_mul, ← pow_add]
    refine (pow_le_pow_left₀ hl₀.le hL _).trans_eq ?_
    rw [← pow_mul, show 2*(n*8+3) = 16*n+6 by omega]
  calc
    _ = (l^n)^8 * l^3 * ((l⁻¹)^3 * d) := by
      rw [mul_assoc _ (l^3), ← mul_assoc (l^3), ← mul_pow, mul_inv_cancel₀ hl₀.ne',
        one_pow, one_mul]
    _ ≤ (N:ℝ)^(16*n+6) * ((N:ℝ)^(2*q) * (l⁻¹)^3 * d) := by
      apply mul_le_mul he _ (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hN)) hd
    _ ≤ (N:ℝ)^(16*n+6) * ((N:ℝ)⁻¹)^(16*n+6) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hN₀.ne', one_pow]

/-- A screened two-wave approximation with a finite inverse-power bound
on each spectral double divergence gives both odd slots. The compact
family and the order of the correction precede the resolution. -/
theorem pilotGrazingProjected (c : Constants) (κ : Fin 6 → ℝ) (hκ : ∀ i, 1 ≤ κ i)
    (q : ℕ) {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U)
    {R α : ℝ} (hR : 1 ≤ R) (hα : 0 < α) :
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧
    ∀ᶠ N : ℕ in atTop, ∀ i : Fin 6, 2 ≤ i.val →
    let K := κ i * frequency N i
    ∀ y p : Space3, ‖y‖ ≤ R → 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
    α*(N:ℝ)⁻¹ ≤ ‖grazingCross y p‖^2 →
    ∀ H : Bool → Axis → Axis → 𝓢(Space3, ℂ), (∀ s a b, H s a b ∈ U) →
    let m := fun s => pilotGrazingSpectrum N q K y p (H s)
    (∀ s k, Screen k (m s k)) →
    (∀ s, (∫ k, ‖∑ a : Axis, ∑ b : Axis,
        grazingD a (grazingD b (fun v => m s v (tt a b))) k‖^2) ≤
          ((N:ℝ)⁻¹)^(16*(8*(q+16))+6)) →
    ∀ v : Amp, Amplitude v →
    normAmp (v - toEnergy c (m false + realMate (m true))) ≤ ((N:ℝ)⁻¹)^9 →
      PilotGrazingLocalized c (q+2) V N K y p v := by
  let n := 8*(q+16)
  obtain ⟨E,hE,compact⟩ := pilotGrazingRadialCompact hU R n
  obtain ⟨W,hW,repair⟩ := pilotGrazingRadialRepair hU hE hR hα n
  have hBounds (a : ℕ × ℕ) :
      ∃ B : ℝ, ∀ f ∈ W, schwartzSeminormFamily ℝ Space3 ℂ a f ≤ B := by
    obtain ⟨B,hB⟩ := hW.bddAbove_image
      ((schwartz_withSeminorms ℝ Space3 ℂ).continuous_seminorm a).continuousOn
    exact ⟨B, fun f hf => hB ⟨f,hf,rfl⟩⟩
  choose S hS using hBounds
  obtain ⟨V,hV,slots⟩ := pilotGrazingOrdinary c κ hκ q S
  refine ⟨V,hV,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ), ordinary_carriers κ hκ,
    pilotGrazingSpectrum_repair c hW q, slots] with N hN carriers energy localize
  intro i hi K y p hy hp hp₂ cross H hH m screen defect v hv near
  have hN₁ : 1 ≤ (N:ℝ) := Nat.one_le_cast.mpr hN
  have hN₀ : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  obtain ⟨lower,upper⟩ := carriers i hi
  have hK : 0 < K := (sq_pos_of_pos hN₀).trans_le lower
  obtain ⟨hl,hScale⟩ := launchSite_scale κ hκ hN i hi
  have hWidth : 1 ≤ Real.sqrt K * (N:ℝ)⁻¹ :=
    (Real.one_le_rpow hN₁ (by norm_num : (0:ℝ) ≤ 1/8)).trans hScale
  have step (s : Bool) := by
    obtain ⟨hSym,hTrace,hDiv,hRadial⟩ :=
      pilotGrazingSpectrum_radial hN q hK y p (H s) (screen s)
    have hd := hRadial.symm.trans_le (defect s)
    have hError := compact _ hl y hy (H s) (hH s)
      (projected_radial_scale hN₁ hl upper q n (integral_nonneg fun _ => sq_nonneg _) hd)
    exact repair _ hl (inv_pos.mpr hN₀) (inv_le_one_of_one_le₀ hN₁) hWidth y p hy hp hp₂
      cross (H s) (hH s) hSym hTrace hDiv hError
  choose H' Z hFamily hOdd hDiff using step
  have hNear := energy K lower upper hScale y p hp₂ H H' Z
    (fun s a b => (hFamily s a b).2) (fun s a b => by
      simpa only [n,Complex.ofReal_inv] using hDiff s a b) v hv near
  exact localize i hi y p hp hp₂ v hv H'
    (fun s a b k => hS k _ (hFamily s a b).1) hOdd hNear

end QG.Scalar.Measurements.Stations
