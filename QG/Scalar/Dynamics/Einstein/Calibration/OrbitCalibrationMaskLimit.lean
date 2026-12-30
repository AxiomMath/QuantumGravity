import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationMaskSum
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationBankPlateau

/-! Strong fixed-input convergence for the two physical bank contractions. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Scattering
open Canonical.RadialDelay (Windows)
open QG.Scalar.Laboratory (newton_shear_contraction)
open private shearScale shear_scale_pos shear_majorant_memLp shear_majorant_nonneg
  shear_symbol_measurable shear_symbol_bound shear_frame_norm shear_norm_le from QG.Scalar.Laboratory.Newton.Shear.NewtonShearRiesz
open private trialEinsteinStrongSymbol from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear
open private trialPlane_nonzero from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearOriginal
open private orbitMaskedSymbol orbit_spin_sum_real_le from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationMaskRiesz
open private orbit_mask_riesz_finset_sum from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationMaskSum

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem orbit_mask_riesz_limit_of_eventually_one (c : Constants) (M : ℝ → OrbitMask)
    (hPlateau : ∀ᵐ p : Space3 × Space3 ∂volume, ∀ᶠ l : ℝ in atTop, (M l).value (planeTriple p) = 1)
    (u v : realFrameSpace) : Tendsto (fun l : ℝ => orbitMaskRiesz c (M l) u v) atTop
      (𝓝 (trialEinsteinStrongRiesz c u v)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let N : ℝ := Fintype.card (Spins 3)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  let δ := (ε / 2) / (shearScale * (N + 1))
  have hDen : 0 < shearScale * (N + 1) := mul_pos shear_scale_pos (by linarith)
  have hδ : 0 < δ := div_pos (half_pos hε) hDen
  have hPrice : shearScale * (N * δ) ≤ ε / 2 := by
    calc
      _ ≤ shearScale * ((N + 1) * δ) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith : N ≤ N + 1) hδ.le) shear_scale_pos.le
      _ = _ := by rw [← mul_assoc, mul_comm _ δ]; exact div_mul_cancel₀ _ hDen.ne'
  have hLimit (a : Spins 3) :=
    newton_shear_contraction (shear_symbol_measurable c a) (shear_majorant_memLp c)
      (shear_majorant_nonneg c) (fun k => shear_symbol_bound c k a) (a 0) (a 1) (a 2)
      (frameRep_real u).1 (frameRep_real v).1 (fun l => (M l).measurable)
      (fun l => (M l).bounds) hPlateau δ hδ
  filter_upwards [eventually_all.mpr hLimit] with l hl
  rw [dist_eq_norm]
  let x := orbitMaskRiesz c (M l) u v - trialEinsteinStrongRiesz c u v
  let I (a : Spins 3) := ∫ p, spinTriple (a 0) (a 1) (a 2)
    (fun k => orbitMaskedSymbol c (M l) k a) (frameRep u) (frameRep v) (frameRep x) p
  let J (a : Spins 3) := ∫ p, spinTriple (a 0) (a 1) (a 2)
    (fun k => trialEinsteinStrongSymbol c k a) (frameRep u) (frameRep v) (frameRep x) p
  have hSpin (a : Spins 3) : ‖I a - J a‖ ≤ δ * ‖x‖ := by
    simpa only [I, J, orbitMaskedSymbol, shear_frame_norm] using hl a (frameRep_real x).1
  have hInner : ⟪x, x⟫_ℝ = shearScale * (∑ a, (I a - J a)).re := by
    change ⟪orbitMaskRiesz c (M l) u v - trialEinsteinStrongRiesz c u v, x⟫_ℝ = _
    rw [inner_sub_left, orbit_mask_riesz_inner, trialEinsteinStrongRiesz_inner]
    change shearScale * (∑ a, I a).re - shearScale * (∑ a, J a).re = _
    rw [← mul_sub, ← Complex.sub_re, ← Finset.sum_sub_distrib]
  have hNorm : ‖x‖ ≤ ε / 2 := by
    apply shear_norm_le (half_pos hε).le
    rw [hInner]
    calc
      _ ≤ shearScale * (N * (δ * ‖x‖)) :=
        mul_le_mul_of_nonneg_left (orbit_spin_sum_real_le hSpin) shear_scale_pos.le
      _ = (shearScale * (N * δ)) * ‖x‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hPrice (norm_nonneg _)
  exact hNorm.trans_lt (half_lt_self hε)

private def orbitTwoBankMask (W : Windows) (first : ℕ) (l : ℝ) : OrbitMask where
  value k := if 0 < l then orbitBankMask W first 0 l k + orbitBankMask W first 1 l k else 0
  measurable := by
    by_cases hl : 0 < l
    · have h : Measurable (fun k => orbitBankMask W first 0 l k + orbitBankMask W first 1 l k) :=
        (orbit_bank_mask_measurable W first 0 l).add (orbit_bank_mask_measurable W first 1 l)
      simpa only [ite_eq_left hl] using h
    · simp only [ite_eq_right hl, measurable_const]
  bounds k := by
    by_cases hl : 0 < l
    · rw [ite_eq_left hl]
      exact ⟨add_nonneg (orbit_bank_mask_nonneg W first 0 l k) (orbit_bank_mask_nonneg W first 1 l k),
        orbit_bank_mask_two_le_one W first hl k⟩
    · simp [hl]

private theorem orbit_two_bank_mask_riesz (c : Constants) (W : Windows) (first : ℕ) {l : ℝ}
    (hl : 0 < l) (u v : realFrameSpace) : orbitMaskRiesz c (orbitTwoBankMask W first l) u v =
      orbitMaskRiesz c (OrbitMask.bank W first 0 hl) u v +
      orbitMaskRiesz c (OrbitMask.bank W first 1 hl) u v := by
  have h := orbit_mask_riesz_finset_sum c (Finset.univ : Finset (Fin 2)) (orbitTwoBankMask W first l)
    (fun i => OrbitMask.bank W first i.val hl) (fun k => by
      simp only [orbitTwoBankMask, ite_eq_left hl, OrbitMask.bank, Fin.sum_univ_two,
        Fin.val_zero, Fin.val_one]) u v
  simpa only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one] using h

theorem orbit_mask_riesz_bank_limit (c : Constants) (W : Windows) (first : ℕ) (u v : realFrameSpace)
    {L : ℕ → ℝ} (hl : ∀ n, 0 < L n) (hL : Tendsto L atTop atTop) :
    Tendsto (fun n => orbitMaskRiesz c (OrbitMask.bank W first 0 (hl n)) u v +
      orbitMaskRiesz c (OrbitMask.bank W first 1 (hl n)) u v) atTop (𝓝 (trialEinsteinStrongRiesz c u v)) := by
  have hPlateau : ∀ᵐ p : Space3 × Space3 ∂volume, ∀ᶠ l : ℝ in atTop,
      (orbitTwoBankMask W first l).value (planeTriple p) = 1 := by
    filter_upwards [trialPlane_nonzero] with p hp
    filter_upwards [eventually_gt_atTop (0:ℝ), orbit_bank_mask_eventually_one W first (planeTriple p) hp]
      with l hl' hOne
    simpa only [orbitTwoBankMask, ite_eq_left hl'] using hOne
  have h := (orbit_mask_riesz_limit_of_eventually_one c (orbitTwoBankMask W first) hPlateau u v).comp hL
  exact h.congr fun n => orbit_two_bank_mask_riesz c W first (hl n) u v

end QG.Scalar.Dynamics.Einstein
