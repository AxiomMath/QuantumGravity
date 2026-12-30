import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationCorrectionLimit
import QG.Scalar.Geometry.Flow.CutCompact

/-! A common order-two cap for the two straight calibration reference paths. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Scattering Canonical.BH.RegularFlow
open QG.Scalar.Geometry (lower_X x_smul xNorm_smul xNorm_nonneg xNorm_add_le)
open QG.Scalar.Geometry.Dirichlet (x_sub xNorm_sub_le_add)
open QG.Scalar.Laboratory (newtonStrongCentre newton_strong_centre)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

/-- Both masked reference paths remain inside the same order-two ball,
uniformly over the two masks. -/
theorem orbit_reference_small (c : Constants) {r : ℝ} (hr : 0 < r) :
    ∃ δ > (0 : ℝ), ∀ {v : Amp}, X 6 v → xNorm 6 v ≤ δ → ∀ M N : OrbitMask,
      (∀ t ∈ uIcc 0 (-1 : ℝ),
        xNorm 2 (newtonStrongCentre c v + t • orbitCorrection c M v) ≤ r) ∧
      (∀ t ∈ uIcc 0 (-1 : ℝ), xNorm 2
        (newtonStrongCentre c v - orbitCorrection c M v + t • orbitCorrection c N v) ≤ r) := by
  obtain ⟨C, hC, hCentre⟩ := newton_strong_centre c
  obtain ⟨K, hK, hCorrection⟩ := orbit_correction_bound c
  let D := 1 + C + 2 * K
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨min 1 (r / D), lt_min zero_lt_one (div_pos hr hD), ?_⟩
  intro v hv hSmall M N
  obtain ⟨hv₂, hLower⟩ := lower_X (by decide : 2 ≤ 6) hv
  let m := xNorm 2 v
  have hm : 0 ≤ m := xNorm_nonneg 2 v
  have hmCap : m ≤ min 1 (r / D) := hLower.trans hSmall
  have hSq : m ^ 2 ≤ m := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left
      (hmCap.trans (min_le_left _ _)) hm
  have hBudget : (m + C * m) + K * m + K * m ≤ r := by
    calc
      _ = m * D := by dsimp only [D]; ring
      _ ≤ r := (le_div_iff₀ hD).mp (hmCap.trans (min_le_right _ _))
  obtain ⟨hCentreX, _, hΔ⟩ := hCentre hv₂
  have hCentreNorm : xNorm 2 (newtonStrongCentre c v) ≤ m + C * m := by
    calc
      _ ≤ xNorm 2 (newtonStrongCentre c v - v) + m := by
        simpa only [sub_add_cancel, m] using xNorm_add_le (x_sub hCentreX hv₂) hv₂
      _ ≤ m + C * m := by
        rw [add_comm m]
        exact add_le_add (hΔ.trans (mul_le_mul_of_nonneg_left hSq hC)) le_rfl
  have hCorr (P : OrbitMask) : xNorm 2 (orbitCorrection c P v) ≤ K * m :=
    (hCorrection P hv₂).trans (mul_le_mul_of_nonneg_left hSq hK)
  have hScaled (P : OrbitMask) (t : ℝ) (ht : t ∈ uIcc 0 (-1 : ℝ)) :
      xNorm 2 (t • orbitCorrection c P v) ≤ K * m := by
    have ht' : |t| ≤ 1 := by
      simpa only [sub_zero, abs_neg, abs_one] using abs_sub_left_of_mem_uIcc ht
    rw [xNorm_smul t (orbit_correction_X c P v)]
    exact (mul_le_of_le_one_left (xNorm_nonneg _ _) ht').trans (hCorr P)
  constructor
  · intro t ht
    have hBound := (xNorm_add_le hCentreX (x_smul t (orbit_correction_X c M v))).trans
      (add_le_add hCentreNorm (hScaled M t ht))
    exact hBound.trans ((le_add_of_nonneg_right (mul_nonneg hK hm)).trans hBudget)
  · intro t ht
    have hSub := xNorm_sub_le_add hCentreX (orbit_correction_X c M v)
    exact (xNorm_add_le (x_sub hCentreX (orbit_correction_X c M v))
      (x_smul t (orbit_correction_X c N v))).trans
      ((add_le_add (hSub.trans (add_le_add hCentreNorm (hCorr M))) (hScaled N t ht)).trans hBudget)

/-- The uncut centre changes only the conjugate configuration. -/
theorem orbit_correction_centre (c : Constants) (M : OrbitMask) {v : Amp} (hv : X 2 v) :
    orbitCorrection c M (newtonStrongCentre c v) = orbitCorrection c M v := by
  let u := trialStrongWhiteInput (coordinates 2 v)
  simpa only [newtonStrongCentre, one_smul, u] using
    orbit_correction_add_configuration c M hv 1 (trialEinsteinStrongRiesz c u u)

/-- Removing the first mask's correction preserves the second mask's commuting input. -/
theorem orbit_correction_sub (c : Constants) (M N : OrbitMask) {v : Amp} (hv : X 2 v) :
    orbitCorrection c N (newtonStrongCentre c v - orbitCorrection c M v) =
      orbitCorrection c N v := by
  let u := trialStrongWhiteInput (coordinates 2 v)
  have hCentreX := ((newton_strong_centre c).choose_spec.2 hv).1
  have h := orbit_correction_add_configuration c N hCentreX (-1)
    (orbitMaskRiesz c M u u)
  rw [neg_smul, one_smul, ← sub_eq_add_neg] at h
  exact h.trans (orbit_correction_centre c N hv)

end QG.Scalar.Dynamics.Einstein
