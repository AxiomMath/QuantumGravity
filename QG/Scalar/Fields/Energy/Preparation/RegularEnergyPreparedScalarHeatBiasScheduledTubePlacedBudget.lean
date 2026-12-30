import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRecentering
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeActivation

/-! Quantitative selected overlap before using installed tube admission. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Boson QG.Canonical.BH.FractionSymbol
open QG.Canonical.BH (native)
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Geometry NativeAperture NativeRadialRatio NativeCoefficientPlacedCover
open Dirichlet (x_sub)
open QG.Scalar.Integration (ScheduleInputs)
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private translate_zero_amp from QG.Scalar.Geometry.Radial.Mesh.RadialNativePlacedTube
open private amplitude_congr xWeight_congr from QG.Scalar.Geometry.Spacetime.Restart
open private dilatedEnergy_inv dilatedEnergy_sub from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation

set_option maxHeartbeats 1200000

private theorem scheduledTube_inverse_after_placement {J : ℝ} (a : QG.Canonical.BH.Pair J)
    {s : Schedule} {j : ℕ} (S : Stage s j) {R : ℝ} (hR : active R j) (i : Bool) (t : ℝ)
    {z : Amp} (hz : Amplitude z) :
    let L := R / r j
    let q := toEnergy units (S.radialData z)
    xNorm 6 (dilatedEnergy L⁻¹ q - referencePath a i t) ≤
      2 * 4 ^ (6 : ℕ) * xNorm 6 (q - toEnergy units (scalar (native R j (referencePath a i t)))) := by
  intro L q
  let A := (a.ref i).evolution
  let T := A.launch 8 + t
  have hRatio : L ∈ Icc (1 / 4 : ℝ) 4 := active_ratio R j hR
  have hL : 0 < L := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hRatio.1
  have hInv : L⁻¹ ∈ Icc (1 / 4 : ℝ) 4 := by
    constructor
    · rw [← one_div, le_div_iff₀ hL]
      linarith [hRatio.2]
    · rw [← one_div, div_le_iff₀ hL]
      linarith [hRatio.1]
  let v := toEnergy units (scalar (native R j (referencePath a i t)))
  have hNative : v =ᵐ[volume] dilatedEnergy L (A.y T) :=
    native_scalarEnergy_eq_dilated hL (A.lift T).1
  have hDifference : q - v =ᵐ[volume] q - dilatedEnergy L (A.y T) :=
    (EventuallyEq.rfl (f := q)).sub hNative
  have hv : X 6 v := (continuation_active_native_fourier A T R j hR).2.1 6
  have hX : X 6 (q - dilatedEnergy L (A.y T)) :=
    (amplitude_congr (xWeight_congr hDifference)).mp
      (x_sub (stage_radialData_smoothEnergy S hz 6) hv)
  have hUndo : dilatedEnergy L⁻¹ q - A.y T =
      dilatedEnergy L⁻¹ (q - dilatedEnergy L (A.y T)) := by
    rw [dilatedEnergy_sub]
    have h := dilatedEnergy_inv (inv_pos.mpr hL) (A.y T)
    rw [inv_inv] at h
    rw [h]
  change xNorm 6 (dilatedEnergy L⁻¹ q - A.y T) ≤ _
  rw [hUndo]
  exact (dilatedEnergy_X_active hInv hX).2.trans_eq
    (congrArg (fun d => 2 * 4 ^ (6 : ℕ) * d) (xNorm_eq_of_ae 6 hDifference).symm)

private theorem scheduledTube_inv_band_lt {b ε D : ℝ} (hb : 0 < b) (hε : 0 < ε)
    (hD : 0 ≤ D) (hWidth : (ε⁻¹) ^ (2 : ℕ) ≤ 2 * b) (hLarge : 2 * D ^ (2 : ℕ) < b) :
    D / b < ε := by
  have hSq : (D * ε⁻¹) ^ (2 : ℕ) < b ^ (2 : ℕ) := calc
    _ ≤ D ^ (2 : ℕ) * (2 * b) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hWidth (sq_nonneg _)
    _ = (2 * D ^ (2 : ℕ)) * b := by ring
    _ < _ := by simpa only [pow_two] using mul_lt_mul_of_pos_right hLarge hb
  have hinv : D * ε⁻¹ < b :=
    (sq_lt_sq₀ (mul_nonneg hD (inv_nonneg.mpr hε.le)) hb.le).mp hSq
  rw [← div_eq_mul_inv] at hinv
  exact (div_lt_iff₀ hb).mpr (by linarith only [(div_lt_iff₀ hε).mp hinv])

/-- On both actual activation slabs the inverse-dilated order-six
error is less than the selected width. This only uses the probe moments
of the shifted input and the explicit recentering bound on the candidate
collar. The estimate applies before the stage admits the input. -/
theorem regularHeatScheduledTube_pre_admission_overlap {J : ℝ} (a : QG.Canonical.BH.Pair J)
    {s : Schedule} (S : ∀ j, Stage s j) (ε : ℕ → Bool → ℝ)
    (hε : ∀ j i, 0 < ε j i)
    (hPaid : ∀ᶠ j in atTop, ReferenceActivationCost a s 10 j (2 * s.band j))
    (hWidth : ∀ᶠ j in atTop, ∀ i, ((ε j i)⁻¹) ^ (2 : ℕ) ≤ 2 * s.band j) :
    ∀ᶠ R in atTop, ∀ j, active R j → ∀ i : Bool, ∀ t ∈ Icc 0 (2 * activation s R / R),
      ∀ z : Amp, Amplitude z → ∀ x : Space3,
        let u := DS.translate (-x) z
        let T := S j
        let v := native R j (referencePath a i t)
        Integrable (weight T.probe T.cutoff u) →
        Integrable (fun y => weight T.probe T.cutoff u y • y) →
        0 < normalization T.probe T.cutoff u →
        lpNorm (fun k => z k sc - DS.translate x v k sc) 2 volume ≤ 1 / s.band j ^ (8 : ℕ) →
        ‖centre T.probe T.cutoff u‖ ≤ 1 / s.band j ^ (2 : ℕ) →
        xNorm 6 (dilatedEnergy (R / r j)⁻¹ (toEnergy units (T.radialData z)) -
          referencePath a i t) < ε j i := by
  let A : ℝ := 64 * Real.sqrt units.hbar
  let B : ℝ := 4 * 4 ^ (7 : ℕ)
  let C : ℝ := 64 * 4 ^ (10 : ℕ)
  let D : ℝ := (2 * 4 ^ (6 : ℕ)) * (A + B + C)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hStage := eventually_active_stage_of_eventually <|
    (hWidth.and ((s.slow s.band (by simp)).1.eventually_gt_atTop
      (2 * D ^ (2 : ℕ)))).mono fun j h _ _ => h
  filter_upwards [regularHeatScheduledTube_activation_overlap_bound a S hPaid, hStage]
    with R hNative hStage j hj i t ht z hz x u T v hI hMom hNorm hErr hCentre
  let b := s.band j
  have hb₀ : 0 < b := (s.slow s.band (by simp)).2.2 j
  have hb : 1 ≤ b := by
    have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
    linarith [Real.log_nonneg hr, s.aperture j]
  have hu : Amplitude u := amplitude_translated hz (-x)
  have hv : Amplitude v :=
    (continuation_active_native_fourier (a.ref i).evolution
      ((a.ref i).evolution.launch 8 + t) R j hj).1
  have hMoved : DS.translate (-x) (DS.translate x v) = v := by
    rw [translate_add, neg_add_cancel, translate_zero_amp]
  have hDist : lpNorm (fun k => u k sc - v k sc) 2 volume ≤ 1 / b ^ (8 : ℕ) := by
    have h := scalar_L2_distance_translate hz (amplitude_translated hv x) (-x)
    rw [hMoved] at h
    exact h.trans_le hErr
  have hBack : DS.translate x u = z := by
    change DS.translate x (DS.translate (-x) z) = z
    rw [translate_add, add_neg_cancel, translate_zero_amp]
  have hRadial : T.radialData z = T.radialData u := by
    rw [← hBack]
    exact stage_radialData_translate T u x hI hMom hNorm.ne'
  have hNative' := hNative j hj i t ht u hu
  change xNorm 6 (toEnergy units (T.radialData u) - toEnergy units (scalar v)) ≤
    A * b ^ (7 : ℕ) * lpNorm (fun k => u k sc - v k sc) 2 volume +
      (B * b) * ‖centre T.probe T.cutoff u‖ + C / b ^ (3 : ℕ) at hNative'
  have hNative'' : xNorm 6 (toEnergy units (T.radialData z) - toEnergy units (scalar v)) ≤
      (A + B + C) / b := by
    rw [hRadial]
    refine hNative'.trans ?_
    calc
      _ ≤ A * b ^ (7 : ℕ) * (1 / b ^ (8 : ℕ)) + B * b * (1 / b ^ (2 : ℕ)) +
          C / b ^ (3 : ℕ) := by gcongr
      _ = (A + B) / b + C / b ^ (3 : ℕ) := by field_simp
      _ ≤ (A + B) / b + C / b := by
        gcongr
        exact le_self_pow₀ hb (by decide)
      _ = _ := by ring
  obtain ⟨hWidth', hLarge⟩ := hStage j hj
  refine (scheduledTube_inverse_after_placement a T hj i t hz).trans_lt ?_
  refine (mul_le_mul_of_nonneg_left hNative'' (by positivity)).trans_lt ?_
  rw [← mul_div_assoc]
  exact scheduledTube_inv_band_lt hb₀ (hε j i) hD (hWidth' i) hLarge

end QG.Scalar.Fields
