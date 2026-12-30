import QG.Scalar.Geometry.Radial.Mesh.RadialStageProximity
import QG.Scalar.Geometry.Radial.Mesh.RadialActivationCost
import QG.Scalar.Geometry.Radial.Mesh.RadialProbeFourierRepresentative
import QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation

/-! The physical taper error at higher Fourier order. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology

namespace QG.Scalar.Fields

open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Integration (ScheduleInputs)
open private active_ratio real_amplitude_smul from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private amplitude_congr xWeight_congr from QG.Scalar.Geometry.Spacetime.Restart
open private dilatedEnergy_inv dilatedEnergy_sub from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation

set_option maxHeartbeats 950000

/-- The exact native taper's order-m error gains q inverse powers of the
band from the original order-(m+q) Fourier energy. The bound concerns the
literal spherical radial datum and uses Fourier Lebesgue measure. -/
theorem regularHeatScheduledTube_taper_error {s : Schedule} {j m q : ℕ} (S : Stage s j)
    {z : Amp} (hz : radialScalar z)
    (hy : X (m + q) (toEnergy units (scalar z))) :
    X m (toEnergy units (S.radialData z) - toEnergy units (scalar z)) ∧
    xNorm m (toEnergy units (S.radialData z) - toEnergy units (scalar z)) ≤
      (2 / s.band j) ^ q * xNorm (m + q) (toEnergy units (scalar z)) := by
  let y := toEnergy units (scalar z)
  let w (k : Space3) := bracket k ^ m * (S.taper ‖k‖ - 1)
  have hband : 0 < s.band j := ((s.slow _ (by simp)).2.2 j)
  have hstep : Continuous (fun r => 1 - S.taper r) := (S.taperStep.2.1 0).continuous
  have ht : Continuous S.taper := by
    have hc : Continuous (fun t => 1 - (1 - S.taper t)) := continuous_const.sub hstep
    simpa only [sub_sub_cancel] using hc
  have hw : Measurable w := by dsimp [w, bracket]; fun_prop
  have hzero (r : ℝ) (hr : r ≤ s.band j / 2) : S.taper r - 1 = 0 := by
    linarith [S.taperStep.2.2.2.1 _ hr]
  have hrange (r : ℝ) : 0 ≤ 1 - S.taper r ∧ 1 - S.taper r ≤ 1 := by
    have hmon := S.taperStep.2.2.1
    have hl := hmon (min_le_right (s.band j / 2) r)
    have hh := hmon (le_max_right (s.band j) r)
    rw [S.taperStep.2.2.2.1 _ (min_le_left _ _)] at hl
    rw [S.taperStep.2.2.2.2 _ (le_max_left _ _)] at hh
    exact ⟨hl, hh⟩
  have hbound (k : Space3) : |w k| ≤ (2 / s.band j) ^ q * bracket k ^ (m + q) := by
    have hb : 0 ≤ bracket k := Real.sqrt_nonneg _
    dsimp only [w]
    by_cases hk : ‖k‖ ≤ s.band j / 2
    · rw [hzero _ hk, mul_zero, abs_zero]
      positivity
    · have hkb : ‖k‖ ≤ bracket k := by
        unfold bracket
        exact (Real.le_sqrt (norm_nonneg _) (by positivity)).2 (by linarith)
      have hc : 1 ≤ (2 / s.band j) * bracket k := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hband, one_mul]
        linarith [lt_of_not_ge hk]
      rw [abs_mul, abs_of_nonneg (pow_nonneg hb m), abs_of_nonpos (by linarith [(hrange ‖k‖).1]),
        neg_sub, pow_add, mul_left_comm, ← mul_pow]
      exact mul_le_mul_of_nonneg_left
        ((hrange ‖k‖).2.trans (one_le_pow₀ hc)) (pow_nonneg hb m)
  have he : xWeight m (toEnergy units (S.radialData z) - y) = weightedAmp y w := by
    rw [stage_radialData_of_radialScalar S hz]
    funext k i
    simp only [y, w, weightedAmp, xWeight, toEnergy, Pi.sub_apply, Pi.smul_apply, smul_smul, smul_sub]
    rw [← sub_smul]
    congr 1
    ring
  simpa only [X, xNorm, y, ← he] using weighted_amplitude_of_X hy hw hbound

/-- The paid order-ten energy gives an inverse-cubic order-six taper error
uniformly on both actual activation paths, over all sufficiently late active
dyads and every relative date of their original activation slabs. -/
theorem regularHeatScheduledTube_activation_taper {J : ℝ}
    (a : QG.Canonical.BH.Pair J) {s : Schedule} (S : ∀ j, Stage s j)
    (hPaid : ∀ᶠ j in atTop, ReferenceActivationCost a s 10 j (2 * s.band j)) :
    ∀ᶠ R : ℝ in atTop, ∀ j, active R j → ∀ i : Bool,
      ∀ t ∈ Icc 0 (2 * activation s R / R),
        let v := native R j (referencePath a i t)
        ∃ w : Amp, Amplitude w ∧ radialScalar w ∧ scalar w =ᵐ[volume] scalar v ∧
          X 6 (toEnergy units ((S j).radialData w) - toEnergy units (scalar v)) ∧
          xNorm 6 (toEnergy units ((S j).radialData w) - toEnergy units (scalar v)) ≤
            (64 * 4 ^ (10 : ℕ)) / s.band j ^ (3 : ℕ) ∧
          let Y := dilatedEnergy (R / r j)⁻¹ (toEnergy units ((S j).radialData w))
          SmoothEnergy Y ∧ xNorm 6 (Y - referencePath a i t) ≤
            (128 * 4 ^ (16 : ℕ)) / s.band j ^ (3 : ℕ) := by
  refine eventually_active_stage_of_eventually ?_
  filter_upwards [hPaid] with j hPaid R hActive i t ht
  let A := (a.ref i).evolution
  let T := A.launch 8 + t
  let L := R / r j
  let v := native R j (referencePath a i t)
  have hL : 0 < L := lt_of_lt_of_le (by norm_num) (active_ratio R j hActive).1
  obtain ⟨w₀, hw₀, _, hrad, _, hAE⟩ := continuation_scalar_fourier_representative A T
  let w : Amp := L • dilate L w₀
  have hAmp : Amplitude w := real_amplitude_smul L (dilate_valid hL hw₀)
  have hRad : radialScalar w := by
    intro k l h
    have he := hrad (L • k) (L • l) (by rw [norm_smul, norm_smul, h])
    simp only [w, dilate, Pi.smul_apply, he]
  have hSc : scalar w =ᵐ[volume] scalar v := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3)
      hL.ne').ae hAE] with k hk
    change w₀ (L • k) sc = toAmp units (A.y T) (L • k) sc at hk
    funext u
    cases u <;> simp [w, v, native, L, referencePath, T, A, dilate, scalar, hk]
  have hEnergy : toEnergy units (scalar w) =ᵐ[volume] toEnergy units (scalar v) := by
    filter_upwards [hSc] with k hk
    simp only [toEnergy, weightedAmp, hk]
  obtain ⟨_, hSmooth, hNorm⟩ := continuation_active_native_fourier A T R j hActive
  have hX : X (6 + 4) (toEnergy units (scalar w)) :=
    (amplitude_congr (xWeight_congr hEnergy)).mpr (hSmooth 10)
  obtain ⟨hX₆, hError⟩ := regularHeatScheduledTube_taper_error (S j) hRad hX
  let q := toEnergy units ((S j).radialData w)
  have hDiff : q - toEnergy units (scalar w) =ᵐ[volume] q - toEnergy units (scalar v) :=
    (EventuallyEq.rfl (f := q)).sub hEnergy
  have hBand : 0 < s.band j := (s.slow s.band (by simp)).2.2 j
  have hPaidX : xNorm 10 (A.y T) ≤ 2 * s.band j :=
    (hPaid i t ⟨ht.1, ht.2.trans (activation_relative_le_fourth s hActive)⟩).2
  have hTaper : xNorm 6 (q - toEnergy units (scalar v)) ≤
      (64 * 4 ^ (10 : ℕ)) / s.band j ^ (3 : ℕ) := by
    rw [← xNorm_eq_of_ae 6 hDiff]
    calc
      _ ≤ (2 / s.band j) ^ (4 : ℕ) * xNorm 10 (toEnergy units (scalar w)) := hError
      _ ≤ (2 / s.band j) ^ (4 : ℕ) * (2 * 4 ^ (10 : ℕ) * (2 * s.band j)) := by
        rw [xNorm_eq_of_ae 10 hEnergy]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (hNorm 10).trans (mul_le_mul_of_nonneg_left hPaidX (by positivity))
      _ = _ := by field_simp; ring
  have hXd : X 6 (q - toEnergy units (scalar v)) :=
    (amplitude_congr (xWeight_congr hDiff)).mp hX₆
  refine ⟨w, hAmp, hRad, hSc, hXd, hTaper, ?_⟩
  have hRatio := active_ratio R j hActive
  have hInv : L⁻¹ ∈ Icc (1 / 4 : ℝ) 4 := by
    constructor
    · rw [← one_div, le_div_iff₀ hL]
      linarith [hRatio.2]
    · rw [← one_div, div_le_iff₀ hL]
      linarith [hRatio.1]
  refine ⟨fun m => (dilatedEnergy_X_active hInv
    (stage_radialData_smoothEnergy (S j) hAmp m)).1, ?_⟩
  change xNorm 6 (dilatedEnergy L⁻¹ q - A.y T) ≤ _
  have hScNative : toEnergy units (scalar v) =ᵐ[volume] dilatedEnergy L (A.y T) :=
    native_scalarEnergy_eq_dilated hL (A.lift T).1
  have hDn : q - toEnergy units (scalar v) =ᵐ[volume] q - dilatedEnergy L (A.y T) :=
    (EventuallyEq.rfl (f := q)).sub hScNative
  have hXn : X 6 (q - dilatedEnergy L (A.y T)) :=
    (amplitude_congr (xWeight_congr hDn)).mp hXd
  have hTransport : dilatedEnergy L⁻¹ q - A.y T =
      dilatedEnergy L⁻¹ (q - dilatedEnergy L (A.y T)) := by
    rw [dilatedEnergy_sub]
    have h := dilatedEnergy_inv (inv_pos.mpr hL) (A.y T)
    rw [inv_inv] at h
    rw [h]
  rw [hTransport]
  calc
    _ ≤ 2 * 4 ^ (6 : ℕ) * xNorm 6 (q - dilatedEnergy L (A.y T)) :=
      (dilatedEnergy_X_active hInv hXn).2
    _ ≤ 2 * 4 ^ (6 : ℕ) * ((64 * 4 ^ (10 : ℕ)) / s.band j ^ (3 : ℕ)) := by
      rw [← xNorm_eq_of_ae 6 hDn]
      exact mul_le_mul_of_nonneg_left hTaper (by positivity)
    _ = _ := by ring

end QG.Scalar.Fields
