import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockActivationCaps

/-! The occupation cap needs only a bound on the fitted path's deep
infrared reading derivatives, together with its certified energy accuracy. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Geometry

open ScalarModel Boson
open ScalarModel.BH (units activation Schedule)
open QG.Canonical.BH
open QG.Canonical.ClockMargins (referencePath)
open private smooth_amplitude from QG.Scalar.Geometry.CalibrationNative.NativePreparedScalarCurrent
open private normAmp_add_le from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

/-- On the complete activation interval the common entrance controls the
low band. On its complement, the fitted energy accuracy controls the
ordinary amplitude with the inverse square root of the band edge. -/
theorem fittedPath_ordinary_le_reference_add_one {J : ℝ} {a : Pair J} {s : Schedule}
    (P : FittedPath s a) (i : Bool) {ρ η : ℝ → ℝ} (p : ℕ)
    (hCut : Tendsto ρ atTop (𝓝 0))
    (hCutPrice : ∀ᶠ R in atTop, 0 < ρ R ∧ (Real.sqrt (units.hbar * ρ R))⁻¹ ≤ R ^ p)
    (hD : ∀ᶠ R in atTop, 0 ≤ η R ∧
      ∀ t ∈ Icc 0 (2 * activation s R / R), η R * t / 2 ≤ 1 / 3 ∧
      ∀ v, Annular v → (∀ k : Space3, ρ R ≤ ‖k‖ → v k = 0) →
        ∃ d : ℝ, HasDerivAt
          (fun u => 2 * (pairAmp (toAmp units (P.z i R u)) v).im) d t ∧
          |d| ≤ η R * normAmp v) :
    ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      normAmp (toAmp units (P.z i R t)) ≤ normAmp (toAmp units (referencePath a i t)) + 1 := by
  let A := (a.ref i).evolution
  let z₀ := toAmp units (launchData (a.ref i) 8)
  have hz₀ : Amplitude z₀ := (A.lift _).2.2.1
  have hInitial : ∀ᶠ R in atTop, normAmp (lowAmplitude (ρ R) z₀) ≤ 1 / 3 :=
    ((normAmp_lowAmplitude_tendsto_zero hz₀).comp hCut).eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))
  filter_upwards [P.follows i, P.accuracy i 0 (p + 1), hInitial, hCutPrice, hD,
    eventually_ge_atTop (3 : ℝ)] with R hMotion hAccuracy hInit ⟨hρ,hPrice⟩ ⟨hη,hSlope⟩ hR t ht
  let f (u : ℝ) := toAmp units (P.z i R u)
  let z := referencePath a i t
  have hf (u : ℝ) (hu : u ∈ Icc 0 (2 * activation s R / R)) : Amplitude (f u) :=
    (hMotion u hu).2.1
  have h0 : f 0 = z₀ := congrArg (toAmp units) (P.start i R)
  have hIncrement := normAmp_lowAmplitude_increment_le_of_annular_derivative hρ hη hf
    (fun u hu v hv hLow => by
      obtain ⟨d, hd, hBound⟩ := (hSlope u hu).2 v hv hLow
      exact ⟨d, hd.hasDerivWithinAt, hBound⟩) ht
  have hLowEq : lowAmplitude (ρ R) (f t) =
      lowAmplitude (ρ R) (f t - f 0) + lowAmplitude (ρ R) (f 0) := by
    funext k
    by_cases hk : ‖k‖ < ρ R <;> simp [lowAmplitude, hk]
  have hLow : normAmp (lowAmplitude (ρ R) (f t)) ≤ 2 / 3 := by
    have hf0 := hf 0 ⟨le_rfl, ht.1.trans ht.2⟩
    rw [hLowEq]
    have hSum := normAmp_add_le (lowAmplitude_valid (ρ R) (amplitude_sub (hf _ ht) hf0))
      (lowAmplitude_valid (ρ R) hf0)
    rw [← h0] at hInit
    linarith only [hSum, hIncrement, hInit, (hSlope t ht).1]
  have hzA : Amplitude (toAmp units z) := (A.lift _).2.2.1
  have hz : Amplitude z := smooth_amplitude (A.lift _).2.1
  have hy : Amplitude (P.z i R t) := smooth_amplitude (hMotion t ht).1
  have hCompare := normAmp_toAmp_le_reference_add_low_add_energy hy hz (hf _ ht) hzA hρ
  have hEnergy : normAmp (P.z i R t - z) ≤ (R ^ (p+1))⁻¹ := by
    rw [← Dirichlet.xNorm_zero_eq_normAmp]
    exact hAccuracy t ht
  have hR₀ : 0 < R := by linarith
  have hHigh : (Real.sqrt (units.hbar * ρ R))⁻¹ * normAmp (P.z i R t - z) ≤ 1 / 3 := by
    calc
      _ ≤ R^p * (R^(p+1))⁻¹ := mul_le_mul hPrice hEnergy
        (Real.sqrt_nonneg _) (pow_nonneg hR₀.le _)
      _ = R⁻¹ := by rw [pow_succ]; field_simp
      _ ≤ 1 / 3 := by
        simpa only [one_div] using (inv_anti₀ (show 0 < (3 : ℝ) by norm_num) hR)
  change normAmp (f t) ≤ normAmp (toAmp units z) + 1
  change normAmp (f t) ≤ normAmp (toAmp units z) + normAmp (lowAmplitude (ρ R) (f t)) +
    (Real.sqrt (units.hbar * ρ R))⁻¹ * normAmp (P.z i R t - z) at hCompare
  linarith only [hCompare,hLow,hHigh]

/-- A polynomial prefactor in the square-root infrared Hamiltonian
slope suffices for the occupation comparison. The frequency cutoff is
chosen together with the order of the existing fitted energy accuracy. -/
theorem fittedPath_ordinary_le_reference_of_polynomial_low_slope
    {J : ℝ} {a : Pair J} {s : Schedule} (P : FittedPath s a) (i : Bool)
    {C : ℝ} (hC : 0 ≤ C) (q : ℕ)
    (hSlope : ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ v, Annular v →
      (∀ k : Space3, ((R ^ (q + 3))⁻¹)^2 / units.hbar ≤ ‖k‖ → v k = 0) →
        ∃ d : ℝ, HasDerivAt
          (fun τ : ℝ => fitted s P.symbols R (P.z i R t + τ • toEnergy units v)) d 0 ∧
          |d| ≤ C * R^q * (R ^ (q + 3))⁻¹ * normAmp v) :
    ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      normAmp (toAmp units (P.z i R t)) ≤ normAmp (toAmp units (referencePath a i t)) + 1 := by
  let p := q + 3
  let ρ (R : ℝ) := ((R ^ p)⁻¹)^2 / units.hbar
  let η (R : ℝ) := C * (R ^ (3 : ℕ))⁻¹
  have hp : p ≠ 0 := by dsimp [p]; omega
  have hCut : Tendsto ρ atTop (𝓝 0) := by
    simpa only [ρ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      Function.comp_def] using ((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hp)).pow 2).div_const units.hbar
  apply fittedPath_ordinary_le_reference_add_one P i (ρ := ρ) (η := η) p hCut
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hPos : 0 < (R ^ p)⁻¹ := inv_pos.mpr (pow_pos hR _)
    refine ⟨div_pos (sq_pos_of_pos hPos) units.quantum, ?_⟩
    have hEq : units.hbar * ρ R = ((R ^ p)⁻¹)^2 := by
      dsimp only [ρ]
      field_simp [units.quantum.ne']
    rw [hEq, Real.sqrt_sq hPos.le, inv_inv]
  · have hAct := physicalClock_activation_subpower s 1 zero_lt_one
    filter_upwards [hSlope, P.follows i, eventually_ge_atTop (max 1 (3*C)), hAct]
      with R hSlope hMotion hR hDate
    have hR₁ : 1 ≤ R := (le_max_left _ _).trans hR
    have hR₀ : 0 < R := zero_lt_one.trans_le hR₁
    have hA : activation s R ≤ R ^ (2 : ℕ) := by
      have h := (le_abs_self (activation s R)).trans hDate
      change activation s R ≤ R ^ (1 + 1 : ℝ) at h
      rw [show (1 + 1 : ℝ) = 2 by norm_num] at h
      exact h.trans_eq (Real.rpow_natCast R 2)
    have hCancel : C * R^q * (R ^ (q + 3))⁻¹ = η R := by
      dsimp only [η]
      rw [pow_add]
      field_simp
    have hη : 0 ≤ η R := mul_nonneg hC (inv_nonneg.mpr (pow_nonneg hR₀.le _))
    refine ⟨hη, fun t ht => ⟨?_, ?_⟩⟩
    · have ht' : t ≤ 2 * R := by
        refine ht.2.trans ?_
        calc
          _ ≤ 2 * R ^ (2 : ℕ) / R :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA (by norm_num)) hR₀.le
          _ = _ := by field_simp
      calc
        _ ≤ η R * (2 * R) / 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht' hη) (by norm_num)
        _ = C / R^2 := by dsimp [η]; field_simp
        _ ≤ _ := (div_le_iff₀ (sq_pos_of_pos hR₀)).mpr (by
          have hLarge : 3*C ≤ R^2 := ((le_max_right _ _).trans hR).trans
            (le_self_pow₀ hR₁ (by decide : (2 : ℕ) ≠ 0))
          linarith only [hLarge])
    · intro v hv hLow
      obtain ⟨d, hd, hBound⟩ := hSlope t ht v hv hLow
      obtain ⟨e, he, he'⟩ := (hMotion t ht).2.2 v hv
      rw [hCancel] at hBound
      exact ⟨d, he.congr_deriv (he'.unique hd), hBound⟩

end QG.Scalar.Geometry
