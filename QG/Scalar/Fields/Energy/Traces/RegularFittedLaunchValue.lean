import QG.Scalar.Geometry.CalibrationNative.PhysicalClockProbeEnergy
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockDeepSlope
import QG.Scalar.Geometry.CalibrationNative.NativeAntiWickCoherent

/-! Bounds for the actual fitted value and the derivative of its dyadic switch. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry QG.Scalar.Geometry.NativeCoefficientPlacedCover
open QG.Scalar.Integration (dyadicGate dyadicGate_deriv_sq_sum_le)
open NativeAntiWickCoherent (label MeshSpace)

open private normAmp_toEnergy_native from QG.Scalar.Geometry.CalibrationNative.PhysicalClockProbeEnergy
open private normAmp_weighted_le from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open private normAmp_toEnergy_low from QG.Scalar.Geometry.CalibrationNative.PhysicalClockDeepSlope
open private energyNorm_hasDerivAt_affine from QG.Scalar.Geometry.CalibrationNative.NativeLowFittedEnergy
open private dyadicGate_deriv_sq_zero from QG.Scalar.Integration.Operations.DyadicSquareGates

set_option synthInstance.maxSize 2048

private theorem regularNativeFree_scaled_bounds {s : Schedule} {j : ℕ} (S : Stage s j)
    {R : ℝ} (hR : 0 < R) {y : Amp} (hy : Amplitude y) :
    0 ≤ (r j / R) * regularEnergyNativeFree S (native R j y) ∧
      (r j / R) * regularEnergyNativeFree S (native R j y) ≤ e₀ y := by
  let L := R / r j
  let z := native R j y
  let w (k : Space3) := S.taper ‖k‖
  have hr : 0 < r j := by unfold r; positivity
  have hL : 0 < L := div_pos hR hr
  obtain ⟨hz, hn⟩ := normAmp_toEnergy_native hR j hy
  have hw : Measurable w := by
    have hT : Continuous S.taper := by
      convert continuous_const.sub (S.taperStep.2.1 0).continuous using 1
      funext k
      change S.taper k = 1 - (1 - S.taper k)
      ring
    exact hT.measurable.comp measurable_norm
  have hW (k : Space3) : |w k| ≤ 1 := by
    have h0 := S.taperStep.2.2.1 (le_max_left ‖k‖ (s.band j))
    have h1 := S.taperStep.2.2.1 (min_le_left ‖k‖ (s.band j / 2))
    rw [S.taperStep.2.2.2.2 _ (le_max_right _ _)] at h0
    rw [S.taperStep.2.2.2.1 _ (min_le_right _ _)] at h1
    exact abs_le.mpr ⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩
  have hComm : toEnergy units (weightedAmp z w) = weightedAmp (toEnergy units z) w := by
    funext k i
    change Real.sqrt (units.hbar * ‖k‖) • (w k • z k i) =
      w k • (Real.sqrt (units.hbar * ‖k‖) • z k i)
    exact smul_comm _ _ _
  have hNorm := normAmp_weighted_le hz hw zero_le_one hW
  rw [one_mul] at hNorm
  change 0 ≤ (r j / R) * normAmp (toEnergy units (weightedAmp z w))^2 ∧ _
  refine ⟨by positivity, ?_⟩
  change (r j / R) * normAmp (toEnergy units (weightedAmp z w))^2 ≤ e₀ y
  rw [hComm]
  calc
    _ ≤ (r j / R) * (normAmp (toEnergy units z))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hNorm 2) (by positivity)
    _ = e₀ y := by
      rw [hn, mul_pow, Real.sq_sqrt hL.le, e₀]
      dsimp [L]
      field_simp

/-- The derivative of the switch only needs a bound on the fitted value.
The actual compact correction supplies such a bound from its supremum
and the physical Lebesgue fourth moment. -/
theorem regularFitted_native_value_residual {s : Schedule} {j : ℕ} (S : Stage s j)
    (F : Fits) {R : ℝ} (hR : 0 < R) {y : Amp}
    (hy : Amplitude y) (hyA : Amplitude (toAmp units y))
    (hj : R * e₀ y ∈ tsupport (s.χ j)) (B : MeshSpace S.modes → ℝ)
    {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hB : ∀ x : Space3, |B (label S.modes (DS.translate x (native R j y)))| ≤ M)
    (hFit : F.energy j (native R j y) = regularEnergyNativeFree S (native R j y) +
      ∫ x : Space3, probePower S.probe (DS.translate x (native R j y))^2 *
        B (label S.modes (DS.translate x (native R j y))))
    (hInt : Integrable (fun x : Space3 => probePower S.probe (DS.translate x (native R j y))^2 *
      B (label S.modes (DS.translate x (native R j y)))))
    (hMoment : (∫ x : Space3, probePower S.probe (DS.translate x (native R j y))^2) ≤
      K * (R / r j)^2 * normAmp y^4) :
    |(r j / R) * F.energy j (native R j y) - e₀ y| ≤ (1 + 2 * M * K) * e₀ y := by
  let L := R / r j
  let z := native R j y
  let a (x : Space3) := probePower S.probe (DS.translate x z)^2
  have hz := NativePlaneLocality.amplitude_native hR j hyA
  have hr : 0 < r j := by unfold r; positivity
  have hL : 0 < L := div_pos hR hr
  have hMass : L * e₀ y ≤ 2 := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hr).2 ((s.support j).2.1 hj).2
  have ha : Integrable a := NativeProbeRegularity.integrable_native_probe_square S hz
  have hIn : |∫ x : Space3, a x * B (label S.modes (DS.translate x z))| ≤
      M * (K * L^2 * normAmp y^4) := by
    refine (abs_integral_le_integral_abs).trans ?_
    calc
      _ ≤ ∫ x : Space3, a x * M := by
        apply integral_mono hInt.abs (ha.mul_const M)
        intro x
        change |a x * B (label S.modes (DS.translate x z))| ≤ a x * M
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hB _) (sq_nonneg _)
      _ = M * (∫ x : Space3, a x) := by rw [integral_mul_const, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hMoment hM
  obtain ⟨hFree₀, hFree₁⟩ := regularNativeFree_scaled_bounds S hR hy
  have hFree : |(r j / R) * regularEnergyNativeFree S z - e₀ y| ≤ e₀ y := by
    rw [abs_of_nonpos (sub_nonpos.mpr hFree₁)]
    linarith
  rw [hFit, mul_add, add_sub_right_comm]
  apply (abs_add_le _ _).trans
  refine (add_le_add hFree
    (show |(r j / R) * ∫ x : Space3, a x * B (label S.modes (DS.translate x z))| ≤
      (M * K * e₀ y) * 2 from ?_)).trans_eq (by ring)
  rw [abs_mul, abs_of_pos (div_pos hr hR)]
  calc
    _ ≤ (r j / R) * (M * (K * L ^ 2 * normAmp y ^ 4)) :=
      mul_le_mul_of_nonneg_left hIn (by positivity)
    _ = (M * K * e₀ y) * (L * e₀ y) := by
      rw [e₀]
      dsimp only [L]
      field_simp
    _ ≤ (M * K * e₀ y) * 2 := mul_le_mul_of_nonneg_left hMass (by unfold e₀; positivity)

/-- A stage bound relative to the Fourier energy pays the differentiated
gate even when a near-unit ADM readback has not been established. -/
theorem regularFittedSchedule_low_slope_of_value_bound :
    ∃ C ≥ (0 : ℝ), ∀ (s : Schedule), s.χ = dyadicGate s.floor →
      ∀ (F : Fits) {R : ℝ}, 0 < R → ∀ {y v : Amp}, Amplitude y → Annular v →
        2 * r s.floor < R * e₀ y → ∀ {ρ : ℝ},
        (∀ k : Space3, ρ ≤ ‖k‖ → v k = 0) →
        ∀ {M A : ℝ}, 0 ≤ A → ∀ (g : ℕ → ℝ),
        (∀ j, R * e₀ y ∈ tsupport (s.χ j) →
          HasDerivAt (fun τ : ℝ => (r j / R) * F.energy j (native R j (y + τ • toEnergy units v))) (g j) 0 ∧
          |g j - 2 * (pairAmp y (toEnergy units v)).re| ≤ M * Real.sqrt (units.hbar * ρ) * normAmp v ∧
          |(r j / R) * F.energy j (native R j y) - e₀ y| ≤ A * e₀ y) →
        ∃ d : ℝ, HasDerivAt (fun τ : ℝ => fitted s F R (y + τ • toEnergy units v)) d 0 ∧
          |d| ≤ (M + 2 * (1 + C * A) * normAmp y) * Real.sqrt (units.hbar * ρ) * normAmp v := by
  obtain ⟨C, hC, hGate⟩ := dyadicGate_deriv_sq_sum_le
  refine ⟨C, hC, ?_⟩
  intro s hχ F R hR y v hy hv hHigh ρ hLow M A hA g hRows
  let u := toEnergy units v
  let d₀ := 2 * (pairAmp y u).re
  let m (τ : ℝ) := e₀ (y + τ • u)
  let e := R * e₀ y
  let w (j : ℕ) (E : ℝ) := s.χ j E ^ 2
  let η := M * Real.sqrt (units.hbar * ρ) * normAmp v
  have he : 0 < e := (show 0 ≤ 2 * r s.floor by unfold r; positivity).trans_lt hHigh
  obtain ⟨hu, hU⟩ := normAmp_toEnergy_low hv.1 hLow
  have hm : HasDerivAt m d₀ 0 := energyNorm_hasDerivAt_affine hy hu
  obtain ⟨N, D, hD, hResidual⟩ := fittedSchedule_sub_common_le_of_nativeResiduals s F R y u
    hy hu hHigh m hm g (η := η) (fun j hj => ⟨(hRows j hj).1, (hRows j hj).2.1⟩)
  have hm₀ : m 0 = e₀ y := by simp [m]
  have hw₀ (j : ℕ) (hj : s.χ j e = 0) : deriv (w j) e = 0 := by
    change deriv (fun t => s.χ j t ^ 2) e = 0
    rw [hχ]
    exact dyadicGate_deriv_sq_zero (by rwa [hχ] at hj)
  have hDyad : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hDyad.eventually (eventually_gt_atTop (2 * e)))
  have hSum : Summable (fun j => |deriv (w j) e|) := by
    refine summable_of_ne_finset_zero (s := Finset.range K) fun j hj => ?_
    have hOff : s.χ j e = 0 := by
      by_contra hn
      have hs := ((s.support j).2.1 (subset_tsupport _ hn)).1
      linarith only [hs, hK j (Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h)))]
    rw [hw₀ j hOff, abs_zero]
  have hWeight : 0 ≤ A * e₀ y := mul_nonneg hA (sq_nonneg _)
  have hWindow : (∑ j ∈ Finset.range N, |deriv (w j) e| *
      |(r j / R) * F.energy j (native R j y) - m 0|) ≤ C * A / R := by
    calc
      _ ≤ ∑ j ∈ Finset.range N, |deriv (w j) e| * (A * e₀ y) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : s.χ j e = 0
        · simp [hw₀ j hj]
        · rw [hm₀]
          exact mul_le_mul_of_nonneg_left (hRows j (subset_tsupport _ hj)).2.2 (abs_nonneg _)
      _ ≤ (∑' j, |deriv (w j) e|) * (A * e₀ y) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right
          (Summable.sum_le_tsum _ (fun j _ => abs_nonneg _) hSum) hWeight
      _ ≤ (C / e) * (A * e₀ y) := by
        apply mul_le_mul_of_nonneg_right _ hWeight
        simpa only [w, hχ] using hGate s.floor e he
      _ = C * A / R := by
        have hye : e₀ y ≠ 0 := fun h => he.ne' (by simp [e, h])
        dsimp only [e]
        field_simp
  have hBoundD : |D| ≤ η + C * A * |d₀| := by
    change |D| ≤ η + |R * d₀| * (∑ j ∈ Finset.range N, |deriv (w j) e| * _) at hResidual
    refine hResidual.trans ((add_le_add_right
      (mul_le_mul_of_nonneg_left hWindow (abs_nonneg (R * d₀))) η).trans_eq ?_)
    rw [abs_mul, abs_of_pos hR]
    congr 1
    field_simp
  have hd₀ : |d₀| ≤ 2 * normAmp y * (Real.sqrt (units.hbar * ρ) * normAmp v) := by
    calc
      _ ≤ 2 * (normAmp y * normAmp u) := by
        dsimp only [d₀]
        rw [abs_mul, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
        exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (pair_bound hy hu))
          (by norm_num)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hU (by unfold normAmp; positivity)
  refine ⟨D + d₀, (hD.add hm).congr_of_eventuallyEq
    (.of_forall fun τ => (sub_add_cancel _ _).symm), ?_⟩
  calc
    _ ≤ η + (1 + C * A) * |d₀| := by linarith only [abs_add_le D d₀, hBoundD]
    _ ≤ _ := (add_le_add_right (mul_le_mul_of_nonneg_left hd₀ (by positivity)) η).trans_eq
      (by dsimp only [η]; ring)

end QG.Scalar.Fields
