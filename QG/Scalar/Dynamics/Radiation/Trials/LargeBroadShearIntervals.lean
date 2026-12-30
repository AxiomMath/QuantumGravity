import QG.Scalar.Dynamics.Einstein.Opening.OpeningIntervals
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleInput

/-! Thin energy-interval estimates for fixed incident labels and their fitted shears. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Boson.Labels Fields Einstein
open Canonical.RadialDelay (legEnergy)
open private opening_shear_drift_interval from QG.Scalar.Dynamics.Einstein.Opening.OpeningShearIntervals
open private normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

private theorem broad_energy_amplitude (c : Constants) {f : Amp}
    (hf : Amplitude f) (hfW : Amplitude (weightAmp (labelWeight 1) f)) :
    Amplitude (toEnergy c f) := by
  have he : xWeight 0 (toEnergy c f) = toEnergy c f := by
    funext k
    change ScalarModel.bracket k ^ (0 : ℕ) • toEnergy c f k = _
    rw [pow_zero, one_smul]
  exact he ▸ (QG.Scalar.Laboratory.newton_energy_label c 0 hf hfW).1

/-- A fitted shear preserves the short-interval bound on the incident sequence. -/
theorem broad_shear_intervals {c : Constants} (A : Shear c) {L b : ℕ → ℝ} {x : ℕ → Amp}
    (hp : ∀ n, 0 < L n) (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hx : Einstein.MiddleInput b x) (hi : Einstein.OpeningIntervals c L x) :
    Einstein.OpeningIntervals c L (fun n => responseLargeKickCenterLabel A (hp n) (x n)) := by
  obtain ⟨D, hD, hInput⟩ := hx.size 1
  obtain ⟨K, hK, hInterval⟩ := hi
  obtain ⟨C, hC, hDrift⟩ := opening_shear_drift_interval A
  refine ⟨K + C * D^2, by positivity, ?_⟩
  filter_upwards [hL.eventually (opening_interval_volume c), hL.eventually_ge_atTop 1,
    hb.eventually_lt_const zero_lt_one, hInput, hInterval]
    with n hVol hOne hb₁ hWeight hIncident
  intro lo hi hlo hOrder hHi hWidth
  let S := (legEnergy c) ⁻¹' Icc lo hi
  let f := x n
  let q := ((L n)⁻¹ : ℝ) • (dilationFrame (hp n)).symm
    ((A.form (shift (dilate (L n) (L n • f)))).drift (-1 / c.hbar))
  let y := toEnergy c (responseLargeKickCenterLabel A (hp n) f)
  change normAmp (S.indicator y) ≤ _
  have hS : MeasurableSet S := measurableSet_Icc.preimage (by unfold legEnergy; fun_prop)
  have hEven (k : Space3) : k ∈ S ↔ -k ∈ S := by simp [S, legEnergy, norm_neg]
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hBound : ∃ R, ∀ k ∈ S, ‖k‖ ≤ R := by
    refine ⟨hi * c.mass / c.hbar, fun k hk => ?_⟩
    have h := (div_le_iff₀ hm).mp (show c.hbar * ‖k‖ / c.mass ≤ hi from hk.2)
    exact (le_div_iff₀ c.quantum).mpr (by simpa only [mul_comm ‖k‖] using h)
  obtain ⟨hFin, hSmall⟩ := hVol lo hi hlo hOrder hHi hWidth
  obtain ⟨hd, hdN⟩ := hDrift (hp n) (hx.valid n) (hx.weighted n 1) hS hFin hEven hBound
  change Amplitude (S.indicator (toEnergy c (configuration q))) at hd
  change normAmp (S.indicator (toEnergy c (configuration q))) ≤ _ at hdN
  have hy : S.indicator y =ᵐ[volume]
      S.indicator (toEnergy c f) + S.indicator (toEnergy c (configuration q)) := by
    filter_upwards [config_smul ((L n)⁻¹) ((dilationFrame (hp n)).symm
      ((A.form (shift (dilate (L n) (L n • f)))).drift (-1 / c.hbar)))] with k hk
    by_cases hkS : k ∈ S
    · simp only [indicator_of_mem hkS, y, toEnergy, weightedAmp, responseLargeKickCenterLabel,
        Pi.add_apply, smul_add, q, hk, Complex.ofReal_inv]
    · simp only [indicator_of_notMem hkS, Pi.add_apply, add_zero]
  have hBoth : normAmp (S.indicator y) ≤
      normAmp (S.indicator (toEnergy c f)) + normAmp (S.indicator (toEnergy c (configuration q))) := by
    have hfE := amplitude_indicator (broad_energy_amplitude c (hx.valid n) (hx.weighted n 1)) hS
    rw [normAmp_congr hy, ← ampLp_norm (amplitude_add hfE hd), ampLp_add hfE hd,
      ← ampLp_norm hfE, ← ampLp_norm hd]
    exact norm_add_le _ _
  have hRoot : Real.sqrt (volume.real S) ≤ L n^(-1/200 : ℝ) := by
    refine (Real.sqrt_le_sqrt hSmall).trans ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hp n).le]
    exact Real.rpow_le_rpow_of_exponent_le hOne (by norm_num)
  have hD₁ : normAmp (weightAmp (labelWeight 1) f) ≤ D :=
    hWeight.trans (mul_le_of_le_one_right hD hb₁.le)
  calc
    _ ≤ K * L n^(-1/200 : ℝ) +
        C * Real.sqrt (volume.real S) * normAmp (weightAmp (labelWeight 1) f)^2 :=
      hBoth.trans (add_le_add (hIncident lo hi hlo hOrder hHi hWidth) hdN)
    _ ≤ K * L n^(-1/200 : ℝ) + C * L n^(-1/200 : ℝ) * D^2 := by
      apply add_le_add le_rfl
      exact mul_le_mul (mul_le_mul_of_nonneg_left hRoot hC)
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hD₁ 2) (sq_nonneg _) (by positivity)
    _ = _ := by ring

private theorem broad_label_energy_sup (c : Constants) (z : Label) :
    ∃ D ≥ (0 : ℝ), ∀ k i, ‖toEnergy c (amplitude c.hbar z) k i‖ ≤ D := by
  let P (i : Component) :=
    SchwartzMap.seminorm ℝ 1 0 (transformSchwartz (sliceComponent i z.1)) +
    SchwartzMap.seminorm ℝ 0 0 (transformSchwartz (sliceComponent i z.2))
  have hP (i : Component) : 0 ≤ P i := add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  refine ⟨∑ i, P i, Finset.sum_nonneg fun i _ => hP i, fun k i => ?_⟩
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => hP i) (Finset.mem_univ i))
  by_cases hk : k = 0
  · subst k
    simp only [toEnergy, weightedAmp, norm_zero, mul_zero, Real.sqrt_zero, zero_smul, Pi.zero_apply]
    exact hP i
  have hr := norm_pos_iff.mpr hk
  have ht : 0 < c.hbar * ‖k‖ := mul_pos c.quantum hr
  have hRatio : Real.sqrt (c.hbar * ‖k‖) / Real.sqrt (2 * c.hbar * ‖k‖) ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr (by linarith only [ht] : 0 < 2*c.hbar*‖k‖))]
    exact Real.sqrt_le_sqrt (by linarith only [ht])
  simp only [toEnergy, weightedAmp, amplitude, Pi.smul_apply, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_div, Complex.norm_real]
  rw [mul_div_left_comm]
  have hNum : ‖(‖k‖ : ℂ) * fourierSlice z.1 k i + Complex.I * fourierSlice z.2 k i‖ ≤ P i := by
    apply (norm_add_le _ _).trans
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg k), Complex.norm_I, one_mul,
      fourierSlice_component, P]
    exact add_le_add (by simpa only [pow_one, norm_iteratedFDeriv_zero] using
      SchwartzMap.le_seminorm ℝ 1 0 (transformSchwartz (sliceComponent i z.1)) k)
      (SchwartzMap.norm_le_seminorm ℝ _ _)
  exact (mul_le_of_le_one_right (norm_nonneg _) hRatio).trans hNum

/-- A shrinking real multiple of a fixed smooth label has thin-interval bounds of either sign. -/
theorem broad_label_intervals (c : Constants) {L b : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hb : Tendsto b atTop (𝓝 0)) (z : Label) :
    Einstein.OpeningIntervals c L (fun n => b n • amplitude c.hbar z) := by
  obtain ⟨D, hD, hSup⟩ := broad_label_energy_sup c z
  refine ⟨D, hD, ?_⟩
  filter_upwards [hL.eventually (opening_interval_norm c), hL.eventually_ge_atTop 1,
    hb.eventually_lt_const zero_lt_one, hb.eventually_const_lt (by norm_num : (-1 : ℝ) < 0)]
    with n hInterval hOne hb₁ hb₀
  intro lo hi hlo hOrder hHi hWidth
  let y := toEnergy c (b n • amplitude c.hbar z)
  have hScale : y = b n • toEnergy c (amplitude c.hbar z) := by
    funext k
    simpa only [y, toEnergy, weightedAmp, Pi.smul_apply] using
      (smul_comm (Real.sqrt (c.hbar * ‖k‖)) (b n) (amplitude c.hbar z k))
  have hy : Amplitude y := by
    dsimp only [y]
    rw [← amplitude_smul_label]
    exact broad_energy_amplitude c (amplitude_valid c.quantum _) (weighted_amplitude_valid 1 c.quantum _)
  have hNorm := hInterval lo hi hlo hOrder hHi hWidth hy hD (ae_of_all _ fun k _ i => by
    rw [hScale, Pi.smul_apply, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨hb₀.le, hb₁.le⟩)).trans (hSup k i))
  refine hNorm.trans ?_
  rw [mul_comm D]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hOne (by norm_num)) hD

end QG.Scalar.Dynamics.Radiation
