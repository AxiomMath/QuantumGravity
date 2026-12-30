import QG.Scalar.Dynamics.Radiation.Profiles.BroadSymbol
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadKernelCharge
import QG.Scalar.Fields.Newton.Profiles.NewtonProfileJets
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel

/-! A physical-energy bound for the Newton profile centre and a common
plateau criterion for its two occupation cutoffs. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering
open private window_weight_pair from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli
open private logFactor_eq logArgument logTransition_left from QG.Scalar.Fields.Newton.Profiles.NewtonProfileJets
open private softLabel_energy_ae from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel
open private sqAmp_weight sqAmp_nonneg sqAmp_integrable from QG.Scalar.Fields.Returns.Laws.CoherentPhysicalCharge
open private amp_density_integral from QG.Scalar.Fields.Returns.Closing.RareReturnSingleRate
open private sq_weightAmp from QG.Scalar.Laboratory.Paths.PathLoads

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

private theorem broad_profile_density_nonneg (c : Constants) (l B t : ℝ) (f : Amp)
    (k : Space3) : 0 ≤ newtonChargeWeight c l B t k * ScalarModel.sq f k := by
  apply mul_nonneg _ (sqAmp_nonneg _ _)
  unfold newtonChargeWeight
  split <;> positivity

/-- The exact frequency square controls the clipped profile centre. -/
theorem broad_profile_frequency_square (c : Constants) (l B t : ℝ) {f : Amp}
    (hf : Amplitude (weightAmp (fun k => ‖k‖) f)) :
    0 ≤ newtonProfileCentre c l B t f ∧
      newtonProfileCentre c l B t f ≤ c.length^2 * normAmp (weightAmp (fun k => ‖k‖) f)^2 := by
  rw [newtonProfileCentre, window_weight_pair, ← amp_density_integral hf, ← integral_const_mul]
  have hNonneg := broad_profile_density_nonneg c l B t f
  refine ⟨integral_nonneg hNonneg, ?_⟩
  apply integral_mono_of_nonneg (ae_of_all _ hNonneg) ((sqAmp_integrable hf).const_mul _)
  filter_upwards with k
  calc
    _ ≤ frequency c k^2 * ScalarModel.sq f k :=
      mul_le_mul_of_nonneg_right (newtonChargeWeight_le_square c l B t k) (sqAmp_nonneg _ _)
    _ = _ := by rw [sq_weightAmp, frequency, mul_pow, mul_assoc]

/-- One physical Fourier moment controls the clipped profile centre. -/
theorem broad_profile_energy_square (c : Constants) (l B t : ℝ) {y : Amp} (hy : X 1 y) :
    0 ≤ newtonProfileCentre c l B t (toAmp c y) ∧
      newtonProfileCentre c l B t (toAmp c y) ≤ (c.length^2/c.hbar)*xNorm 1 y^2 := by
  have hNonneg := broad_profile_density_nonneg c l B t (toAmp c y)
  rw [newtonProfileCentre, window_weight_pair, xNorm, ← amp_density_integral hy,
    ← integral_const_mul]
  refine ⟨integral_nonneg hNonneg, ?_⟩
  apply integral_mono_of_nonneg (ae_of_all _ hNonneg) ((sqAmp_integrable hy).const_mul _)
  filter_upwards [softLabel_energy_ae c y] with k hk
  have hWeight : xWeight 1 (toEnergy c (toAmp c y)) k = xWeight 1 y k :=
    congrArg (bracket k ^ (1 : ℕ) • ·) hk
  have hSquare : ScalarModel.sq (xWeight 1 y) k =
      ScalarModel.sq (xWeight 1 (toEnergy c (toAmp c y))) k := by
    simp only [ScalarModel.sq, hWeight]
  calc
    _ ≤ frequency c k^2 * ScalarModel.sq (toAmp c y) k :=
      mul_le_mul_of_nonneg_right (newtonChargeWeight_le_square c l B t k) (sqAmp_nonneg _ _)
    _ = c.length^2 * (‖k‖^2 * ScalarModel.sq (toAmp c y) k) := by
      rw [frequency, mul_pow, mul_assoc]
    _ ≤ c.length^2 * ((bracket k^2 * ‖k‖) * ScalarModel.sq (toAmp c y) k) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg c.length)
      apply mul_le_mul_of_nonneg_right _ (sqAmp_nonneg _ _)
      rw [bracket, Real.sq_sqrt (by positivity), pow_two ‖k‖]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      nlinarith [sq_nonneg (‖k‖ - 1)]
    _ = _ := by
      rw [hSquare, sqAmp_weight, Nat.mul_one]
      field_simp [c.quantum.ne']

/-- The square-root stage weight puts each occupation centre inside its plateau. -/
theorem broad_plateau_of_bound {c : Constants} {N : ℕ}
    (w : SplittingWindows N c) {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a)
    {K : ℝ} (hK : 0 < K) :
    ∃ ε > (0 : ℝ), ∀ (l B : ℝ) (i : ℕ) {f : Amp} {d : ℝ},
      (∀ t, 0 ≤ newtonProfileCentre c l B t f ∧ newtonProfileCentre c l B t f ≤ K*d^2) →
      d^2 * Real.sqrt (1 + w.J i) ≤ ε →
      let s := idealColourCutRadius w i
      let u := w.J i
      let x := newtonProfileCentre c l B (1 / s) f
      let z := newtonProfileCentre c l B (u^32 / s) f
      (newtonColourLogFactor δ a u =ᶠ[𝓝 x] (fun _ => 1)) ∧
        (newtonColourAffineFactor δ u =ᶠ[𝓝 z] (fun _ => 1)) := by
  let M := max (a * K) K
  have hM : 0 < M := hK.trans_le (le_max_right _ _)
  let ε := (δ^2 / 8) / M
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hεM : M * ε = δ^2 / 8 := by
    dsimp only [ε]
    rw [mul_comm M, div_mul_cancel₀ _ hM.ne']
  refine ⟨ε, hε, ?_⟩
  intro l B i f d hBound hn s u x z
  have hu : 1 < u := (by norm_num : (1 : ℝ) < 3).trans_le (w.stage i).1
  have hu₀ : 0 < u := zero_lt_one.trans hu
  have hRoot : Real.sqrt u ≤ Real.sqrt (1 + u) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)
  have hScaled (t : ℝ) {D v : ℝ} (hD : 0 ≤ D) (hDM : D * K ≤ M)
      (hv₀ : 0 ≤ v) (hv : v ≤ Real.sqrt (1 + u)) :
      D * newtonProfileCentre c l B t f * v ≤ δ^2 / 8 := calc
    _ ≤ D * (K * d^2) * v :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hBound t).2 hD)
        hv₀
    _ = (D * K) * d^2 * v := by ring
    _ ≤ (M * d^2) * Real.sqrt (1 + u) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hDM (sq_nonneg _)) hv
        hv₀ (mul_nonneg hM.le (sq_nonneg _))
    _ = M * (d^2 * Real.sqrt (1 + u)) := mul_assoc _ _ _
    _ ≤ M * ε := mul_le_mul_of_nonneg_left hn hM.le
    _ = _ := hεM
  have hδ₂ : 0 < δ^2 := pow_pos hδ 2
  have hx : a * |x| * Real.sqrt u < δ^2 := by
    rw [abs_of_nonneg (hBound (1 / s)).1]
    exact (hScaled (1 / s) ha.le (le_max_left _ _) (Real.sqrt_nonneg _) hRoot).trans_lt
      (by linarith)
  have huPow : u^(1/64 : ℝ) ≤ Real.sqrt (1 + u) := calc
    _ ≤ u^(1/2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu.le (by norm_num)
    _ = Real.sqrt u := (Real.sqrt_eq_rpow _).symm
    _ ≤ _ := hRoot
  have hz : u^(1/64 : ℝ) * z < δ^2 / 4 := by
    have h := hScaled (u^32 / s) (D := 1) zero_le_one
      (by simpa only [one_mul] using le_max_right (a * K) K)
      (Real.rpow_nonneg hu₀.le _) huPow
    rw [mul_comm]
    exact (by simpa only [one_mul, z] using h : z * u^(1/64 : ℝ) ≤ δ^2 / 8).trans_lt
      (by linarith)
  have hLogContinuous : Continuous (fun q : ℝ => a * |q| * Real.sqrt u) :=
    (continuous_abs.const_mul a).mul_const (Real.sqrt u)
  have hAffineContinuous : Continuous (fun y : ℝ => u^(1/64 : ℝ) * y) :=
    continuous_id.const_mul _
  refine ⟨?_, ?_⟩
  · filter_upwards [hLogContinuous.continuousAt.eventually_lt_const hx] with q hq
    rw [logFactor_eq]
    by_cases hq₀ : q = 0
    · rw [ite_eq_left hq₀]
    rw [ite_eq_right hq₀]
    apply logTransition_left
    have hRatio : a * |q| / δ^2 ≤ (Real.sqrt u)⁻¹ := by
      rw [← one_div, le_div_iff₀ (Real.sqrt_pos.2 hu₀), div_mul_eq_mul_div]
      exact (div_le_one hδ₂).2 hq.le
    have hLog : Real.log (a * q / δ^2) ≤ (-1/2:ℝ) * Real.log u := calc
      _ = Real.log (a * |q| / δ^2) := by
        rw [← Real.log_abs (a * q / δ^2), abs_div, abs_mul, abs_of_pos ha, abs_of_pos hδ₂]
      _ ≤ Real.log (Real.sqrt u)⁻¹ :=
        Real.log_le_log (div_pos (mul_pos ha (abs_pos.mpr hq₀)) hδ₂) hRatio
      _ = _ := by rw [Real.log_inv, Real.sqrt_eq_rpow, Real.log_rpow hu₀]; ring
    exact (div_le_iff₀ (Real.log_pos hu)).2 hLog
  · filter_upwards [hAffineContinuous.continuousAt.eventually_lt_const hz] with y hy
    have h := newtonColourCut_one δ a u 0 y hδ ha hu le_rfl
      (by rw [mul_zero]; positivity) hy.le
    simpa [newtonColourAffineFactor, newtonColourCut] using h

end QG.Scalar.Dynamics.Radiation
