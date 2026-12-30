import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyReading
import QG.Scalar.Fields.Newton.Activation.NewtonOrderedValue
import QG.Scalar.Fields.Newton.Activation.NewtonSoftReadingLimit

/-! Energy and momentum limits for the actual lower-edge and reserve readings. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields Scattering Canonical.CellRegion Canonical.RadialDelay

open private trialOrderedSubtractionFilter from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedMeasurements
open private trialLength_pos from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicTaylor
open private ampLp_weighted_intensity from QG.Scalar.Fields.Newton.Activation.NewtonSoftReadingLimit
open private window_weight_pair from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli

set_option autoImplicit false

private theorem ordered_filters_eventually (F : Profiles) {j : ℕ → ℕ} {u h : ℕ → ℝ}
    {v q : ℝ} (hj : Tendsto j atTop atTop) (hh : Tendsto h atTop atTop)
    (hv : 0 < v) (hu : Tendsto u atTop (𝓝 v)) (hq : 0 < q) :
    ∀ᶠ n in atTop, trialThetaAtLowerEdge F (j n) q (u n) = 1 ∧
      trialOrderedSubtractionFilter (h n) (u n) = 1 := by
  have hv₂ := half_pos hv
  have hjR : Tendsto (fun n => (j n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hj
  have hExp : Tendsto (fun n => Real.exp ((j n : ℝ) ^ 4)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp hjR)
  have hBand : Tendsto (fun n => 8 * (j n : ℝ) ^ (3 / 4 : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : 0 < (3 / 4 : ℝ))).comp hjR).const_mul_atTop (by norm_num)
  filter_upwards [hu.eventually (eventually_gt_nhds (half_lt_self hv)),
    hu.eventually (eventually_lt_nhds (show v < v + 1 by linarith)),
    hExp.eventually_ge_atTop (2 * q / (v / 2)),
    hBand.eventually_ge_atTop (max 1 (Real.log (v + 1))),
    hh.eventually_ge_atTop ((v / 2)⁻¹), hh.eventually_ge_atTop (2 * (v + 1))]
    with n huLo huHi hjExp hjBand hhLo hhHi
  have hStep : 2 ≤ u n * Real.exp ((j n : ℝ) ^ 4) / q := (le_div_iff₀ hq).mpr (calc
    2 * q ≤ Real.exp ((j n : ℝ) ^ 4) * (v / 2) := (div_le_iff₀ hv₂).mp hjExp
    _ ≤ u n * Real.exp ((j n : ℝ) ^ 4) := by
      rw [mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_right huLo.le (Real.exp_pos _).le)
  have hBand₀ : 0 ≤ 8 * (j n : ℝ) ^ (3 / 4 : ℝ) :=
    zero_le_one.trans ((le_max_left _ _).trans hjBand)
  have hLog : Real.log (max 1 (u n)) ≤ 8 * (j n : ℝ) ^ (3 / 4 : ℝ) :=
    (Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _))
      (max_le (by linarith) huHi.le)).trans ((le_max_right _ _).trans hjBand)
  have hTurn := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hLog) hBand₀
  constructor
  · rw [trialThetaAtLowerEdge, F.stepUpper _ hStep, one_mul, trialUpperEdge,
      bandScale, Real.log_exp, F.turnLower _ hTurn, Real.cos_zero]
  · have hPos : 0 < h n := (inv_pos.mpr hv₂).trans_le hhLo
    have hLo : 1 ≤ h n * u n := by
      calc
        1 = (v / 2)⁻¹ * (v / 2) := (inv_mul_cancel₀ hv₂.ne').symm
        _ ≤ h n * u n := mul_le_mul hhLo huLo.le hv₂.le hPos.le
    have hHi : u n / h n ≤ 1 / 2 :=
      (div_le_iff₀ hPos).mpr (by linarith)
    rw [trialOrderedSubtractionFilter, Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by rw [mul_div_assoc]; linarith), one_mul]

private def orderedWeight (F : Profiles) (j : ℕ) (q h ω : ℝ) (k : Space3) (i : Fin 5) : ℝ :=
  let t := trialThetaAtLowerEdge F j q ω ^ 2
  ![t, t * unitDirection k 0, t * unitDirection k 1, t * unitDirection k 2,
    trialOrderedSubtractionFilter h ω ^ 2] i

private theorem ordered_symbol_at {c : Constants} (F : Profiles) (j : ℕ) (q h : ℝ)
    {L r : ℝ} (hL : 0 < L) (hr : 0 < r) (i : Fin 5) {k : Space3} (hk : k ≠ 0) :
    newtonEnergyReadingSymbol c L r (newtonOrderedLeg c F j q r h i) k =
      (L / r / c.mass) * orderedWeight F j q h ((L / r)⁻¹ * (c.length * ‖k‖)) k i := by
  have hω : omega c r (L⁻¹ • k) = (L / r)⁻¹ * (c.length * ‖k‖) := by
    rw [omega, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hL).le, inv_div, div_eq_mul_inv]
    ring
  have hDir : unitDirection (L⁻¹ • k) = unitDirection k := by
    unfold unitDirection
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hL).le, mul_inv, smul_smul]
    congr 1
    rw [mul_comm _ ‖k‖⁻¹, mul_assoc, inv_inv, mul_inv_cancel₀ hL.ne', mul_one]
  change L ^ 2 * (legEnergy c (L⁻¹ • k) *
    orderedWeight F j q h (omega c r (L⁻¹ • k)) (L⁻¹ • k) i / r) /
      (c.hbar * ‖k‖) = _
  have hw (ω : ℝ) :
      orderedWeight F j q h ω (L⁻¹ • k) i = orderedWeight F j q h ω k i := by
    simp only [orderedWeight, hDir]
  rw [hω, hw, legEnergy, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hL).le]
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hk₀ := norm_pos_iff.mpr hk
  have hħ := c.quantum
  field_simp

/-- Each of the five actual ordered readings tends to its energy or
momentum coordinate for a fixed positive lower-edge factor. -/
theorem newton_ordered_reading_limit (c : Constants) (F : Profiles)
    {j : ℕ → ℕ} {L r h : ℕ → ℝ} {s q : ℝ} (hj : Tendsto j atTop atTop)
    (hh : Tendsto h atTop atTop) (hL : ∀ n, 0 < L n) (hr : ∀ n, 0 < r n)
    (hs : 0 < s) (hq : 0 < q) (hRatio : Tendsto (fun n => L n / r n) atTop (𝓝 s))
    {f : ℕ → Amp} {y : Amp} (hE : ∀ n, Amplitude (toEnergy c (f n))) (hy : Amplitude y)
    (hY : Tendsto (fun n => normAmp (toEnergy c (f n) - y)) atTop (𝓝 0)) (i : Fin 5) :
    Tendsto (fun n => newtonReading (f n) (L n) (r n)
      (newtonOrderedLeg c F (j n) q (r n) (h n) i)) atTop
      (𝓝 (s / c.mass * ∫ k,
        ![1, unitDirection k 0, unitDirection k 1, unitDirection k 2, 1] i * ScalarModel.sq y k)) := by
  let w (n : ℕ) := newtonOrderedLeg c F (j n) q (r n) (h n) i
  let A (n : ℕ) := L n / r n / c.mass
  let d (n : ℕ) (k : Space3) := newtonEnergyReadingSymbol c (L n) (r n) (w n) k / A n
  let D (k : Space3) := ![1, unitDirection k 0, unitDirection k 1, unitDirection k 2, 1] i
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hA (n : ℕ) : 0 < A n := div_pos (div_pos (hL n) (hr n)) hm
  have hw (n : ℕ) : Measurable (w n) := newtonOrderedLeg_measurable _ _ _ _ _ _ _
  have hW (n : ℕ) := abs_newtonOrderedLeg_le c F (j n) q (r n) (h n) i
  have hMeas (n : ℕ) : AEStronglyMeasurable (d n) volume :=
    ((newtonEnergyReadingSymbol_measurable c (hw n)).div_const (A n)).aestronglyMeasurable
  have hBound (n : ℕ) : ∀ᵐ k ∂(volume : Measure Space3), |d n k| ≤ 1 := by
    refine ae_of_all _ fun k => ?_
    dsimp only [d]
    rw [abs_div, abs_of_pos (hA n), div_le_iff₀ (hA n), one_mul]
    simpa only [A, div_eq_mul_inv, one_mul] using
      newtonEnergyReadingSymbol_bound (hL n) (hr n) (one_div_nonneg.mpr hm.le) (hw n) (hW n) k
  have hLim : ∀ᵐ k ∂(volume : Measure Space3), Tendsto (fun n => d n k) atTop (𝓝 (D k)) := by
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
    have hPos : 0 < s⁻¹ * (c.length * ‖k‖) :=
      mul_pos (inv_pos.mpr hs) (mul_pos (trialLength_pos (c := c)) (norm_pos_iff.mpr hk))
    have hInv : Tendsto (fun n => (L n / r n)⁻¹) atTop (𝓝 s⁻¹) :=
      (continuousAt_inv₀ hs.ne').tendsto.comp hRatio
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ordered_filters_eventually F hj hh hPos
      (hInv.mul_const (c.length * ‖k‖)) hq] with n hn
    dsimp only [d, w]
    rw [ordered_symbol_at F (j n) q (h n) (hL n) (hr n) i hk]
    change D k = (A n * orderedWeight F (j n) q (h n) _ k i) / A n
    rw [mul_comm (A n), mul_div_cancel_right₀ _ (hA n).ne', orderedWeight,
      hn.1, hn.2, one_pow, one_mul, one_mul, one_mul]
  have hI := newton_weighted_intensity_limit (fun n => ampLp (toEnergy c (f n))) (ampLp y) d
    ((ampLp_tendsto hE hy).mpr hY) (Eventually.of_forall hMeas) (Eventually.of_forall hBound) hLim
  rw [ampLp_weighted_intensity y hy D] at hI
  have hInt : Tendsto (fun n => ∫ k, d n k * ScalarModel.sq (toEnergy c (f n)) k) atTop
      (𝓝 (∫ k, D k * ScalarModel.sq y k)) :=
    hI.congr fun n => ampLp_weighted_intensity _ (hE n) _
  refine ((hRatio.div_const c.mass).mul hInt).congr fun n => ?_
  change A n * (∫ k, d n k * ScalarModel.sq (toEnergy c (f n)) k) =
    newtonReading (f n) (L n) (r n) (w n)
  rw [← newtonEnergyReading_physical (hL n) (hr n) (hw n) (hW n), window_weight_pair,
    ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun k => ?_
  dsimp only [d]
  rw [← mul_assoc, mul_div_cancel₀ _ (hA n).ne']

end QG.Scalar.Laboratory
