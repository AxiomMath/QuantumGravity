import QG.Scalar.Geometry.CalibrationNative.RegisteredCalibrationNativeLow
import QG.Scalar.Integration.Calibration.SelectedCutCenterWeights
import QG.Scalar.Integration.Calibration.SelectedReceiverOffScaleGaussian
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockReferenceBounds

/-! The exact comoving upper cutoff and its scalar energy floor. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry

open QG.Scalar.Integration

open ScalarModel ScalarModel.BH Boson QG.Scalar.Fields QG.Scalar.Geometry
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private weighted_amp_smul normAmp_smul_eq from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget
open private weightAmp_budget labelWeight_ge_one from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private ordinaryFreeEnergyCenter_eq_normAmp_sq from QG.Scalar.Integration.Calibration.SelectedCutScalarCenter
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

open private smooth_amplitude from QG.Scalar.Geometry.CalibrationNative.NativePreparedScalarCurrent
open private free_energy_center_pair from QG.Scalar.Integration.Calibration.OrdinaryEnergyConjugation

set_option autoImplicit false

/-- The upper physical cutoff `L^(-19/20)` in normalized coordinates. -/
def calibrationNativeComovingCut (L : ℝ) (f : Amp) : Amp :=
  {k : Space3 | ‖k‖ ≤ L ^ (20⁻¹ : ℝ)}.indicator f

private theorem calibrationNativeComovingCut_eq_truncation {L : ℝ} (hL : 0 < L) (f : Amp) :
    dilate L (L • calibrationNativeComovingCut L f) =
      calibrationNativeTruncatedLabel L (dilate L (L • f)) := by
  have hExp : L ^ (20⁻¹ : ℝ) = L * L ^ (-(19 / 20) : ℝ) := by
    calc
      _ = L ^ (1 + (-(19 / 20)) : ℝ) := by norm_num
      _ = _ := by rw [Real.rpow_add hL, Real.rpow_one]
  funext k i
  have he : ‖L • k‖ ≤ L ^ (20⁻¹ : ℝ) ↔ ‖k‖ ≤ L ^ (-(19 / 20) : ℝ) := by
    rw [norm_smul, Real.norm_of_nonneg hL.le, hExp, mul_le_mul_iff_right₀ hL]
  by_cases hk : ‖k‖ ≤ L ^ (-(19 / 20) : ℝ)
  · have h₁ : L • k ∈ {k : Space3 | ‖k‖ ≤ L ^ (20⁻¹ : ℝ)} := he.mpr hk
    have h₂ : k ∈ {k : Space3 | ‖k‖ ≤ L ^ (-(19 / 20) : ℝ)} := hk
    simp [calibrationNativeComovingCut, calibrationNativeTruncatedLabel, dilate, h₁, h₂]
  · have h₁ : L • k ∉ {k : Space3 | ‖k‖ ≤ L ^ (20⁻¹ : ℝ)} := fun t => hk (he.mp t)
    have h₂ : k ∉ {k : Space3 | ‖k‖ ≤ L ^ (-(19 / 20) : ℝ)} := hk
    simp [calibrationNativeComovingCut, calibrationNativeTruncatedLabel, dilate, h₁, h₂]

private theorem calibrationNativeComovingCut_valid (L : ℝ) {f : Amp} (hf : Amplitude f) :
    Amplitude (calibrationNativeComovingCut L f) := by
  let I : Set Space3 := {k | ‖k‖ ≤ L ^ (20⁻¹ : ℝ)}
  have hI : MeasurableSet I := measurableSet_le (by fun_prop) measurable_const
  refine ⟨fun i => ?_, hf.2.mono (fun k hk => ?_)⟩
  · convert (hf.1 i).indicator hI.nullMeasurableSet using 1
    funext k
    change I.indicator f k i = I.indicator (fun z => f z i) k
    by_cases hk : k ∈ I <;> simp [hk]
  · change Screen k (I.indicator f k)
    by_cases hk' : k ∈ I
    · rwa [indicator_of_mem hk']
    · rw [indicator_of_notMem hk']
      exact screen_zero k

private theorem calibrationNativeComovingCut_scalar (L : ℝ) {f : Amp} (hf : ScalarOnly f) :
    ScalarOnly (calibrationNativeComovingCut L f) := by
  filter_upwards [hf] with k hk i j
  by_cases h : k ∈ {k : Space3 | ‖k‖ ≤ L ^ (20⁻¹ : ℝ)} <;>
    simp [calibrationNativeComovingCut, h, hk i j]

private theorem calibrationNativeComovingCut_weight (L : ℝ) (w : Space3 → ℝ) (f : Amp) :
    weightAmp w (calibrationNativeComovingCut L f) = calibrationNativeComovingCut L (weightAmp w f) := by
  funext k
  by_cases h : k ∈ {k : Space3 | ‖k‖ ≤ L ^ (20⁻¹ : ℝ)} <;>
    simp [calibrationNativeComovingCut, weightAmp, h]

private theorem calibrationNativeComovingCut_contract (L : ℝ) {f : Amp} (hf : Amplitude f) :
    normAmp (calibrationNativeComovingCut L f) ≤ normAmp f := by
  apply normAmp_le_of_component_le (calibrationNativeComovingCut_valid L hf) hf
  intro k i
  by_cases h : k ∈ {k : Space3 | ‖k‖ ≤ L ^ (20⁻¹ : ℝ)} <;>
    simp [calibrationNativeComovingCut, h]

private theorem calibrationNativeComovingCut_add (L : ℝ) (f v : Amp) :
    calibrationNativeComovingCut L (f + v) =
      calibrationNativeComovingCut L f + calibrationNativeComovingCut L v := by
  funext k
  by_cases h : k ∈ {k : Space3 | ‖k‖ ≤ L ^ (20⁻¹ : ℝ)} <;>
    simp [calibrationNativeComovingCut, h]

private theorem calibrationEnergyWeight_budget (c : Constants) {f : Amp} (hf : Amplitude f)
    (hfW : Amplitude (weightAmp (labelWeight 1) f)) :
    Amplitude (toEnergy c f) ∧
    normAmp (toEnergy c f) ≤ Real.sqrt c.hbar * normAmp (weightAmp (labelWeight 1) f) := by
  change Amplitude (weightAmp (fun k => Real.sqrt (c.hbar * ‖k‖)) f) ∧ _
  refine weightAmp_budget hf (by fun_prop) hfW (Real.sqrt_nonneg _) (fun k => ?_)
  have hW : 1 + ‖k‖ ≤ labelWeight 1 k := by
    unfold labelWeight
    rw [pow_one]
    exact le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
  rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg ((zero_le_one.trans (labelWeight_ge_one 1 k))),
    Real.sqrt_mul c.quantum.le]
  exact mul_le_mul_of_nonneg_left
    ((Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg k]⟩).trans hW)
    (Real.sqrt_nonneg _)

/-- A scalar label with energy at least `η` after the upper cutoff gives
that same lower bound, squared, for the exact ordinary center. -/
theorem calibrationNativeCutCenter_floor {c : Constants} (E : Shear c)
    {L : ℝ} (hL : 1 ≤ L) {f : Amp} (hf : Amplitude f) (hs : ScalarOnly f)
    (hfW : Amplitude (weightAmp (labelWeight 1) f)) {η : ℝ} (hη : 0 ≤ η)
    (hFloor : η ≤ normAmp (toEnergy c (calibrationNativeComovingCut L f))) :
    η^2 ≤ ordinaryFreeEnergyCenter c.hbar
      (selectedCutCenter E L (calibrationNativeTruncatedLabel L (dilate L (L • f)))) := by
  let F := calibrationNativeComovingCut L f
  have hFp := calibrationNativeComovingCut_valid L hf
  have hFsc := calibrationNativeComovingCut_scalar L hs
  have hFw : Amplitude (weightAmp (labelWeight 1) F) := by
    rw [calibrationNativeComovingCut_weight]
    exact calibrationNativeComovingCut_valid L hfW
  let g := dilate L (L • F)
  let a := L⁻¹ • dilate L⁻¹ (configuration ((E.form (shift g)).drift (-1 / c.hbar)))
  have hL₀ := zero_lt_one.trans_le hL
  have hg : Amplitude g := dilate_valid hL₀ (line_valid hFp L)
  have ha : Amplitude a := line_valid
    (dilate_valid (inv_pos.mpr hL₀) (config_valid _)) _
  obtain ⟨_, _, hW⟩ := cutWeyl_drift_weightedBudget E 1
  have haW : Amplitude (weightAmp (labelWeight 1) a) := by
    change Amplitude (weightAmp _ (((L⁻¹ : ℝ) : ℂ) • dilate L⁻¹
      (configuration ((E.form (shift g)).drift (-1 / c.hbar)))))
    rw [weighted_amp_smul]
    exact amplitude_smul _ (labelWeight_dilate_valid _ (inv_pos.mpr hL₀) (config_valid _) (hW hg).1)
  have hFE := (calibrationEnergyWeight_budget c hFp hFw).1
  have haE := (calibrationEnergyWeight_budget c ha haW).1
  rw [← calibrationNativeComovingCut_eq_truncation hL₀,
    selectedCutCenter_scalar_energy E hL₀ hFp hFsc hFE haE,
    ordinaryFreeEnergyCenter_eq_normAmp_sq _ hFE, ordinaryFreeEnergyCenter_eq_normAmp_sq _ haE]
  exact (pow_le_pow_left₀ hη hFloor 2).trans (le_add_of_nonneg_right (sq_nonneg _))

private theorem calibrationNativeComovingCut_energy {c : Constants} (L : ℝ) (f : Amp) :
    toEnergy c (calibrationNativeComovingCut L f) = calibrationNativeComovingCut L (toEnergy c f) :=
  calibrationNativeComovingCut_weight L (fun k => Real.sqrt (c.hbar * ‖k‖)) f

private theorem calibrationNativeComovingCut_energyTail {c : Constants} {L : ℝ} (hL : 0 < L)
    {f : Amp} (hf : Amplitude f) (hfW : Amplitude (weightAmp (labelWeight 1) f))
    (hfW₂ : Amplitude (weightAmp (labelWeight 2) f)) :
    normAmp (toEnergy c f - toEnergy c (calibrationNativeComovingCut L f)) ≤
      (Real.sqrt c.hbar / L^(20⁻¹ : ℝ)) * normAmp (weightAmp (labelWeight 2) f) := by
  let Y := toEnergy c f
  let B := L^(20⁻¹ : ℝ)
  let R := Real.sqrt c.hbar / B
  have hY : Amplitude Y := (calibrationEnergyWeight_budget c hf hfW).1
  have hB : 0 < B := Real.rpow_pos_of_pos hL _
  have hR : 0 ≤ R := div_nonneg (Real.sqrt_nonneg _) hB.le
  rw [calibrationNativeComovingCut_energy]
  rw [← show normAmp ((R : ℂ) • weightAmp (labelWeight 2) f) =
    R * normAmp (weightAmp (labelWeight 2) f) by
      rw [normAmp_smul_eq hfW₂, Complex.norm_real, Real.norm_of_nonneg hR]]
  refine normAmp_le_of_component_le (amplitude_sub hY (calibrationNativeComovingCut_valid L hY))
    (amplitude_smul _ hfW₂) fun k i => ?_
  by_cases hk : k ∈ {k : Space3 | ‖k‖ ≤ L ^ (20⁻¹ : ℝ)}
  · simpa only [calibrationNativeComovingCut, indicator_of_mem hk, Pi.sub_apply, sub_self, norm_zero] using
      norm_nonneg (((R : ℂ) • weightAmp (labelWeight 2) f) k i)
  · simp only [calibrationNativeComovingCut, indicator_of_notMem hk, Pi.sub_apply, Pi.zero_apply,
      sub_zero, Pi.smul_apply, weightAmp, norm_smul, Complex.norm_real, Real.norm_of_nonneg hR]
    change ‖(Real.sqrt (c.hbar * ‖k‖) : ℂ) • f k i‖ ≤ _
    have hW₀ : 0 ≤ labelWeight 2 k := zero_le_one.trans (labelWeight_ge_one 2 k)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hW₀,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [Real.sqrt_mul c.quantum.le]
    change ¬ ‖k‖ ≤ B at hk
    have hRad := le_of_not_ge hk
    have hS : Real.sqrt ‖k‖ ≤ 1 + ‖k‖ := Real.sqrt_le_iff.mpr
      ⟨by positivity, by nlinarith [norm_nonneg k]⟩
    have hW : (1 + ‖k‖)^2 ≤ labelWeight 2 k := by
      unfold labelWeight
      exact le_mul_of_one_le_right (by positivity)
        (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
    calc
      _ ≤ Real.sqrt c.hbar * (1 + ‖k‖) := mul_le_mul_of_nonneg_left hS (Real.sqrt_nonneg _)
      _ ≤ R * labelWeight 2 k := by
        dsimp only [R]
        rw [div_mul_eq_mul_div, le_div_iff₀ hB, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        have hRad' : B ≤ 1 + ‖k‖ := hRad.trans (by linarith)
        exact (mul_le_mul_of_nonneg_left hRad' (by positivity : 0 ≤ 1 + ‖k‖)).trans
          (by simpa only [pow_two] using hW)

/-- The comoving energy norm is stable under the removed high tail and the
actual small perturbation, uniformly when the two budgets are uniform. -/
theorem calibrationNativeComovingCut_energyLower {c : Constants} {L : ℝ} (hL : 0 < L)
    {f v : Amp} (hf : Amplitude f) (hfW : Amplitude (weightAmp (labelWeight 1) f))
    (hfW₂ : Amplitude (weightAmp (labelWeight 2) f)) (hv : Amplitude v)
    (hvW : Amplitude (weightAmp (labelWeight 1) v)) :
    normAmp (toEnergy c f) - Real.sqrt c.hbar * normAmp (weightAmp (labelWeight 1) v) -
      (Real.sqrt c.hbar / L^(20⁻¹ : ℝ)) * normAmp (weightAmp (labelWeight 2) f) ≤
    normAmp (toEnergy c (calibrationNativeComovingCut L (f + v))) := by
  let Y := toEnergy c f
  let Z := toEnergy c v
  let P := calibrationNativeComovingCut L Y
  let Q := calibrationNativeComovingCut L Z
  obtain ⟨hY, _⟩ := calibrationEnergyWeight_budget c hf hfW
  obtain ⟨hZ, hZN⟩ := calibrationEnergyWeight_budget c hv hvW
  have hP := calibrationNativeComovingCut_valid L hY
  have hQ := calibrationNativeComovingCut_valid L hZ
  have hTail := calibrationNativeComovingCut_energyTail (c := c) hL hf hfW hfW₂
  rw [calibrationNativeComovingCut_energy] at hTail
  have hFirst : normAmp Y ≤ normAmp (Y - P) + normAmp P := by
    simpa only [sub_add_cancel] using normAmp_add_bound (amplitude_sub hY hP) hP
  have hSecond : normAmp P ≤ normAmp (P + Q) + normAmp Q := by
    have hs := normAmp_add_bound (amplitude_add hP hQ) (amplitude_neg hQ)
    rw [← sub_eq_add_neg, add_sub_cancel_right] at hs
    rwa [show normAmp (-Q) = normAmp Q by
      rw [← ampLp_norm (amplitude_neg hQ), ← ampLp_norm hQ, ampLp_neg hQ, norm_neg]] at hs
  have hThird := (calibrationNativeComovingCut_contract L hZ).trans hZN
  have hSplit : toEnergy c (f + v) = Y + Z := by
    change weightAmp _ (f + v) = weightAmp _ f + weightAmp _ v
    exact weighted_amp_add _ _ _
  rw [calibrationNativeComovingCut_energy, hSplit, calibrationNativeComovingCut_add]
  change _ ≤ normAmp (P + Q)
  change normAmp (Y - P) ≤ _ at hTail
  change normAmp Q ≤ _ at hThird
  linarith only [hTail, hFirst, hSecond, hThird]

/-- The canonical amplitude has a uniform positive energy norm on the
original compact dates, including the fixed conversion to physical units. -/
theorem calibrationCanonical_energyFloor (c : Constants) {P : ScalarModel.BH.Shape} {δ J : ℝ}
    {g : ScalarModel.BH.Geometry P δ} (A : QG.Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ η > (0 : ℝ), ∀ a ∈ K, η ≤ normAmp (toEnergy c (toAmp units (A.y a))) := by
  obtain ⟨d, hd, m, hm, hM⟩ := continuation_scalarSliceEnergy_floor A hK
  let s := Real.sqrt c.hbar / Real.sqrt units.hbar
  have hs : 0 < s := div_pos (Real.sqrt_pos.mpr c.quantum) (Real.sqrt_pos.mpr units.quantum)
  refine ⟨s * Real.sqrt (m/2), mul_pos hs (Real.sqrt_pos.mpr (half_pos hm)), ?_⟩
  intro a ha
  let y := A.y a
  have hS : SmoothEnergy y := (A.lift a).2.1
  have hA := smooth_amplitude hS
  have hEq : toEnergy c (toAmp units y) =ᵐ[volume] ((s : ℝ) : ℂ) • y := by
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
    have hp := norm_pos_iff.mpr hk
    change Real.sqrt (c.hbar * ‖k‖) • ((Real.sqrt (units.hbar * ‖k‖))⁻¹ • y k) = s • y k
    rw [smul_smul, Real.sqrt_mul c.quantum.le, Real.sqrt_mul units.quantum.le]
    congr 1
    dsimp only [s]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hp), ne_of_gt (Real.sqrt_pos.mpr units.quantum)]
  rw [normAmp_congr hEq, normAmp_smul_eq hA, Complex.norm_real, Real.norm_of_nonneg hs.le]
  apply mul_le_mul_of_nonneg_left _ hs.le
  have hBound := hM a ha (A.y a) hS (by simpa only [sub_self, xNorm_zero] using hd)
  rw [scalarSliceEnergy_eq_two_energy hS (A.lift a).1] at hBound
  change m ≤ 2 * normAmp y ^ 2 at hBound
  have hNorm : m / 2 ≤ normAmp y ^ 2 := by linarith only [hBound]
  exact Real.sqrt_le_iff.mpr ⟨Real.sqrt_nonneg _, hNorm⟩

/-- The same positive lower bound works on the full ordinary centers of
all upper-truncated scalar readings having the stated uniform budgets. -/
theorem calibrationNativeCutCenter_uniformFloor {ι : Type} {c : Constants} (E : Shear c)
    (f : ι → Amp) (v : ι → ℝ → Amp) {η U V : ℝ} (hη : 0 < η)
    (hf : ∀ i, Amplitude (f i)) (hfW : ∀ i, Amplitude (weightAmp (labelWeight 1) (f i)))
    (hfW₂ : ∀ i, Amplitude (weightAmp (labelWeight 2) (f i)))
    (hfN : ∀ i, normAmp (weightAmp (labelWeight 2) (f i)) ≤ U)
    (hfFloor : ∀ i, η ≤ normAmp (toEnergy c (f i)))
    (hv : ∀ i L, 1 ≤ L → Amplitude (v i L))
    (hvW : ∀ i L, 1 ≤ L → Amplitude (weightAmp (labelWeight 1) (v i L)))
    (hvN : ∀ i L, 1 ≤ L → normAmp (weightAmp (labelWeight 1) (v i L)) ≤ V * L⁻¹^2)
    (hs : ∀ i L, 1 ≤ L → ScalarOnly (f i + v i L)) :
    ∃ b > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ i,
      b ≤ selectedReceiverCenterEnergy E L
        (calibrationNativeTruncatedLabel L (dilate L (L • (f i + v i L)))) := by
  refine ⟨(η/2)^2, pow_pos (half_pos hη) 2, ?_⟩
  have hTail := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 20⁻¹)).const_mul
    (Real.sqrt c.hbar * U)
  rw [mul_zero] at hTail
  have hMove := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).const_mul
    (Real.sqrt c.hbar * V)
  rw [mul_zero] at hMove
  filter_upwards [eventually_ge_atTop (1 : ℝ), hTail.eventually_le_const (show 0 < η/4 by positivity),
    hMove.eventually_le_const (show 0 < η/4 by positivity)] with L hL hT hM i
  have hL₀ := zero_lt_one.trans_le hL
  change (Real.sqrt c.hbar * U) * L^(-(20⁻¹) : ℝ) ≤ η/4 at hT
  change (Real.sqrt c.hbar * V) * L^(-2 : ℝ) ≤ η/4 at hM
  rw [Real.rpow_neg hL₀.le] at hT hM
  rw [Real.rpow_two, ← inv_pow] at hM
  have hT₁ : (Real.sqrt c.hbar / L^(20⁻¹ : ℝ)) * normAmp (weightAmp (labelWeight 2) (f i)) ≤ η/4 := by
    refine (mul_le_mul_of_nonneg_left (hfN i) (by positivity)).trans ?_
    rw [div_eq_mul_inv]
    exact (by simpa only [mul_right_comm] using hT)
  have hM₁ : Real.sqrt c.hbar * normAmp (weightAmp (labelWeight 1) (v i L)) ≤ η/4 := by
    exact (mul_le_mul_of_nonneg_left (hvN i L hL) (Real.sqrt_nonneg _)).trans
      (by simpa only [mul_assoc] using hM)
  have hE := calibrationNativeComovingCut_energyLower (c := c) hL₀ (hf i) (hfW i) (hfW₂ i)
    (hv i L hL) (hvW i L hL)
  have hFW : Amplitude (weightAmp (labelWeight 1) (f i + v i L)) := by
    rw [weighted_amp_add]
    exact amplitude_add (hfW i) (hvW i L hL)
  have hLow := calibrationNativeCutCenter_floor E hL (amplitude_add (hf i) (hv i L hL))
    (hs i L hL) hFW (half_pos hη).le (by linarith only [hE, hT₁, hM₁, hfFloor i])
  dsimp only [selectedReceiverCenterEnergy]
  rw [show (fun k : Space3 => c.hbar * ‖k‖) = freeEnergyFrequency c.hbar from rfl,
    free_energy_center_pair, Complex.ofReal_re]
  exact hLow

end QG.Scalar.Geometry
