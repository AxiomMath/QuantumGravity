import QG.Scalar.Integration.Calibration.SelectedCutCenterWeights

/-! The fixed-annulus estimate for the two original physical calibration labels. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson QG.Scalar.Fields
open Canonical.BH.Calibration QG.Scalar.Geometry QG.Scalar.Geometry.PriorGaussian
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private scale_amp_ae_limit amplitudeScaleQuotient
  from QG.Scalar.Geometry.Normalization.ContinuationScaleLabelWeights
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private weighted_amp_smul normAmp_smul_eq from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget
open private calibrationReferenceLabel calibrationMoveLabel
  from QG.Scalar.Integration.Calibration.RegisteredCalibrationEnergy

private theorem scalar_scaleGen {y v : Amp} (hy : Amplitude (toAmp units y))
    (hs : ScalarOnly (toAmp units y)) (hGen : scaleGen (toAmp units y) v) : ScalarOnly v := by
  obtain ⟨s, hRange, hlim⟩ := scale_amp_ae_limit hy hGen
  have hPos (j : ℕ) : 0 < 1 + s j := by linarith [(hRange j).1]
  have hDil := ae_all_iff.mpr fun j =>
    (Measure.quasiMeasurePreserving_smul (volume : Measure Space3) (hPos j).ne').ae hs
  filter_upwards [hs, hlim, hDil] with k hk hlim hDil i j
  have hZero (l : ℕ) : amplitudeScaleQuotient y (s l) k (tt i j) = 0 := by
    simp [amplitudeScaleQuotient, dilate, hk i j, hDil l i j]
  have hl : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 (v k (tt i j))) :=
    (hlim _).congr hZero
  exact tendsto_nhds_unique hl tendsto_const_nhds

variable {c : Constants} {x : Realized c} {w : Field x} {J : ℝ} {prior : Prior}
    {P : ScalarModel.BH.Shape} {d : ℝ} {g : ScalarModel.BH.Geometry P d}
    {A : Canonical.BH.Continuation g J} {a : ℝ} {n : ℕ}

/-- The exact normalized amplitudes underlying the two physical cut-Weyl
labels. The fresh case has zero displacement increment. -/
def calibrationNormalizedKickLabel (T : Control prior w A a n) (R : ℝ) (moved : Bool) : Amp :=
  let L := length c R
  let f := (R / L) • toAmp units (A.y a)
  if moved then f + (R⁻¹ / L) • (multiplier T.diff T.mass • T.velocity) else f

/-- Ordinary dilation of either normalized label recovers the exact
fresh or moved label in the original fitted frame. -/
theorem calibrationNormalizedKickLabel_dilated (T : Control prior w A a n)
    {R : ℝ} (hL : 0 < length c R) (moved : Bool) :
    let L := length c R
    let f := calibrationReferenceLabel (c := c) R (A.y a)
    dilate L (L • calibrationNormalizedKickLabel T R moved) =
      if moved then f + calibrationMoveLabel T R else f := by
  cases moved
  · change dilate (length c R) (length c R • ((R / length c R) • toAmp units (A.y a))) =
      calibrationReferenceLabel (c := c) R (A.y a)
    rw [smul_smul, mul_div_cancel₀ _ hL.ne']
    exact dilate_smul_amp _ (R : ℂ) _
  · exact calibrationMovedLabel_dilated T hL

private theorem calibrationNormalizedKickLabel_scalar (T : Control prior w A a n)
    (hScale : scaleGen (toAmp units (A.y a)) T.velocity) (R : ℝ) (moved : Bool) :
    ScalarOnly (calibrationNormalizedKickLabel T R moved) := by
  have h₀ : ScalarOnly (toAmp units (A.y a)) := by
    filter_upwards [(A.lift a).1] with k hk i j
    simp [toAmp, weightedAmp, hk i j]
  have hV := scalar_scaleGen (A.lift a).2.2.1 h₀ hScale
  filter_upwards [h₀, hV] with k hk hv i j
  cases moved <;> simp [calibrationNormalizedKickLabel, hk i j, hv i j]

set_option maxHeartbeats 950000 in
/-- At a fixed control index one constant works for both references and
every selected date with the supplied original weight bounds. Exact
annular localization is imposed on the original normalized labels. -/
theorem calibrationSelectedCutCenter_weighted_annulus (E : Shear c) (B : WhiteBasis)
    (pair : Canonical.BH.Pair J) (K : Bool → Set ℝ)
    (T : ∀ i a, Control prior w (pair.ref i).evolution a n) (m : ℕ)
    {δ M U V W : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hScale : ∀ i a, a ∈ K i → scaleGen (toAmp units ((pair.ref i).evolution.y a)) (T i a).velocity)
    (hSmooth : ∀ i a, a ∈ K i → SmoothEnergy (toEnergy units (T i a).velocity))
    (hMacro : ∀ i a, a ∈ K i →
      normAmp (weightAmp (labelWeight m) (toAmp units ((pair.ref i).evolution.y a))) ≤ U)
    (hVelocity : ∀ i a, a ∈ K i → normAmp (weightAmp (labelWeight m) (T i a).velocity) ≤ V)
    (hMultiplier : ∀ i a, a ∈ K i → |multiplier (T i a).diff (T i a).mass| ≤ W)
    (hSupport : ∀ i a, a ∈ K i → ∀ R ≥ 1, ∀ moved,
      ∀ᵐ k ∂volume, ¬(δ ≤ ‖k‖ ∧ ‖k‖ ≤ M) → calibrationNormalizedKickLabel (T i a) R moved k = 0) :
    ∃ C > (0 : ℝ), ∀ i a, a ∈ K i → ∀ R ≥ 1, ∀ moved,
      let L := length c R
      let f := calibrationNormalizedKickLabel (T i a) R moved
      let q := calibrationReferenceLabel (c := c) R ((pair.ref i).evolution.y a)
      let g := if moved then q + calibrationMoveLabel (T i a) R else q
      let d := L⁻¹ • dilate L⁻¹ (configuration ((E.form (shift g)).drift (-1 / c.hbar)))
      let F := weightAmp (labelWeight m) (selectedCutCenter E L g)
      ScalarOnly f ∧ selectedCutCenter E L g = f + d ∧ TensorOnly d ∧
        Amplitude F ∧ normAmp F ≤ C * rareReturn_annularLog δ L ^ (m+6) := by
  have hc : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  let N := c.length⁻¹ * (U + W * V)
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  obtain ⟨C, hC, hCenter⟩ := selectedCutCenter_weighted_annulus E B hδ hM hN m
  refine ⟨C, hC, ?_⟩
  intro i a ha R hR moved L f q g d F
  let A := (pair.ref i).evolution
  let S := T i a
  let u := toAmp units (A.y a)
  let v := S.velocity
  let b := multiplier S.diff S.mass
  let α := R / L
  let β := R⁻¹ / L
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hL : 0 < L := mul_pos hR₀ hc
  have hα : α = c.length⁻¹ := by dsimp only [α, L, length]; field_simp
  have hNα : N = α * (U + W * V) := by rw [hα]
  have hα₀ : 0 ≤ α := div_nonneg hR₀.le hL.le
  have hβ₀ : 0 ≤ β := by dsimp only [β]; positivity
  have hβα : β ≤ α := div_le_div_of_nonneg_right ((inv_le_one_of_one_le₀ hR).trans hR) hL.le
  have hu : Amplitude u := (A.lift a).2.2.1
  have hv : Amplitude v := (hScale i a ha).1
  have huW := continuation_macro_labelWeight A a m
  have hvW := continuation_scale_labelWeight A a (hScale i a ha) (hSmooth i a ha) m
  have hp : Amplitude (α • u) := line_valid hu α
  have hr : Amplitude (β • (b • v)) := line_valid (line_valid hv b) β
  have hpW : Amplitude (weightAmp (labelWeight m) (α • u)) := by
    change Amplitude (weightAmp (labelWeight m) ((α : ℂ) • u))
    rw [weighted_amp_smul]
    exact amplitude_smul _ huW
  have hrW : Amplitude (weightAmp (labelWeight m) (β • (b • v))) := by
    change Amplitude (weightAmp (labelWeight m) ((β : ℂ) • ((b : ℂ) • v)))
    rw [weighted_amp_smul, weighted_amp_smul]
    exact amplitude_smul _ (amplitude_smul _ hvW)
  have hpN : normAmp (weightAmp (labelWeight m) (α • u)) ≤ α * U := by
    change normAmp (weightAmp (labelWeight m) ((α : ℂ) • u)) ≤ _
    rw [weighted_amp_smul, normAmp_smul_eq huW, Complex.norm_real, Real.norm_of_nonneg hα₀]
    exact mul_le_mul_of_nonneg_left (hMacro i a ha) hα₀
  have hrN : normAmp (weightAmp (labelWeight m) (β • (b • v))) ≤ α * (W * V) := by
    change normAmp (weightAmp (labelWeight m) ((β : ℂ) • ((b : ℂ) • v))) ≤ _
    rw [weighted_amp_smul, weighted_amp_smul, normAmp_smul_eq (amplitude_smul _ hvW),
      normAmp_smul_eq hvW, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hβ₀, Real.norm_eq_abs]
    exact mul_le_mul hβα (mul_le_mul (hMultiplier i a ha) (hVelocity i a ha)
      (Real.sqrt_nonneg _) hW) (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) hα₀
  have hBudget : Amplitude f ∧ Amplitude (weightAmp (labelWeight m) f) ∧
      normAmp (weightAmp (labelWeight m) f) ≤ N := by
    cases moved
    · change Amplitude (α • u) ∧ Amplitude (weightAmp (labelWeight m) (α • u)) ∧ _
      refine ⟨hp, hpW, hpN.trans ?_⟩
      rw [hNα]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hW hV)) hα₀
    · change Amplitude (α • u + β • (b • v)) ∧
        Amplitude (weightAmp (labelWeight m) (α • u + β • (b • v))) ∧
        normAmp (weightAmp (labelWeight m) (α • u + β • (b • v))) ≤ N
      rw [weighted_amp_add]
      exact ⟨amplitude_add hp hr, amplitude_add hpW hrW, (normAmp_add_bound hpW hrW).trans
        ((add_le_add hpN hrN).trans_eq (by rw [hNα]; ring))⟩
  have hs : ScalarOnly f := calibrationNormalizedKickLabel_scalar S (hScale i a ha) R moved
  have hg : dilate L (L • f) = g := calibrationNormalizedKickLabel_dilated S hL moved
  have hSplit := selectedCutCenter_scalar_split E hL hBudget.1 hs
  have hBound := hCenter hL hBudget.1 (hSupport i a ha R hR moved) hBudget.2.1 hBudget.2.2
  dsimp only at hSplit hBound
  rw [hg] at hSplit hBound
  exact ⟨hs, hSplit.1, hSplit.2, hBound⟩

end QG.Scalar.Integration
