import QG.Scalar.Geometry.Normalization.CalibrationBlankEnergy
import QG.Scalar.Geometry.Normalization.CalibrationPhysicalVariance
import QG.Scalar.Geometry.Normalization.CalibrationSoftWick
import QG.Scalar.Geometry.Normalization.RawOperatingRows
import QG.Scalar.Geometry.Normalization.RecenterBlank
import QG.Canonical.BlackHoles.Composite

/-! The measured variance of the physical ground after the original wait. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Geometry
open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Canonical.BH.Calibration PriorGaussian

open private blank_characteristic from QG.Scalar.Geometry.Normalization.CalibrationBlankEnergy
open private stateLaw_pure from QG.Scalar.Geometry.Normalization.RawOperatingRows

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1024

/-- Root second-moment error of the physical blank, evaluated in the
original white basis at the physical reading scale. -/
def calibrationBlankRootError {c : Constants} (E : Shear c) (b : WhiteBasis)
    (f : Amp) (R : ℝ) : ℝ :=
  Real.sqrt (((-1 / c.hbar : ℝ) ^ 2) *
    wickSecondBudget (E.form (shift (dilate (length c R) f))) b 1)

private def blankDifference (p : Prior) : Difference p 0 tangentId :=
  isometricCovarianceDifference p 0 tangentId (fun _ _ => rfl)

private theorem blankDifference_covariance (p : Prior) (L : ℝ) :
    whiteCovarianceBound (blankDifference p) L = 1 := by
  have : IsEmpty (Fin (blankDifference p).size) := inferInstanceAs (IsEmpty (Fin 0))
  unfold whiteCovarianceBound
  rw [Finset.sum_of_isEmpty, add_zero]

/-- The full physical field in the actual waited ground has zero mean
and a finite second moment. Its root variance has the Wick error on
the same cutoff and at the same physical scale as the selected field. -/
theorem calibration_physicalBlank_rootVariance {c : Constants} {x : Realized c}
    (w : Field x) {factors : Factors x} (hAssigned : Assigned x factors)
    (E : Shear c) (F : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = E.boundary F b)
    (p : Prior) (a t : ℝ) {R : ℝ} (hR : 0 < R) {f : Amp} (hf : Amplitude f) :
    let μ := column w a R t x.o
    MemLp id 2 (μ f) ∧ mean μ f = 0 ∧
      |Real.sqrt (centred μ f) - normAmp f| ≤ calibrationBlankRootError E b f R := by
  intro μ
  let L := length c R
  have hL : 0 < L := mul_pos hR (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum))
  have hvacNorm : ‖x.F.o‖ = 1 := by
    rw [← x.Q.vacuum]
    exact QG.Cutoffs.vacuumNorm x.D
  let ρ : State x.H := Density.pure x.F.o hvacNorm
  let D := blankDifference p
  have hgauss (q : Amp) (hq : Amplitude q) : gaussian p 0 tangentId q = normAmp q ^ 2 :=
    gaussian_eq_norm_of_isometric p 0 tangentId (fun _ _ => rfl) _ hq
  have hρ (q : Amp) (hq : Amplitude q) :
      ρ.read (unitaryOp (x.F.D (dilate L q))) =
        Complex.exp (-(gaussian p 0 tangentId q / 2 : ℝ) : ℂ) := by
    change (Density.pure x.F.o hvacNorm).read (unitaryOp (x.F.D (dilate L q))) = _
    rw [QG.Witness.pureRead]
    change ⟪x.F.o, x.F.D (dilate L q) x.F.o⟫_ℂ = _
    rw [blank_characteristic x.F (dilate_valid hL hq), hgauss q hq, normAmp, dilate_pair hL]
    rfl
  have hpure :
      calibrationTransport x.J ρ = Density.pure x.o (QG.Cutoffs.vacuumNorm x.D) := by
    have hJ : x.J x.F.o = x.o :=
      (x.J.symm_apply_eq.mp (Canonical.BH.assignedCutGround hAssigned)).symm
    change calibrationTransport x.J (Density.pure x.F.o hvacNorm) = _
    unfold calibrationTransport Density.pure
    congr 1
    funext j
    by_cases hj : j = 0 <;> simp only [hj, ite_true, ite_false, hJ, map_zero]
  have hlaw : QG.Witness.stateLaw (calibrationTransport x.J ρ) (w.Φ (dilate L f)) = μ f := by
    rw [hpure, stateLaw_pure]
    change _ = (w.Φ (dilate L f)).law (x.wait (L * (t - a)) x.o)
    rw [Realized.wait, x.D.S.stationary]
  obtain ⟨hLp, hMean⟩ := calibration_centeredPhysicalMean w E F b hx D ρ hL hρ hf
  have hCore := calibration_centeredPhysical_root_moment w E F b hx D ρ hL hρ hf
  dsimp only at hLp hMean hCore
  rw [hlaw] at hLp hMean hCore
  have hmean : mean μ f = 0 := by
    have : IsEmpty (Fin D.size) := inferInstanceAs (IsEmpty (Fin 0))
    rw [Finset.sum_of_isEmpty, neg_zero, zero_div] at hMean
    exact hMean
  refine ⟨hLp, hmean, ?_⟩
  rw [centred, hmean]
  simp only [sub_zero]
  rw [hgauss f hf, Real.sqrt_sq (show 0 ≤ normAmp f from Real.sqrt_nonneg _),
    show whiteCovarianceBound D L = 1 from blankDifference_covariance p L] at hCore
  exact hCore

/-- For each fixed annular probe the physical root error tends to zero
at large positive reading scale. -/
theorem calibrationBlankRootError_tendsto {c : Constants} (E : Shear c) (b : WhiteBasis)
    (p : Prior) {f : Amp} (hf : Annular f) :
    Tendsto (calibrationBlankRootError E b f) atTop (𝓝 0) := by
  have hLength : Tendsto (length c) atTop atTop :=
    tendsto_id.atTop_mul_const (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum))
  have h := ((white_prior_soft_wickBudget E b (blankDifference p) hf).comp hLength).const_mul
    ((-1 / c.hbar : ℝ) ^ 2)
  have hroot := (Real.continuous_sqrt.tendsto _).comp h
  change Tendsto (fun R => calibrationBlankRootError E b f R) atTop (𝓝 0)
  simpa only [Function.comp_def, blankDifference_covariance, mul_zero, Real.sqrt_zero,
    calibrationBlankRootError] using hroot

/-- Absolute variance error before taking any physical scale limit. -/
theorem calibration_physicalBlank_variance_bound {c : Constants} {x : Realized c}
    (w : Field x) {factors : Factors x} (hAssigned : Assigned x factors)
    (E : Shear c) (F : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = E.boundary F b)
    (p : Prior) (a t : ℝ) {R : ℝ} (hR : 0 < R) {f : Amp} (hf : Amplitude f) :
    let e := calibrationBlankRootError E b f R
    |centred (column w a R t x.o) f - normAmp f ^ 2| ≤ e * (2 * normAmp f + e) := by
  intro e
  obtain ⟨_, _, hroot⟩ := calibration_physicalBlank_rootVariance w hAssigned E F b hx p a t hR hf
  let v := centred (column w a R t x.o) f
  have hv : 0 ≤ v := integral_nonneg fun _ => sq_nonneg _
  have he : 0 ≤ e := Real.sqrt_nonneg _
  have hf₀ : 0 ≤ normAmp f := Real.sqrt_nonneg _
  have hUpper : Real.sqrt v + normAmp f ≤ 2 * normAmp f + e := by
    have h := le_trans (le_abs_self _) hroot
    linarith only [h]
  change |v - normAmp f ^ 2| ≤ _
  rw [← Real.sq_sqrt hv, sq_sub_sq, abs_mul, abs_of_nonneg
    (show 0 ≤ Real.sqrt v + normAmp f from add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  exact (mul_le_mul hUpper hroot (abs_nonneg _) (by positivity)).trans_eq (mul_comm _ _)

/-- The measured blank variance estimate is uniform over all waits and
entrance dates because the physical vacuum is stationary. -/
theorem calibration_physicalBlank_variance_eventually {c : Constants} {x : Realized c}
    (w : Field x) {factors : Factors x} (hAssigned : Assigned x factors)
    (E : Shear c) (F : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = E.boundary F b)
    (p : Prior) {f : Amp} (hf : Annular f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ a t, |centred (column w a R t x.o) f - normAmp f ^ 2| ≤ ε := by
  have h := calibrationBlankRootError_tendsto E b p hf
  have hvar := h.mul (h.const_add (2 * normAmp f))
  simp only [zero_mul] at hvar
  filter_upwards [eventually_gt_atTop (0 : ℝ), hvar.eventually_le_const hε] with R hR hv a t
  exact (calibration_physicalBlank_variance_bound w hAssigned E F b hx p a t hR hf.1).trans hv

end QG.Scalar.Geometry
