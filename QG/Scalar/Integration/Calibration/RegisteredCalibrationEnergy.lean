import QG.Scalar.Integration.Calibration.RegisteredSelectedBlank
import QG.Witness.Frames
import QG.Scalar.Geometry.Normalization.CalibrationRelativeCharge

/-! The uniform fixed-stage energy test on the original prepared Gaussian density. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Integration

open ScalarModel Witness Boson QG.Approximation
open ScalarModel.BH ScalarModel.BH.Composite Canonical.BH.Calibration Geometry.PriorGaussian

section Static

variable {c : Constants} {x : Realized c} {w : Field x} {J : ℝ} {prior : Prior}
    {S : ScalarModel.BH.Shape} {δ : ℝ} {g : ScalarModel.BH.Geometry S δ}
    {A : Canonical.BH.Continuation g J} {a : ℝ} {n : ℕ}

variable (T : Control prior w A a n)

/-- Undo the exact load on every column of the registered state, retaining
its original countable density decomposition. -/
def calibrationUnloaded (R : ℝ) (s₀ : Amp) : State x.H :=
  inFrame (loadOrder w R (A.y a) s₀ (multiplier T.diff T.mass • T.velocity)).symm (T.ρ R)

/-- A physical preparation supplies an ordinary recentering on which the
unloaded state has the exact canonical finite covariance characteristic. -/
theorem calibrationUnloaded_isGaussian {R : ℝ} (h : physical T R) :
    ∃ s₀, recentered T.diff x R s₀ ∧ ∀ f, Amplitude f →
      (calibrationUnloaded T R s₀).read (unitaryOp (x.F.D (dilate (length c R) f))) =
        Complex.exp (-(gaussian prior n (A.tangent a prior.date) f / 2 : ℝ) : ℂ) := by
  obtain ⟨s₀, hs, hChar⟩ := h.1
  refine ⟨s₀, hs, fun f hf => ?_⟩
  exact (pushed _ _ _).trans (hChar f hf)

private def calibrationReferenceLabel (R : ℝ) (y : Amp) : Amp :=
  R • dilate (length c R) (toAmp units y)

private def calibrationMoveLabel (R : ℝ) : Amp :=
  dilate (length c R) (R⁻¹ • (multiplier T.diff T.mass • T.velocity))

/-- Covariance increment in the exact assigned mean, less its fitted
second-order coefficient. The intermediate and fresh readings have the
same background label before subtracting. -/
def calibrationCovarianceRemainder (E : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis) (R : ℝ) (s₀ : Amp) : ℝ :=
  let f := calibrationReferenceLabel (c := c) R (A.y a)
  let d := dilate (length c R) s₀
  R * (staticCalibrationMean E sectors basis (calibrationUnloaded T R s₀) f d -
    staticCalibrationGround (x := x) E sectors basis f) -
    c.mass * (T.diff.contract T.mass.hessian / 2)

/-- Dilation increment of the same recentered density, less the ADM
scale derivative on the original continuation. -/
def calibrationDilationRemainder (E : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis) (R : ℝ) (s₀ : Amp) : ℝ :=
  let f := calibrationReferenceLabel (c := c) R (A.y a)
  let b := calibrationMoveLabel T R
  let d := dilate (length c R) s₀
  let ρ := calibrationUnloaded T R s₀
  R * (staticCalibrationMean E sectors basis ρ (f + b) d -
    staticCalibrationMean E sectors basis ρ f d) -
    c.mass * (multiplier T.diff T.mass * T.mass.energy (A.y a))

set_option maxHeartbeats 900000 in
/-- The named spectral errors sum to the negative registered energy error.
This uses the prepared density itself, the original multiplier and the
same fitted forms at the before, covariance and moved readings. -/
theorem calibrationEnergy_eq_remainders
    {factors : Factors x} (h : Assigned x factors)
    (E : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hBoundary : x.θ.boundary = E.boundary sectors basis)
    {R : ℝ} (hR : 0 < R) (s₀ : Amp) (hv : Amplitude T.velocity)
    (hBranch : 0 < T.mass.energy (A.y a) ∨ ∀ i : Fin T.diff.size, T.diff.weight i = 0) :
    energyError T R = -(calibrationCovarianceRemainder T E sectors basis R s₀ + calibrationDilationRemainder T E sectors basis R s₀) := by
  have hL : 0 < length c R := mul_pos hR (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum))
  have hy : Amplitude (calibrationReferenceLabel (c := c) R (A.y a)) :=
    amplitude_smul (R : ℂ) (dilate_valid hL (A.lift a).2.2.1)
  have hb : Amplitude (calibrationMoveLabel T R) :=
    dilate_valid hL (amplitude_smul (↑R⁻¹ : ℂ) (amplitude_smul (↑(multiplier T.diff T.mass) : ℂ) hv))
  have hLoad (i : ℕ) : (T.ρ R).vec i =
      loadOrder w R (A.y a) s₀ (multiplier T.diff T.mass • T.velocity)
        ((calibrationUnloaded T R s₀).vec i) := by
    unfold calibrationUnloaded inFrame
    exact (LinearIsometryEquiv.apply_symm_apply ..).symm
  have hZero : T.diff.contract T.mass.hessian / 2 +
      multiplier T.diff T.mass * T.mass.energy (A.y a) = 0 := by
    rw [add_comm]
    rcases hBranch with hPositive | hBlank
    · exact energyCancellation T.diff T.mass hPositive
    · simp [blank T.diff T.mass hBlank, Difference.contract, hBlank]
  rw [calibration_energyError_eq_staticDifferences h E sectors basis
    hBoundary T R (calibrationUnloaded T R s₀) s₀ hy hb hLoad]
  unfold calibrationCovarianceRemainder calibrationDilationRemainder calibrationReferenceLabel calibrationMoveLabel
  simp only
  linear_combination (-c.mass) * hZero

/-- The compact-date stage predicate follows from uniform bounds on the
signed sum of the same-density remainders. The physical first-moment domain
continues to be checked uniformly on the very same prepared controls. -/
theorem calibrationEnergy_of_staticRemainders
    {factors : Factors x} (h : Assigned x factors)
    (E : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hBoundary : x.θ.boundary = E.boundary sectors basis) {S' : Bool → ScalarModel.BH.Shape}
    {g' : ∀ i, ScalarModel.BH.Geometry (S' i) δ} {A' : ∀ i, Canonical.BH.Continuation (g' i) J}
    (U : ∀ (i : Bool) (b : ℝ) (j : ℕ), Control prior w (A' i) b j)
    (shift : Bool → ℝ → ℕ → ℝ → Amp)
    (hv : ∀ i b j, Amplitude (U i b j).velocity)
    (hBranch : ∀ i b j, 0 < (U i b j).mass.energy ((A' i).y b) ∨ ∀ l, (U i b j).diff.weight l = 0)
    (hPhysical : ∀ j i (K : Set ℝ), IsCompact K → ∀ᶠ R in atTop, ∀ b ∈ K,
      physical (U i b j) R)
    (hRemainders : ∀ j i (K : Set ℝ), IsCompact K → ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ b ∈ K,
      |calibrationCovarianceRemainder (U i b j) E sectors basis R (shift i b j R) +
        calibrationDilationRemainder (U i b j) E sectors basis R (shift i b j R)| ≤ ε) :
    ∀ j i (K : Set ℝ), IsCompact K → ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ b ∈ K,
      physical (U i b j) R ∧ |energyError (U i b j) R| ≤ ε := by
  intro j i K hK ε hε
  filter_upwards [eventually_gt_atTop (0 : ℝ), hPhysical j i K hK,
    hRemainders j i K hK ε hε] with R hR hP hS
  intro b hb
  refine ⟨hP b hb, ?_⟩
  rw [calibrationEnergy_eq_remainders (U i b j) h E sectors basis hBoundary hR (shift i b j R) (hv i b j)
    (hBranch i b j), abs_neg]
  exact hS b hb

end Static

section Receiver

set_option maxHeartbeats 1200000

variable {c : Constants} {P : WeightedAxes} {m k : ℕ → ℕ}
    {F : FactorFamily (elementaryBoundary c)}
    {p : CutPlan F.finalLaws P m} {q : CutPlan F.stopLaws P k}
    {o s : OperatingData completedHilbert} {J : ℝ} {prior : Prior}

variable {barrier : Barrier}
    (B : Canonical.BH.System (Fields.field F.finalLaws p o) (registeredFactors F p o) J barrier)
    (h : RegisteredPair F p q o s)
    (D : ∀ i b j, Difference prior j ((B.pair.ref i).evolution.tangent b prior.date))
    (M : ∀ i b, ℕ → Branch ((B.pair.ref i).evolution.y b) ((B.pair.ref i).evolution.a b))
    (v : Bool → ℝ → ℕ → Amp)
    (hScale : ∀ i b j, scaleGen (toAmp units ((B.pair.ref i).evolution.y b)) (v i b j))
    (hSmooth : ∀ i b j, SmoothEnergy (toEnergy units (v i b j)))

/-- Select the recentering from the already fixed control's exact
preparation law, so its unloaded Gaussian characteristic is retained. -/
def RegisteredPair.pairedGaussianRecentering (i : Bool) (b : ℝ) (j : ℕ) (R : ℝ) : Amp :=
  if hR : 0 < R then
    (calibrationUnloaded_isGaussian _ ((RegisteredPair.pairedPhysicalGaussianControlsOfScaleGen_spec
      B h D M v hScale hSmooth i b j).2.2.2 R hR)).choose
  else 0

theorem RegisteredPair.pairedGaussianRecentering_spec {R : ℝ} (hR : 0 < R) (i : Bool) (b : ℝ) (j : ℕ) :
    recentered (D i b j) (finalCut F p o) R (RegisteredPair.pairedGaussianRecentering B h D M v hScale hSmooth i b j R) := by
  have hT := RegisteredPair.pairedPhysicalGaussianControlsOfScaleGen_spec B h D M v hScale hSmooth i b j
  rw [← hT.1, RegisteredPair.pairedGaussianRecentering, dite_eq_left hR]
  exact (calibrationUnloaded_isGaussian _ (hT.2.2.2 R hR)).choose_spec.1

/-- The ordinary state after undoing the preparation has the exact
Gaussian characteristic at this chosen recentering. -/
theorem RegisteredPair.pairedGaussianRecentering_characteristic {R : ℝ} (hR : 0 < R)
    (i : Bool) (b : ℝ) (j : ℕ) (f : Amp) (hf : Amplitude f) :
    let T := RegisteredPair.pairedPhysicalGaussianControlsOfScaleGen B h D M v hScale hSmooth i b j
    let s₀ := RegisteredPair.pairedGaussianRecentering B h D M v hScale hSmooth i b j R
    (calibrationUnloaded T R s₀).read (unitaryOp ((finalCut F p o).F.D (dilate (length c R) f))) =
      Complex.exp (-(gaussian prior j ((B.pair.ref i).evolution.tangent b prior.date) f / 2 : ℝ) : ℂ) := by
  dsimp only
  rw [RegisteredPair.pairedGaussianRecentering, dite_eq_left hR]
  exact (calibrationUnloaded_isGaussian _ ((RegisteredPair.pairedPhysicalGaussianControlsOfScaleGen_spec
    B h D M v hScale hSmooth i b j).2.2.2 R hR)).choose_spec.2 f hf

set_option maxHeartbeats 1000000 in
/-- The receiver energy test needs only the signed sum of the relative
static remainders at nonblank dates on the selected Gaussian. The domain part holds for all
positive scales, and the expansion uses the native mass branch. -/
theorem RegisteredPair.receiverEnergy_of_staticRemainders
    (hZero : ∀ i b j, normAmp ((B.pair.ref i).evolution.y b) = 0 → ∀ l, (D i b j).weight l = 0)
    (hNonzero : ∀ i b j, normAmp ((B.pair.ref i).evolution.y b) ≠ 0 →
      0 < (M i b j).energy ((B.pair.ref i).evolution.y b))
    (hRem :
      let U := RegisteredPair.pairedPhysicalGaussianControlsOfScaleGen B h D M v hScale hSmooth
      let s₀ := RegisteredPair.pairedGaussianRecentering B h D M v hScale hSmooth
      ∀ j i (K : Set ℝ), IsCompact K → ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ b ∈ K,
        normAmp ((B.pair.ref i).evolution.y b) ≠ 0 →
        |calibrationCovarianceRemainder (U i b j) (lateShear c) completedSectors whiteBasis R (s₀ i b j R) +
        calibrationDilationRemainder (U i b j) (lateShear c) completedSectors whiteBasis R (s₀ i b j R)| ≤ ε) :
    let U := RegisteredPair.pairedPhysicalGaussianControlsOfScaleGen B h D M v hScale hSmooth
    ∀ j i (K : Set ℝ), IsCompact K → ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ b ∈ K,
      |energyError (U i b j) R| ≤ ε := by
  intro U
  let s₀ := RegisteredPair.pairedGaussianRecentering B h D M v hScale hSmooth
  have spec := RegisteredPair.pairedPhysicalGaussianControlsOfScaleGen_spec B h D M v hScale hSmooth
  have hv (i : Bool) (b : ℝ) (j : ℕ) : Amplitude (U i b j).velocity := by
    rw [(spec i b j).2.2.1]
    exact (hScale i b j).1
  intro j i K hK ε hε
  filter_upwards [eventually_gt_atTop (0 : ℝ), hRem j i K hK ε hε] with R hR hEstimate
  intro b hb
  by_cases hblank : normAmp ((B.pair.ref i).evolution.y b) = 0
  · have hEnergy := (RegisteredPair.pairedPhysicalGaussianControlsOfScaleGen_blank
      B h D M v hScale hSmooth i b j hR (hZero i b j hblank)).2
    change energyError (U i b j) R = 0 at hEnergy
    rw [hEnergy, abs_zero]
    exact hε.le
  · have hPositive : 0 < (U i b j).mass.energy ((B.pair.ref i).evolution.y b) := by
      rw [(spec i b j).2.1]
      exact hNonzero i b j hblank
    rw [calibrationEnergy_eq_remainders (U i b j) h.1.2.2 (lateShear c)
      completedSectors whiteBasis rfl hR (s₀ i b j R) (hv i b j) (Or.inl hPositive), abs_neg]
    exact hEstimate b hb hblank

end Receiver

end QG.Scalar.Integration
