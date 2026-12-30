import QG.Scalar.Integration.Calibration.CalibrationSchedule
import QG.Scalar.Integration.Calibration.RegisteredEntranceMean
import QG.Scalar.Geometry.Normalization.CalibrationPreparedVariance

/-! The measured annular entrance variance of the registered calibration. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Integration

open ScalarModel Witness Boson QG.Approximation
open ScalarModel.BH.Composite Canonical.BH.Calibration

variable {c : Constants} {P : WeightedAxes} {m : ℕ → ℕ}
  {F : FactorFamily (elementaryBoundary c)} {p : CutPlan F.finalLaws P m}
  {o : OperatingData completedHilbert}

local notation "w₀" => Fields.field F.finalLaws p o

/-- The physical variance minus the ordinary Gaussian variance at the
same stage and selected prior date. -/
def entranceVarianceError {x : Realized c} {w : Field x} {S : ScalarModel.BH.Shape}
    {δ J : ℝ} {g : ScalarModel.BH.Geometry S δ} {A : Canonical.BH.Continuation g J}
    {prior : Prior} {a : ℝ} {n : ℕ} (D : Control prior w A a n) (R : ℝ) (f : Amp) : ℝ :=
  centred (controlLaw D R a) f - gaussian prior n (A.tangent a prior.date) f

/-- The single-stage variance uses the same prepared state as the fixed
entrance mean, for every fixed annular probe at that date. -/
theorem registeredEntranceVariance_fixed {S : ScalarModel.BH.Shape} {δ J : ℝ}
    {g : ScalarModel.BH.Geometry S δ} {A : Canonical.BH.Continuation g J}
    {prior : Prior} {a : ℝ} {n : ℕ} (D : Control prior w₀ A a n)
    (hy : Amplitude (toAmp ScalarModel.BH.units (A.y a))) (hv : Amplitude D.velocity)
    (hFixed : fixedStep D) {f : Amp} (hf : ScalarModel.Annular f) :
    Tendsto (fun R => entranceVarianceError D R f) atTop (𝓝 0) := by
  have hPrep := hFixed.2.1.mono fun _ h => h.1
  have h := QG.Scalar.Geometry.calibration_prepared_entranceVariance_limit
    (lateShear c) completedSectors whiteBasis rfl D hy hv hPrep hf
  simpa only [entranceVarianceError, sub_self] using h.sub_const
    (gaussian prior n (A.tangent a prior.date) f)

/-- At stage `n` test both references on the first `n+1` listed date and
probe pairs, using the tolerance of the simultaneous energy test. -/
def calibrationEntranceVarianceTest {x : Realized c} {w : Field x} {S : Bool → ScalarModel.BH.Shape}
    {δ J : ℝ} {g : ∀ i, ScalarModel.BH.Geometry (S i) δ} {A : ∀ i, Canonical.BH.Continuation (g i) J}
    {prior : Prior} (D : ∀ i a n, Control prior w (A i) a n)
    (date : ℕ → ℝ) (probe : ℕ → Amp) (n : ℕ) (R : ℝ) : Prop :=
  ∀ i (k : Fin (n+1)), |entranceVarianceError (D i (date k) n) R (probe k)| ≤ 1 / ((n : ℝ) + 1)

/-- A fixed stage makes only finitely many variance demands. -/
theorem registeredEntranceVarianceTest_eventually {S : Bool → ScalarModel.BH.Shape}
    {δ J : ℝ} {g : ∀ i, ScalarModel.BH.Geometry (S i) δ} {A : ∀ i, Canonical.BH.Continuation (g i) J}
    {prior : Prior} (D : ∀ i a n, Control prior w₀ (A i) a n)
    (hy : ∀ i a, Amplitude (toAmp ScalarModel.BH.units ((A i).y a)))
    (hv : ∀ i a n, Amplitude (D i a n).velocity) (hFixed : ∀ i a n, fixedStep (D i a n))
    (date : ℕ → ℝ) (probe : ℕ → Amp) (hProbe : ∀ k, ScalarModel.Annular (probe k)) (n : ℕ) :
    ∀ᶠ R in atTop, calibrationEntranceVarianceTest D date probe n R := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro k
  have h := registeredEntranceVariance_fixed (D i (date k) n) (hy i (date k))
    (hv i (date k) n) (hFixed i (date k) n) (hProbe k)
  have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
  exact ((Metric.tendsto_nhds.mp h) _ hpos).mono fun R hR => by
    simpa only [Real.dist_eq, sub_zero] using hR.le

/-- Along any ladder testing the selected stage, the variance error tends
to zero at each listed date and probe on each of the two references. -/
theorem entranceVariance_tendsto_onLadder {x : Realized c} {w : Field x} {S : Bool → ScalarModel.BH.Shape}
    {δ J : ℝ} {g : ∀ i, ScalarModel.BH.Geometry (S i) δ} {A : ∀ i, Canonical.BH.Continuation (g i) J}
    {prior : Prior} (D : ∀ i a n, Control prior w (A i) a n) (l : Ladder)
    (date : ℕ → ℝ) (probe : ℕ → Amp)
    (hTest : ∀ᶠ R in atTop, calibrationEntranceVarianceTest D date probe (l.index R) R)
    (i : Bool) (k : ℕ) :
    Tendsto (fun R => entranceVarianceError (D i (date k) (l.index R)) R (probe k)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hTol : Tendsto (fun R => (1 : ℝ) / ((l.index R : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp l.tends
  filter_upwards [hTest, l.tends.eventually_ge_atTop k, hTol.eventually_lt_const hε] with R hR hk hεR
  have hk' : k < l.index R + 1 := Nat.lt_succ_of_le hk
  have hBound := hR i ⟨k, hk'⟩
  simpa only [Real.dist_eq, sub_zero] using hBound.trans_lt hεR

/-- One refinement keeps the original tests, both exact registered
entrance settings and compact-date physical energy preparation. It also
controls the measured entrance variance on every pair in a bank fixed
before the refinement, with the correct Gaussian at each selected stage. -/
theorem StageSchedule.exists_registeredEntranceVarianceSettings
    {E : ScheduleInputs} (S₀ : StageSchedule E)
    {S : Bool → ScalarModel.BH.Shape} {δ J : ℝ} {g : ∀ i, ScalarModel.BH.Geometry (S i) δ}
    {A : ∀ i, Canonical.BH.Continuation (g i) J} {prior : Prior}
    (D : ∀ i a n, Control prior w₀ (A i) a n)
    (hy : ∀ i a, Amplitude (toAmp ScalarModel.BH.units ((A i).y a)))
    (hv : ∀ i a n, Amplitude (D i a n).velocity) (hFixed : ∀ i a n, fixedStep (D i a n))
    (pace : ℕ → ℕ) (test : ℕ → ℝ → Prop) (hTest : ∀ n, ∀ᶠ R in atTop,
      test n R ∧ calibrationEnergyTest D n R)
    (date : ℕ → ℝ) (probe : ℕ → Amp) (hProbe : ∀ k, ScalarModel.Annular (probe k)) :
    ∃ E' : ScheduleInputs, ∃ S' : StageSchedule E',
      ∃ M : ∀ i a, Canonical.BH.Calibration.Setting prior S'.calibrationLadder w₀ (A i) a,
        (E'.bandwidth = E.bandwidth ∧ E'.bandwidthFloor = E.bandwidthFloor ∧
          E'.overlap = E.overlap ∧ E'.cost = E.cost) ∧
        (∀ i a, (M i a).control = D i a) ∧
        (∀ᶠ R in atTop, pace (S'.calibrationLadder.index R) ≤ S₀.calibrationLadder.index R ∧
          ∀ n ≤ S'.calibrationLadder.index R + 1, E.test n R ∧ E.overlap n R ∧ test n R ∧
            calibrationEntranceVarianceTest (fun i a => (M i a).control) date probe n R) ∧
        (∀ K : Set ℝ, IsCompact K → ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ i, ∀ a ∈ K,
          let T := (M i a).control (S'.calibrationLadder.index R)
          physical T R ∧ |energyError T R| ≤ ε) ∧
        (∀ i k, Tendsto (fun R => entranceVarianceError
          ((M i (date k)).control (S'.calibrationLadder.index R)) R (probe k)) atTop (𝓝 0)) := by
  let varianceTest := calibrationEntranceVarianceTest D date probe
  have hVariance n := registeredEntranceVarianceTest_eventually D hy hv hFixed date probe hProbe n
  have hCombined n : ∀ᶠ R in atTop, (test n R ∧ varianceTest n R) ∧ calibrationEnergyTest D n R :=
    ((hTest n).and (hVariance n)).mono fun _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩
  obtain ⟨S', hPreserved, hEnergy⟩ := S₀.exists_pairedCalibrationRefinement D pace _ hCombined
  obtain ⟨M, hControl, hPhysical⟩ := registeredEntranceSettings S'.calibrationLadder D hy hv hFixed hEnergy
  have hEq : (fun i a => (M i a).control) = D := funext fun i => funext (hControl i)
  refine ⟨_, S', M, ⟨rfl, rfl, rfl, rfl⟩, hControl, ?_, hPhysical, ?_⟩
  · rw [hEq]
    exact hPreserved
  · have hSelected : ∀ᶠ R in atTop,
        calibrationEntranceVarianceTest (fun i a => (M i a).control) date probe
          (S'.calibrationLadder.index R) R := by
      rw [hEq]
      exact hPreserved.mono fun R hR =>
        (hR.2 (S'.calibrationLadder.index R) (Nat.le_succ _)).2.2.2
    exact entranceVariance_tendsto_onLadder (fun i a => (M i a).control)
      S'.calibrationLadder date probe hSelected

end QG.Scalar.Integration
