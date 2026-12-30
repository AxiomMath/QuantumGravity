import QG.Canonical.BlackHoles.Exterior
import QG.Scalar.Integration.Calibration.RegisteredEntranceVariance
import QG.Scalar.Geometry.Normalization.ContinuationScaleLabelWeights

/-! Physical finite Gaussian controls on the original registered references. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Integration

open ScalarModel Witness Boson QG.Approximation
open ScalarModel.BH.Composite Canonical.BH.Calibration

variable {c : Constants} {P : WeightedAxes} {m k : ℕ → ℕ}
    {F : FactorFamily (elementaryBoundary c)}
    {p : CutPlan F.finalLaws P m} {q : CutPlan F.stopLaws P k}
    {o s : OperatingData completedHilbert}
    {J : ℝ} {barrier : ScalarModel.BH.Barrier} {prior : Prior}

variable (B : Canonical.BH.System (Fields.field F.finalLaws p o) (registeredFactors F p o) J barrier)

/-- Both registered references admit the exact prepared Gaussian with
their supplied differences, branches and scaling directions. The
eventual physicality holds at each fixed date and stage. -/
theorem RegisteredPair.exists_pairedPhysicalGaussianControls (h : RegisteredPair F p q o s)
    (D : ∀ i a n, Difference prior n ((B.pair.ref i).evolution.tangent a prior.date))
    (M : ∀ i a, ℕ → Branch ((B.pair.ref i).evolution.y a) ((B.pair.ref i).evolution.a a))
    (v : Bool → ℝ → ℕ → Amp)
    (hScale : ∀ i a n, scaleGen (toAmp ScalarModel.BH.units ((B.pair.ref i).evolution.y a)) (v i a n))
    (hWeight : ∀ i a n l, Amplitude (weightAmp (labelWeight l) (v i a n))) :
    ∃ T : ∀ i a n, Control prior (Fields.field F.finalLaws p o) (B.pair.ref i).evolution a n,
      ∀ i a n, (T i a n).diff = D i a n ∧ (T i a n).mass = M i a n ∧
        (T i a n).velocity = v i a n ∧ ∀ᶠ R in atTop, physical (T i a n) R := by
  have hControl (i : Bool) (a : ℝ) (n : ℕ) :
      ∃ T : Control prior (Fields.field F.finalLaws p o) (B.pair.ref i).evolution a n,
        T.diff = D i a n ∧ T.mass = M i a n ∧ T.velocity = v i a n ∧ ∀ᶠ R in atTop, physical T R :=
    Geometry.PriorGaussian.exists_physical_prepared_gaussian_of_comovingLabelWeights
      h.1.2.2 (lateShear c) completedSectors whiteBasis rfl (D i a n) (M i a n) (v i a n)
      ((B.pair.ref i).evolution.lift a).2.2.1 (hScale i a n).1
      (Geometry.continuation_macro_labelWeight (B.pair.ref i).evolution a) (hWeight i a n)
  choose T hT using hControl
  exact ⟨T, hT⟩

/-- The original continuation and its smooth scale generator supply both
label weights for the same physical Gaussian controls. -/
theorem RegisteredPair.exists_pairedPhysicalGaussianControlsOfScaleGen
    (h : RegisteredPair F p q o s)
    (D : ∀ i a n, Difference prior n ((B.pair.ref i).evolution.tangent a prior.date))
    (M : ∀ i a, ℕ → Branch ((B.pair.ref i).evolution.y a) ((B.pair.ref i).evolution.a a))
    (v : Bool → ℝ → ℕ → Amp)
    (hScale : ∀ i a n, scaleGen (toAmp ScalarModel.BH.units ((B.pair.ref i).evolution.y a)) (v i a n))
    (hSmooth : ∀ i a n, SmoothEnergy (toEnergy ScalarModel.BH.units (v i a n))) :
    ∃ T : ∀ i a n, Control prior (Fields.field F.finalLaws p o) (B.pair.ref i).evolution a n,
      ∀ i a n, (T i a n).diff = D i a n ∧ (T i a n).mass = M i a n ∧
        (T i a n).velocity = v i a n ∧ ∀ᶠ R in atTop, physical (T i a n) R :=
  RegisteredPair.exists_pairedPhysicalGaussianControls B h D M v hScale fun i a n =>
    Geometry.continuation_scale_labelWeight (B.pair.ref i).evolution a (hScale i a n) (hSmooth i a n)

/-- One refinement retains the schedule tests and takes both original
references at the same stage. The supplied date and probe bank is fixed
before refinement. On its increasing finite prefix the selected
Gaussian is physical and its entrance variance passes the stage test. -/
theorem StageSchedule.exists_pairedPhysicalGaussianLadder {E : ScheduleInputs}
    (S : StageSchedule E) (h : RegisteredPair F p q o s)
    (D : ∀ i a n, Difference prior n ((B.pair.ref i).evolution.tangent a prior.date))
    (M : ∀ i a, ℕ → Branch ((B.pair.ref i).evolution.y a) ((B.pair.ref i).evolution.a a))
    (v : Bool → ℝ → ℕ → Amp)
    (hScale : ∀ i a n, scaleGen (toAmp ScalarModel.BH.units ((B.pair.ref i).evolution.y a)) (v i a n))
    (hSmooth : ∀ i a n, SmoothEnergy (toEnergy ScalarModel.BH.units (v i a n)))
    (pace : ℕ → ℕ) (date : ℕ → ℝ) (probe : ℕ → Amp) (hProbe : ∀ j, ScalarModel.Annular (probe j)) :
    ∃ T : ∀ i a n, Control prior (Fields.field F.finalLaws p o) (B.pair.ref i).evolution a n, ∃ E' : ScheduleInputs, ∃ S' : StageSchedule E',
      (E'.bandwidth = E.bandwidth ∧ E'.bandwidthFloor = E.bandwidthFloor ∧
        E'.overlap = E.overlap ∧ E'.cost = E.cost) ∧
      (∀ i a n, (T i a n).diff = D i a n ∧ (T i a n).mass = M i a n ∧
        (T i a n).velocity = v i a n ∧ ∀ᶠ R in atTop, physical (T i a n) R) ∧
      (∀ᶠ R in atTop, pace (S'.calibrationLadder.index R) ≤ S.calibrationLadder.index R ∧
        ∀ n ≤ S'.calibrationLadder.index R + 1, E.test n R ∧ E.overlap n R ∧
          (∀ i (j : Fin (n + 1)), physical (T i (date j) n) R) ∧
          calibrationEntranceVarianceTest T date probe n R) ∧
      (∀ i j, (∀ᶠ R in atTop,
        let U := T i (date j) (S'.calibrationLadder.index R)
        physical U R ∧ ∀ f, ScalarModel.Annular f →
          meanChange U R (date j) f = multiplier U.diff U.mass * signal U.velocity f) ∧
        Tendsto (fun R => entranceVarianceError
          (T i (date j) (S'.calibrationLadder.index R)) R (probe j)) atTop (𝓝 0)) := by
  obtain ⟨T, hT⟩ := RegisteredPair.exists_pairedPhysicalGaussianControlsOfScaleGen B h D M v hScale hSmooth
  have hy (i : Bool) (a : ℝ) : Amplitude (toAmp ScalarModel.BH.units ((B.pair.ref i).evolution.y a)) :=
    ((B.pair.ref i).evolution.lift a).2.2.1
  have hv (i : Bool) (a : ℝ) (n : ℕ) : Amplitude (T i a n).velocity := by
    rw [(hT i a n).2.2.1]
    exact (hScale i a n).1
  have hPhysical (i : Bool) (a : ℝ) (n : ℕ) := (hT i a n).2.2.2
  let test (n : ℕ) (R : ℝ) := (∀ i (j : Fin (n + 1)), physical (T i (date j) n) R) ∧
    calibrationEntranceVarianceTest T date probe n R
  have hTest (n : ℕ) : ∀ᶠ R in atTop, test n R := by
    apply Eventually.and
    · exact eventually_all.mpr fun i => eventually_all.mpr fun j => hPhysical i (date j) n
    · apply eventually_all.mpr
      intro i
      apply eventually_all.mpr
      intro j
      let U := T i (date j) n
      have hPrep := (hPhysical i (date j) n).mono fun _ hR => hR.1
      have hVar := Geometry.calibration_prepared_entranceVariance_limit (lateShear c) completedSectors
        whiteBasis rfl U (hy i (date j)) (hv i (date j) n) hPrep (hProbe j)
      have hError : Tendsto (fun R => entranceVarianceError U R (probe j)) atTop (𝓝 0) := by
        simpa only [entranceVarianceError, sub_self] using
          hVar.sub_const (gaussian prior n ((B.pair.ref i).evolution.tangent (date j) prior.date) (probe j))
      have hPos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      exact ((Metric.tendsto_nhds.mp hError) _ hPos).mono fun R hR => by
        simpa only [Real.dist_eq, sub_zero] using hR.le
  obtain ⟨S', hS'⟩ := S.existsCalibrationRefinement pace test hTest
  refine ⟨T, _, S', ⟨rfl, rfl, rfl, rfl⟩, hT, hS', ?_⟩
  have hSelected : ∀ᶠ R in atTop, test (S'.calibrationLadder.index R) R :=
    hS'.mono fun R hR => (hR.2 (S'.calibrationLadder.index R) (Nat.le_succ _)).2.2
  intro i j
  refine ⟨?_, entranceVariance_tendsto_onLadder T S'.calibrationLadder date probe
    (hSelected.mono fun _ hR => hR.2) i j⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hSelected,
    S'.calibrationLadder.tends.eventually_ge_atTop j] with R hR hTestR hj
  let n := S'.calibrationLadder.index R
  have hU : physical (T i (date j) n) R := hTestR.1 i ⟨j, Nat.lt_succ_of_le hj⟩
  exact ⟨hU, fun f hf => Geometry.calibration_prepared_entranceMean
    (lateShear c) completedSectors whiteBasis rfl (T i (date j) n) hR
      (hy i (date j)) (hv i (date j) n) hU.1 hf⟩

/-- A compact-date comparison on the same selected controls upgrades the
sampled physical ladder to native settings. The fixed-step branch and
energy data and the compact-date comparison are supplied on those controls. -/
theorem registeredPairedGaussianSettings
    (l : Ladder) (T : ∀ i a n, Control prior (Fields.field F.finalLaws p o) (B.pair.ref i).evolution a n)
    (hv : ∀ i a n, Amplitude (T i a n).velocity) (hFixed : ∀ i a n, fixedStep (T i a n))
    (hEnergy : ∀ K : Set ℝ, IsCompact K → ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ i, ∀ a ∈ K,
      let U := T i a (l.index R)
      physical U R ∧ |energyError U R| ≤ ε) :
    ∃ N : ∀ i a, Canonical.BH.Calibration.Setting prior l (Fields.field F.finalLaws p o) (B.pair.ref i).evolution a,
      (∀ i a, (N i a).control = T i a) ∧
      ∀ K : Set ℝ, IsCompact K → ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ i, ∀ a ∈ K,
        let U := (N i a).control (l.index R)
        physical U R ∧ |energyError U R| ≤ ε :=
  registeredEntranceSettings l T (fun i a => ((B.pair.ref i).evolution.lift a).2.2.1) hv hFixed hEnergy

end QG.Scalar.Integration
