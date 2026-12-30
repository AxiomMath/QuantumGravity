import QG.Scalar.Integration.Calibration.RegisteredGaussianDomains
import QG.Scalar.Integration.Operations.NativeBandwidthSchedule
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshSchedule

/-! A common receiver refinement for the original registered calibration. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Integration

open ScalarModel Witness Boson QG.Approximation
open ScalarModel.BH.Composite Canonical.BH.Calibration
open Canonical.BH.FractionSymbol (Stage scalar)
open QG.Scalar.Geometry (radialReceiverMeshTest radialReceiverMeshTest_eventually)

variable {c : Constants} {P : WeightedAxes} {m k : ℕ → ℕ}
    {F : FactorFamily (elementaryBoundary c)}
    {p : CutPlan F.finalLaws P m} {q : CutPlan F.stopLaws P k}
    {o s : OperatingData completedHilbert}
    {J : ℝ} {barrier : ScalarModel.BH.Barrier} {prior : Prior}

variable (B : Canonical.BH.System (Fields.field F.finalLaws p o) (registeredFactors F p o) J barrier)
    (h : RegisteredPair F p q o s)
    (D : ∀ i a n, Difference prior n ((B.pair.ref i).evolution.tangent a prior.date))
    (M : ∀ i a, ℕ → Branch ((B.pair.ref i).evolution.y a) ((B.pair.ref i).evolution.a a))
    (v : Bool → ℝ → ℕ → Amp)
    (hScale : ∀ i a n, scaleGen (toAmp ScalarModel.BH.units ((B.pair.ref i).evolution.y a)) (v i a n))
    (hSmooth : ∀ i a n, SmoothEnergy (toEnergy ScalarModel.BH.units (v i a n)))

/-- Choose the admitted physical Gaussian family once, before supplying
the compact-date energy comparison or choosing a receiver refinement. -/
def RegisteredPair.pairedPhysicalGaussianControlsOfScaleGen :
    ∀ i a n, Control prior (Fields.field F.finalLaws p o) (B.pair.ref i).evolution a n :=
  (RegisteredPair.exists_pairedPhysicalGaussianControls_at_positive_scales B h D M v hScale hSmooth).choose

/-- The chosen family preserves the native data and is physical at
every positive scale, simultaneously at both references and all dates. -/
theorem RegisteredPair.pairedPhysicalGaussianControlsOfScaleGen_spec :
    let T := RegisteredPair.pairedPhysicalGaussianControlsOfScaleGen B h D M v hScale hSmooth
    ∀ i a n, (T i a n).diff = D i a n ∧ (T i a n).mass = M i a n ∧
      (T i a n).velocity = v i a n ∧ ∀ R > 0, physical (T i a n) R := by
  intro T i a n
  obtain ⟨_, hT⟩ :=
    (RegisteredPair.exists_pairedPhysicalGaussianControls_at_positive_scales B h D M v hScale hSmooth).choose_spec
  obtain ⟨hD, hM, hv, hR⟩ := hT i a n
  exact ⟨hD, hM, hv, fun R hPos => (hR R hPos).1⟩

/-- One refinement tests the actual mesh at each supplied receiver date,
the fitted native bandwidth, and both entrance calibrations. Every
original and added test holds for the prefix through the successor and
at each transition radius. The exact same Gaussian controls occur in
the settings, the compact-date energy comparison, and the variance. -/
theorem StageSchedule.exists_registeredReceiverCalibrationRefinement {A : ScheduleInputs}
    (S : StageSchedule A) (pace : ℕ → ℕ)
    {first : ℝ} (native : Canonical.BH.AxialInput.NativeBands B.Y.path first)
    (mesh : ∀ j, Stage B.clock.s j)
    (hMesh : ∀ z : Amp, Amplitude z →
      Tendsto (fun j => normAmp (scalar ((mesh j).project z) - scalar z)) atTop (𝓝 0))
    (receiverDate : Bool → ℝ) (radius width chart : ℕ → ℝ)
    (hWidth : ∀ n, 0 < width n) (hChart : ∀ n, 0 < chart n)
    (date : ℕ → ℝ) (probe : ℕ → Amp) (hProbe : ∀ j, ScalarModel.Annular (probe j))
    (hZero : ∀ i a n, normAmp ((B.pair.ref i).evolution.y a) = 0 →
      (∀ j, (D i a n).weight j = 0) ∧ v i a n =ᵐ[MeasureTheory.volume] 0)
    (hNonzero : ∀ i a n, normAmp ((B.pair.ref i).evolution.y a) ≠ 0 →
      0 < (M i a n).energy ((B.pair.ref i).evolution.y a) ∧
      HasDerivAt ((M i a n).energy ∘ Canonical.BH.Calibration.packet
        ((B.pair.ref i).evolution.y a) (v i a n))
        ((M i a n).energy ((B.pair.ref i).evolution.y a)) (0 : ℝ))
    (hEnergy :
      let T := RegisteredPair.pairedPhysicalGaussianControlsOfScaleGen B h D M v hScale hSmooth
      ∀ n i (K : Set ℝ), IsCompact K → ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ a ∈ K,
        |energyError (T i a n) R| ≤ ε) :
    let T := RegisteredPair.pairedPhysicalGaussianControlsOfScaleGen B h D M v hScale hSmooth
    let receiverTest := fun n R =>
      (∀ i, radialReceiverMeshTest (B.pair.ref i).evolution (receiverDate i) mesh radius width chart n R) ∧
      nativeBandwidthTest native n R ∧ calibrationEntranceVarianceTest T date probe n R
    ∃ E : ScheduleInputs, ∃ S' : StageSchedule E,
      ∃ N : ∀ i a, Canonical.BH.Calibration.Setting prior S'.calibrationLadder
        (Fields.field F.finalLaws p o) (B.pair.ref i).evolution a,
        (E.bandwidth = A.bandwidth ∧ E.bandwidthFloor = A.bandwidthFloor ∧
          E.overlap = A.overlap ∧ E.cost = A.cost) ∧
        (∀ n R, E.test n R ↔ A.test n R ∧ receiverTest n R ∧ calibrationEnergyTest T n R) ∧
        (∀ i a, (N i a).control = T i a) ∧
        (∀ᶠ R in atTop, pace (S'.index R) ≤ S.index R ∧
          ∀ n ≤ S'.index R + 1, A.test n R ∧ A.overlap n R ∧
            receiverTest n R ∧ calibrationEnergyTest T n R) ∧
        (∀ n,
          let R := S'.start (n + 1)
          pace (n + 1) ≤ S.index R ∧ ∀ j ≤ n + 2, A.test j R ∧ A.overlap j R ∧
            receiverTest j R ∧ calibrationEnergyTest T j R) ∧
        (∀ K : Set ℝ, IsCompact K → ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ i, ∀ a ∈ K,
          let U := (N i a).control (S'.calibrationLadder.index R)
          physical U R ∧ |energyError U R| ≤ ε) ∧
        ∀ i j, Tendsto (fun R => entranceVarianceError
          ((N i (date j)).control (S'.calibrationLadder.index R)) R (probe j)) atTop (𝓝 0) := by
  let T := RegisteredPair.pairedPhysicalGaussianControlsOfScaleGen B h D M v hScale hSmooth
  have hT : ∀ i a n, (T i a n).diff = D i a n ∧ (T i a n).mass = M i a n ∧
      (T i a n).velocity = v i a n ∧ ∀ R > 0, physical (T i a n) R :=
    RegisteredPair.pairedPhysicalGaussianControlsOfScaleGen_spec B h D M v hScale hSmooth
  have hPhysicalEnergy (n i) (K : Set ℝ) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ R in atTop, ∀ a ∈ K, physical (T i a n) R ∧ |energyError (T i a n) R| ≤ ε := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hEnergy n i K hK ε hε] with R hR hSmall a ha
    exact ⟨(hT i a n).2.2.2 R hR, hSmall a ha⟩
  have hy (i : Bool) (a : ℝ) : Amplitude (toAmp ScalarModel.BH.units ((B.pair.ref i).evolution.y a)) :=
    ((B.pair.ref i).evolution.lift a).2.2.1
  have hv (i : Bool) (a : ℝ) (n : ℕ) : Amplitude (T i a n).velocity := by
    rw [(hT i a n).2.2.1]
    exact (hScale i a n).1
  have hFixed (i : Bool) (a : ℝ) (n : ℕ) : fixedStep (T i a n) := by
    obtain ⟨hd, hm, hv', hPhysical⟩ := hT i a n
    have hLimit : Tendsto (energyError (T i a n)) atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      have hSmall := hEnergy n i {a} isCompact_singleton (ε / 2) (by positivity)
      exact hSmall.mono fun R hR => by
        simpa only [Real.dist_eq, sub_zero] using
          (hR a (by simp)).trans_lt (half_lt_self hε)
    have hEventually := (eventually_gt_atTop (0 : ℝ)).mono fun R hR => hPhysical R hR
    apply registeredEntrance_fixedStep (T i a n) (hy i a) (hv i a n) _ _ _ _ hEventually hLimit
    · rw [hv']
      exact hScale i a n
    · rw [hv']
      exact hSmooth i a n
    · rw [hd, hv']
      exact hZero i a n
    · rw [hm, hv']
      exact hNonzero i a n
  let receiverTest (n : ℕ) (R : ℝ) :=
    (∀ i, radialReceiverMeshTest (B.pair.ref i).evolution (receiverDate i) mesh radius width chart n R) ∧
    nativeBandwidthTest native n R ∧ calibrationEntranceVarianceTest T date probe n R
  have hTest (n : ℕ) : ∀ᶠ R in atTop, receiverTest n R ∧ calibrationEnergyTest T n R := by
    have hRadial := eventually_all.mpr fun i =>
      radialReceiverMeshTest_eventually (B.pair.ref i).evolution (receiverDate i)
        mesh hMesh radius width chart n (hWidth n) (hChart n)
    exact (hRadial.and ((nativeBandwidthTest_eventually native n).and
      (registeredEntranceVarianceTest_eventually T hy hv hFixed date probe hProbe n))).and
        (calibrationEnergyTest_eventually T n (hPhysicalEnergy n))
  obtain ⟨S', _, hCompact⟩ := S.exists_pairedCalibrationRefinement T pace receiverTest hTest
  have hSelected := S.withTests_eventually pace S'
  obtain ⟨N, hControl, hCompactN⟩ := registeredPairedGaussianSettings B S'.calibrationLadder T hv hFixed hCompact
  refine ⟨_, S', N, ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => Iff.rfl, hControl, hSelected,
    fun n => S.withTests_atTransition pace S' n, hCompactN, ?_⟩
  have hVariance : ∀ᶠ R in atTop,
      calibrationEntranceVarianceTest T date probe (S'.calibrationLadder.index R) R :=
    hSelected.mono fun R hR =>
      (hR.2 (S'.calibrationLadder.index R) (Nat.le_succ _)).2.2.1.2.2
  intro i j
  rw [hControl i (date j)]
  exact entranceVariance_tendsto_onLadder T S'.calibrationLadder date probe hVariance i j

end QG.Scalar.Integration
