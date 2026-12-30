import QG.Scalar.Integration.Registered
import QG.Scalar.Fields.Operators.Registered
import QG.Scalar.Geometry.Normalization.CalibrationPreparedPhysicalMean
import QG.Canonical.BlackHoles.Composite

/-! The exact entrance mean on the physical ladder of the registered cut. -/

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

/-- At the supplied preparation the calibrated entrance identity holds at the full selected
index of the already registered field. It is uniform on each compact date set that admits
the same physical preparation event. -/
theorem registeredEntranceMean_eventually
    {S : ScalarModel.BH.Shape} {δ : ℝ} {g : ScalarModel.BH.Geometry S δ} {J : ℝ}
    {A : Canonical.BH.Continuation g J} {prior : Prior} (l : Ladder)
    (T : ∀ a n, Control prior w₀ A a n)
    {K : Set ℝ} (hy : ∀ a ∈ K, Amplitude (toAmp ScalarModel.BH.units (A.y a)))
    (hv : ∀ a ∈ K, ∀ n, Amplitude (T a n).velocity)
    (hPrep : ∀ᶠ R in atTop, ∀ a ∈ K,
      let D := T a (l.index R)
      prepared D D.diff D.mass D.velocity R) :
    ∀ᶠ R in atTop, ∀ a ∈ K, ∀ f, ScalarModel.Annular f →
      let D := T a (l.index R)
      meanChange D R a f = multiplier D.diff D.mass * signal D.velocity f := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), hPrep] with R hR hRprep
  intro a ha f hf
  exact QG.Scalar.Geometry.calibration_prepared_entranceMean
    (lateShear c) completedSectors whiteBasis rfl _ hR (hy a ha) (hv a ha _) (hRprep a ha) hf

/-- At a fixed stage, physical preparation already supplies the entrance
mean clause. The branch and scale-direction conditions and the physical
energy limit are the remaining inputs to `fixedStep`. -/
theorem registeredEntrance_fixedStep
    {S : ScalarModel.BH.Shape} {δ : ℝ} {g : ScalarModel.BH.Geometry S δ} {J : ℝ}
    {A : Canonical.BH.Continuation g J} {prior : Prior} {a : ℝ} {n : ℕ}
    (T : Control prior w₀ A a n)
    (hy : Amplitude (toAmp ScalarModel.BH.units (A.y a))) (hv : Amplitude T.velocity)
    (hScale : scaleGen (toAmp ScalarModel.BH.units (A.y a)) T.velocity)
    (hSmooth : SmoothEnergy (toEnergy ScalarModel.BH.units T.velocity))
    (hZero : normAmp (A.y a) = 0 → (∀ i, T.diff.weight i = 0) ∧
      T.velocity =ᵐ[MeasureTheory.volume] 0)
    (hNonzero : normAmp (A.y a) ≠ 0 → 0 < T.mass.energy (A.y a) ∧
      HasDerivAt (T.mass.energy ∘ Canonical.BH.Calibration.packet (A.y a) T.velocity)
        (T.mass.energy (A.y a)) (0 : ℝ))
    (hPhysical : ∀ᶠ R in atTop, physical T R)
    (hEnergy : Tendsto (energyError T) atTop (𝓝 0)) : fixedStep T := by
  have hPrep := hPhysical.mono fun _ h => h.1
  refine ⟨⟨hScale, hSmooth, hZero, hNonzero, hPrep, fun f hf => ?_⟩, hPhysical, hEnergy⟩
  exact QG.Scalar.Geometry.calibration_prepared_entranceMean_limit
    (lateShear c) completedSectors whiteBasis rfl T hy hv hPrep hf

/-- Construct the setting at a date on the same registered field. The
fixed steps and physical ladder are the supplied nonblank controls, with
the entrance mean obtained at the selected index. -/
def registeredEntranceSetting
    {S : ScalarModel.BH.Shape} {δ : ℝ} {g : ScalarModel.BH.Geometry S δ} {J : ℝ}
    {A : Canonical.BH.Continuation g J} {prior : Prior} {a : ℝ} (l : Ladder)
    (T : ∀ n, Control prior w₀ A a n)
    (hy : Amplitude (toAmp ScalarModel.BH.units (A.y a)))
    (hv : ∀ n, Amplitude (T n).velocity) (hFixed : ∀ n, fixedStep (T n))
    (hPrep : ∀ᶠ R in atTop,
      let D := T (l.index R)
      prepared D D.diff D.mass D.velocity R) :
    Canonical.BH.Calibration.Setting prior l w₀ A a where
  control := T
  fixed := hFixed
  entryMean f hf := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hPrep] with R hR hRprep
    have h := QG.Scalar.Geometry.calibration_prepared_entranceMean
      (lateShear c) completedSectors whiteBasis rfl (T (l.index R)) hR hy (hv _) hRprep hf
    exact (sub_eq_zero.mpr h).symm

/-- Install the two reference settings on one physical ladder. The same
compact-date preparation used to check the energy also supplies the exact
entrance mean, with the original controls on both continuations. -/
theorem registeredEntranceSettings
    {S : Bool → ScalarModel.BH.Shape} {δ J : ℝ} {g : ∀ i, ScalarModel.BH.Geometry (S i) δ}
    {A : ∀ i, Canonical.BH.Continuation (g i) J} {prior : Prior} (l : Ladder)
    (T : ∀ i a n, Control prior w₀ (A i) a n)
    (hy : ∀ i a, Amplitude (toAmp ScalarModel.BH.units ((A i).y a)))
    (hv : ∀ i a n, Amplitude (T i a n).velocity) (hFixed : ∀ i a n, fixedStep (T i a n))
    (hEnergy : ∀ K : Set ℝ, IsCompact K → ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ i, ∀ a ∈ K,
      let D := T i a (l.index R)
      physical D R ∧ |energyError D R| ≤ ε) :
    ∃ M : ∀ i a, Canonical.BH.Calibration.Setting prior l w₀ (A i) a,
      (∀ i a, (M i a).control = T i a) ∧
      ∀ K : Set ℝ, IsCompact K → ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ i, ∀ a ∈ K,
        let D := (M i a).control (l.index R)
        physical D R ∧ |energyError D R| ≤ ε := by
  have hPrep (i : Bool) (a : ℝ) : ∀ᶠ R in atTop,
      let D := T i a (l.index R)
      prepared D D.diff D.mass D.velocity R :=
    (hEnergy {a} isCompact_singleton 1 one_pos).mono fun _ hR => (hR i a (by simp)).1.1
  exact ⟨fun i a => registeredEntranceSetting l (T i a) (hy i a) (hv i a) (hFixed i a) (hPrep i a),
    fun _ _ => rfl, hEnergy⟩

end QG.Scalar.Integration
