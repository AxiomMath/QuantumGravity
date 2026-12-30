import QG.Scalar.Integration.ClockLines.RegisteredLinePhysicalMotion
import QG.Scalar.Integration.ClockLines.RegisteredLineFractionSeed
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineSpatialCompression
import QG.Scalar.Integration.Calibration.RegisteredNativeAntiWick

/-! The full rotation and reflection averages precede both outer
windows. The energy and counterterm share the very same wide legs.
Only the fraction uses the sharp number cap. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff NNReal

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson Witness Fields QG.Scalar.Geometry
open Canonical.BH (FittedPath bandProject)
open Canonical.BH.FractionSymbol
open Scattering (RadialMotion)
open NativeAntiWickCoherent (MeshSpace label)
open NativeCountPair NativeTranslatedPairFit NativeHeatCorrection PhysicalCorrectionSeed

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "S" => completedSectors
local notation "E" => completedHilbert

theorem lineTaper_measurable {s : Schedule} {j : ℕ} (T : Stage s j) : Measurable T.taper := by
  have h : Continuous (fun t => 1 - (1 - T.taper t)) :=
    continuous_const.sub (T.taperStep.2.1 0).continuous
  simpa only [sub_sub_cancel] using h.measurable

/-- One choice of the corrected fraction middle, its sharp legs and
the closed compression. This gives the spectral and momentum premises
of the unplaced reads without a symmetry premise on any seed. -/
theorem eventually_linePhysical_of_symbol {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] :
    ∀ᶠ n : ℕ in atTop, ∀ (c : Constants) {s : Schedule} {J : ℝ} {a : Canonical.BH.Pair J},
    n ≤ s.floor → 0 < J → ∀ (V : RegisteredFractionInstallation a s)
      (B : ∀ j, MeshSpace (V.stage j).modes → ℝ) (D : ℕ → ℕ → ℝ≥0)
      (_hTwo : ∀ j, ContDiff ℝ 2 (B j)) (_hSupp : ∀ j, HasCompactSupport (B j))
      (_hZero : ∀ j w, ‖B j w‖ ≤ D j 0)
      (_hSecond : ∀ j w, ‖iteratedFDeriv ℝ 2 (B j) w‖ ≤ D j 2)
      (_hSlow : ∀ k, subpower atTop r (fun j => (D j k : ℝ)) 0)
      (baseMin : ℝ) (energy wide counts : Plateau)
      (fit : ∀ j, MeshSpace (V.stage j).modes → ℝ)
      (hFit : ∀ j, ContDiff ℝ 2 (fit j)) (hCompact : ∀ j, HasCompactSupport (fit j))
      {ι : ℕ → Type} [∀ j, Fintype (ι j)] {probe : ∀ j, ι j → Amp}
      (rows : ∀ j, RegularCutPairAnalysis E (ι j)),
    (∀ j, RegularCutPairRealizes S c s j wide (probe j) (rows j)) →
    ∀ (M : ℕ → Op E) (B₀ V₁ : ℕ → completedHilbert.E →L[ℂ] K),
    let correction j := correctionSeed S c.hbar (length c (r j)) (M j) (B₀ j) (V₁ j) (rows j)
    let F j := regularTransportedEnergyFitSeed S (registeredAntiWickModes c j (V.stage j).modes)
      c s j c.hbar c.quantum (V.stage j).taper (lineTaper_measurable _) wide
      (fit j) (hFit j) (hCompact j) (rows j)
    (∀ j, IsSelfAdjoint (correction j)) → subpower atTop r (fun j => ‖correction j‖) 0 →
    ∃ (d : Canonical.BH.Compression (elementaryInputs c).witness J s)
      (M₁ : ℕ → Op E) (A : ∀ j, RegularCutPairAnalysis E (Fin (V.stage j).count)),
      let Z j := ((length c (r j))^3)⁻¹ • fractionPairOperator (M₁ j)
        (spatialTranslation S c.hbar) (spatialTranslation_cont _ _) (A j)
      (∀ j, CountPairRealizes S (countCap S c.hbar ((r j)^3)) (r j)
        (fun i => dilate (length c (r j)) ((V.stage j).probe i)) (A j)) ∧
      (∀ j, let Q := registeredAntiWickModes c j (V.stage j).modes
        DS.antiWick (completedSectors.fock 1) Q
          (fun w => corrected (V.stage j).modes (B j) (r j)⁻¹
            ((r j)⁻¹ • label Q w)) (M₁ j)) ∧
      subpower atTop r (fun j => ‖M₁ j‖) 0 ∧
      baseMin ≤ d.guard.base ∧ d.guard.steps = guardSteps ∧ d.guard.w = selectorWeight ∧
      GuardInput S d.guard d.P d.G ∧ d.windows.energy = energy ∧ d.windows.counts = counts ∧
      regularFormPriceBounds d.P d.C ∧
      (∀ j,
        let T : Op E := d.windows.energy.window (d.windows.activeEnergy j) j 1
        let U := d.windows.counts.window (completedSectors.fock c.hbar).number j ((r j)^2)
        (d.windows.fit j).operator = everywhere (T * lineAverage S (F j) * T) ∧
          d.windows.correction j = T * lineAverage S (correction j) * T ∧ d.Z j = U * lineAverage S (Z j) * U) ∧
      (∀ m : RadialMotion, ∀ e, MeasurableSet e →
        Function.Commute (d.C.P e) (m.act (elementaryInputs c).witness)) ∧
      (∀ m : RadialMotion, ∀ j ≥ s.floor, Function.Commute (d.Z j) (m.act (elementaryInputs c).witness)) ∧
      ∀ j ≥ s.floor, ∀ u, QG.Scalar.Binding.RowMomentum.cut (elementaryInputs c).witness
        (Metric.closedBall 0 (r j / 100)) (bandProject d j u) = bandProject d j u := by
  filter_upwards [eventually_spatialCompression] with n compress
  intro c s J a late hJ V B D hTwo hSupp hZero hSecond hSlow baseMin energy wide counts
    fit smooth compact ι inst probe rows hRows M B₀ V₁ correction F hD small
  obtain ⟨M₁, A, cap, middle, price, adj⟩ :=
    lineFraction_seed_of_symbol (elementaryInputs c).witness V B D hTwo hSupp hZero hSecond hSlow
  let Z j := ((length c (r j))^3)⁻¹ • fractionPairOperator (M₁ j)
    (spatialTranslation S c.hbar) (spatialTranslation_cont _ _) (A j)
  let avg (f : ℕ → Op E) j := lineAverage S (f j)
  have move (m : RadialMotion) (j : ℕ) (_ : s.floor ≤ j) :
      let U := m.act (elementaryInputs c).witness
      Function.Commute (avg F j) U ∧ Function.Commute (avg correction j) U ∧ Function.Commute (avg Z j) U :=
    ⟨lineEnergy_motion c (hRows j) (registeredAntiWickModes c j (V.stage j).modes)
        (V.stage j).taper (lineTaper_measurable (V.stage j))
        (fit j) (smooth j) (compact j) m,
      lineCorrection_motion c (hRows j) (M j) (B₀ j) (V₁ j) m,
      lineFractionSeed_motion c (j := j) (A := A j) (cap j) (M₁ j) m⟩
  have hF (j : ℕ) : IsSelfAdjoint (F j) :=
    regularTransportedEnergyFitSeed_selfAdjoint S (registeredAntiWickModes c j (V.stage j).modes)
      c s j c.hbar c.quantum (V.stage j).taper (lineTaper_measurable _) wide
      (fit j) (smooth j) (compact j) (rows j)
  obtain ⟨d, base, steps, weight, guard, he, hc, prices, windows, cut⟩ :=
    compress (x := (elementaryInputs c).witness) late hJ S rfl baseMin energy counts
      (avg F) (avg correction) (avg Z) (fun j => lineAverage_selfAdjoint S _ (hF j))
      (fun j => lineAverage_selfAdjoint S _ (hD j)) (fun j => lineAverage_selfAdjoint S _ (adj j))
      (lineAverage_subpower S correction small) (fun y => move (.spatial y))
  have motion (m : RadialMotion) := (lineSeed_motion d S rfl guard m (avg F) (avg correction) (avg Z)
    (move m) (fun j _ => windows j)).2
  refine ⟨d, M₁, A, cap, fun j => ?_, price, base, steps, weight, guard, he, hc, prices,
    windows, fun m => (motion m).1, fun m => (motion m).2, fun j hj => (cut j hj).1⟩
  exact middle j (mul_pos (pow_pos (by norm_num) _) (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)))

/-- Specialize the physical compression to a fitted-path launch. -/
theorem eventually_linePhysical {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] :
    ∀ᶠ n : ℕ in atTop, ∀ (c : Constants) {s : Schedule} {J : ℝ} {a : Canonical.BH.Pair J},
    n ≤ s.floor → 0 < J → ∀ (V : RegisteredFractionInstallation a s)
      {P : FittedPath s a} (L : RegisteredFractionLaunch P V)
      (baseMin : ℝ) (energy wide counts : Plateau)
      (fit : ∀ j, MeshSpace (V.stage j).modes → ℝ)
      (hFit : ∀ j, ContDiff ℝ 2 (fit j)) (hCompact : ∀ j, HasCompactSupport (fit j))
      {ι : ℕ → Type} [∀ j, Fintype (ι j)] {probe : ∀ j, ι j → Amp}
      (rows : ∀ j, RegularCutPairAnalysis E (ι j)),
    (∀ j, RegularCutPairRealizes S c s j wide (probe j) (rows j)) →
    ∀ (M : ℕ → Op E) (B₀ V₁ : ℕ → completedHilbert.E →L[ℂ] K),
    let D j := correctionSeed S c.hbar (length c (r j)) (M j) (B₀ j) (V₁ j) (rows j)
    let F j := regularTransportedEnergyFitSeed S (registeredAntiWickModes c j (V.stage j).modes)
      c s j c.hbar c.quantum (V.stage j).taper (lineTaper_measurable _) wide
      (fit j) (hFit j) (hCompact j) (rows j)
    (∀ j, IsSelfAdjoint (D j)) → subpower atTop r (fun j => ‖D j‖) 0 →
    ∃ (d : Canonical.BH.Compression (elementaryInputs c).witness J s)
      (M₁ : ℕ → Op E) (A : ∀ j, RegularCutPairAnalysis E (Fin (V.stage j).count)),
      let Z j := ((length c (r j))^3)⁻¹ • fractionPairOperator (M₁ j)
        (spatialTranslation S c.hbar) (spatialTranslation_cont _ _) (A j)
      (∀ j, CountPairRealizes S (countCap S c.hbar ((r j)^3)) (r j)
        (fun i => dilate (length c (r j)) ((V.stage j).probe i)) (A j)) ∧
      (∀ j, let Q := registeredAntiWickModes c j (V.stage j).modes
        DS.antiWick (completedSectors.fock 1) Q
          (fun w => corrected (V.stage j).modes (L.extension.symbol j) (r j)⁻¹
            ((r j)⁻¹ • label Q w)) (M₁ j)) ∧
      subpower atTop r (fun j => ‖M₁ j‖) 0 ∧
      baseMin ≤ d.guard.base ∧ d.guard.steps = guardSteps ∧ d.guard.w = selectorWeight ∧
      GuardInput S d.guard d.P d.G ∧ d.windows.energy = energy ∧ d.windows.counts = counts ∧
      regularFormPriceBounds d.P d.C ∧
      (∀ j,
        let T : Op E := d.windows.energy.window (d.windows.activeEnergy j) j 1
        let U := d.windows.counts.window (completedSectors.fock c.hbar).number j ((r j)^2)
        (d.windows.fit j).operator = everywhere (T * lineAverage S (F j) * T) ∧
          d.windows.correction j = T * lineAverage S (D j) * T ∧ d.Z j = U * lineAverage S (Z j) * U) ∧
      (∀ m : RadialMotion, ∀ e, MeasurableSet e →
        Function.Commute (d.C.P e) (m.act (elementaryInputs c).witness)) ∧
      (∀ m : RadialMotion, ∀ j ≥ s.floor, Function.Commute (d.Z j) (m.act (elementaryInputs c).witness)) ∧
      ∀ j ≥ s.floor, ∀ u, QG.Scalar.Binding.RowMomentum.cut (elementaryInputs c).witness
        (Metric.closedBall 0 (r j / 100)) (bandProject d j u) = bandProject d j u := by
  filter_upwards [eventually_linePhysical_of_symbol (K := K)] with n compress
  intro c s J a late hJ V P L
  exact compress c late hJ V L.extension.symbol L.extension.price L.two L.extension.support
    (fun j w => by
      simpa only [norm_iteratedFDeriv_zero] using L.extension.bound j 0 (Nat.zero_le _) w)
    L.second L.extension.slow

end QG.Scalar.Integration.RegisteredClockBlocks
