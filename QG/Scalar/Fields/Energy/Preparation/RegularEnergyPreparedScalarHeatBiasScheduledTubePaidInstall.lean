import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeAdmissionBudget

/-! Scheduled admission for the original placed coefficient charts. -/

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Canonical.BH.FractionSymbol
open QG.Canonical.BH (native)
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Geometry NativeAperture NativeRadialRatio NativeCoefficientPlacedCover
open QG.Scalar.Integration (ScheduleInputs)

/-- Choose the overlap widths before the stage costs are paid. On all
sufficiently late dyads the paid probe and width rows install both
activation families on the original mesh and give the same overlap
estimate for the installed radial datum. The widths may be constrained
by the entrance widths of other calibrated estimates. -/
theorem regularHeatScheduledTube_paid_install {J : ℝ} (a : QG.Canonical.BH.Pair J)
    (W : ℕ → Bool → ℝ) (hW : ∀ n i, 0 < W n i) :
    ∃ ε lower : ℕ → Bool → ℝ, (∀ n i, 0 < ε n i ∧ ε n i ≤ W n i ∧ 0 < lower n i) ∧
      ∀ {s : Schedule} (S : ∀ j, Stage s j) (X ρ d H l K : ℕ → ℝ),
        (∀ᶠ j in atTop, ReferenceActivationCost a s 10 j (2 * s.band j)) →
        (∀ᶠ j in atTop, ∀ i, ((ε (s.m j) i)⁻¹) ^ (2 : ℕ) ≤
          2 * s.band j) →
        (∀ᶠ j in atTop, ∀ R, active R j → ∀ i, ∀ t ∈ Icc 0 (2 * activation s R / R),
          (a.ref i).evolution.launch 8 + t ∈ regularHeatScheduledTubeSlab a (s.m j) i) →
        (∀ᶠ j in atTop, 2 ≤ s.band j ∧ 0 ≤ X j ∧ 0 < d j ∧ 0 < H j ∧ 0 < l j ∧
          0 < ρ j ∧ ρ j ≤ 1 / s.band j ^ (8 : ℕ) ∧
          (d j)⁻¹ ≤ 2 * s.band j ∧ K j ≤ 2 * s.band j) →
        (∀ᶠ j in atTop, ∀ R, active R j → ∀ i : Bool, ∀ t ∈ Icc 0 (2 * activation s R / R),
          ∀ u : Amp, Amplitude u →
          let v := native R j (referencePath a i t)
          let T := S j
          let D := lpNorm (fun k => u k sc - v k sc) 2 volume
          D < d j →
            Function.support (weight T.probe T.cutoff u) ⊆ closedBall (0 : Space3) (H j) ∧
            Integrable (weight T.probe T.cutoff u) ∧ Integrable (fun y => weight T.probe T.cutoff u y • y) ∧
            l j ≤ normalization T.probe T.cutoff u ∧ ‖centre T.probe T.cutoff u‖ ≤ K j * D) →
        ∃ R₀ > (0 : ℝ), ∀ᶠ j in atTop,
          let T := S j
          let Z := regularHeatScheduledTubePlacedAmplitudes a s j R₀ (X j) (ρ j)
          ∃ V : Stage s j, V.valid ∧ V.tube = Z ∧ V.modes = T.modes ∧ V.project = T.project ∧
            V.count = T.count ∧ HEq V.probe T.probe ∧ V.edge = T.edge ∧ V.cutoff = T.cutoff ∧ V.taper = T.taper ∧
            V.radialData = T.radialData ∧
            (∀ γ : regularHeatScheduledTubeActivationIndex s R₀ j,
              ∀ p ∈ placedCoefficients V (regularHeatScheduledTubeReference a γ) (X j) (ρ j),
                amplitude V p ∈ V.tube ∧ l j ≤ aperture V p ∧
                min (lower (s.m j) false) (lower (s.m j) true) ≤ adm V p ∧
                Function.support (weight V.probe V.cutoff (amplitude V p)) ⊆ closedBall 0 (H j + X j) ∧
                xNorm 6 (dilatedEnergy (γ.val.1 / r j)⁻¹ (toEnergy units (datum V p)) -
                  referencePath a γ.val.2.1 γ.val.2.2) < ε (s.m j) γ.val.2.1) ∧
            (T.valid → ∀ z ∈ T.tube ∩ V.tube, V.localSymbol z = T.localSymbol z) := by
  obtain ⟨e, lower, hPositive, hInstall⟩ := regularHeatScheduledTube_install_activation_charts a
  let ε (n : ℕ) (i : Bool) := min (e n i) (W n i)
  have hε (n : ℕ) (i : Bool) : 0 < ε n i := lt_min (hPositive n i).1 (hW n i)
  refine ⟨ε, lower, fun n i => ⟨hε n i, min_le_right _ _, (hPositive n i).2⟩, ?_⟩
  intro s S X ρ d H l K hPaid hWidth hSlab hMargin hProbe
  obtain ⟨R₀, hR₀, hRows⟩ := regularHeatScheduledTube_paid_activation_admission_rows a S ε
    hε X ρ d H l K hPaid hWidth hMargin hProbe
  refine ⟨R₀, hR₀, ?_⟩
  filter_upwards [hRows, hSlab] with j hRows hSlab
  intro T Z
  obtain ⟨hH, hl, hOverlap, hProbe⟩ := hRows
  obtain ⟨V, hValid, hTube, hModes, hProject, hCount, hProbes, hEdge, hCut, hTaper, hDatum, hAdmit, hAgree⟩ :=
    hInstall T hH hl (fun γ => hSlab _ γ.property.2.1 _ _ γ.property.2.2)
      (fun γ z hz x hx hNear => (hOverlap γ z hz x hx hNear).trans_le (min_le_left _ _)) hProbe
  refine ⟨V, hValid, hTube, hModes, hProject, hCount, hProbes, hEdge, hCut, hTaper, hDatum, ?_, hAgree⟩
  intro γ p hp
  obtain ⟨hIn, hA, hM, hSupport⟩ := hAdmit γ p hp
  obtain ⟨x, hx, hNear⟩ := hp
  refine ⟨hIn, hA, hM, hSupport, ?_⟩
  unfold datum
  rw [hDatum]
  exact hOverlap γ _ (amplitude_valid V p) x hx hNear

end QG.Scalar.Fields
