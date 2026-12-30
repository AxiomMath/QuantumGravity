import QG.Scalar.Fields.Energy.Preparation.RegularFractionDepthPrices
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubePaidInstall

/-! Install the radial solve and compact fraction on the selected depth banks. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Canonical.BH.FractionSymbol
open QG.Canonical.BH (FittedPath native)
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Geometry NativeAntiWickCoherent NativeAperture NativeMeshInputSymbol
open NativeFractionFit (launchCentres nativePlane)
open QG.Scalar.Integration (ScheduleInputs)
open private referenceActivationCost_mono from QG.Scalar.Geometry.Radial.Mesh.RadialActivationCost

set_option maxHeartbeats 1400000

/-- Install the paid radial solve and compact fraction on the same selected
stages, allowing the probe bank, edge and cutoff to vary with the depth.
The original mesh and projection are preserved by the installation. -/
theorem regularFraction_install_depth_launch_germs {J : ℝ}
    (pair : QG.Canonical.BH.Pair J) :
    ∃ W : ℕ → ℝ, (∀ n, 0 ≤ W n) ∧
    ∀ {base : Schedule} {U : Stage base 0}
      (F : ∀ m, RegularHeatScheduledTubeDepthProbeBudget pair U m)
      {s : Schedule} (P : FittedPath s pair) (S : ∀ j, Stage s j),
    (∀ j, (F (s.m j)).stageMatches (S j)) →
    (∀ᶠ j in atTop, regularFraction_depthBankCost pair (F (s.m j)).template (s.m j) ≤
      min (r j ^ ScheduleInputs.exponent (s.m j)) (2 * s.band j)) →
    (∀ᶠ j in atTop, (S j).modes = (nativeRadialMeshSpeciesCoordinates s j).modes) →
    (∀ᶠ j in atTop, ReferenceActivationCost pair s 10 j
      (min (r j ^ ScheduleInputs.exponent (s.m j)) (2 * s.band j))) →
    (∀ᶠ j in atTop, W (s.m j) ≤ min (r j ^ ScheduleInputs.exponent (s.m j)) (2 * s.band j)) →
    (∀ᶠ j in atTop, ∀ z : Amp, Amplitude z →
      scalar ((S j).project z) = scalar (nativeRadialPhysicalProject s j z)) →
    (∀ i : Bool, ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      lpNorm (fun k => toAmp units (P.z i R t - referencePath pair i t) k sc) 2 volume ≤ R⁻¹) →
    (∀ i : Bool, ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      normAmp (toAmp units (P.z i R t)) ≤ normAmp (toAmp units (referencePath pair i t)) + 1) →
    (∀ᶠ j in atTop, ∀ R, active R j → ∀ i, ∀ t ∈ Icc 0 (2 * activation s R / R),
      (pair.ref i).evolution.launch 8 + t ∈ regularHeatScheduledTubeSlab pair (s.m j) i) →
    ∀ (d H l K : ℕ → ℝ), subpower atTop r H 0 → subpower atTop r (fun j => (l j)⁻¹) 0 →
    (∀ᶠ j in atTop, 0 < d j ∧ 0 < H j ∧ 0 < l j ∧ (d j)⁻¹ ≤ 2 * s.band j ∧ K j ≤ 2 * s.band j) →
    (∀ᶠ j in atTop, ∀ R, active R j → ∀ i : Bool, ∀ t ∈ Icc 0 (2 * activation s R / R),
      ∀ u : Amp, Amplitude u →
      let v := native R j (referencePath pair i t)
      let T := S j
      let D := lpNorm (fun k => u k sc - v k sc) 2 volume
      D < d j →
        Function.support (weight T.probe T.cutoff u) ⊆ closedBall (0 : Space3) (H j) ∧
        Integrable (weight T.probe T.cutoff u) ∧
        Integrable (fun y => weight T.probe T.cutoff u y • y) ∧
        l j ≤ normalization T.probe T.cutoff u ∧ ‖centre T.probe T.cutoff u‖ ≤ K j * D) →
    ∃ (T : ∀ j, Stage s j) (B : ∀ j, MeshSpace (T j).modes → ℝ) (D : ℕ → ℕ → ℝ≥0),
      (∀ j, (T j).modes = (S j).modes ∧ (T j).project = (S j).project ∧
        (T j).count = (S j).count ∧ HEq (T j).probe (S j).probe ∧
        (T j).edge = (S j).edge ∧ (T j).cutoff = (S j).cutoff ∧
        (T j).taper = (S j).taper ∧ (T j).radialData = (S j).radialData) ∧
      (∀ᶠ j in atTop, (T j).valid ∧ ((S j).valid →
        ∀ z ∈ (S j).tube ∩ (T j).tube, (T j).localSymbol z = (S j).localSymbol z)) ∧
      (∀ j, HasCompactSupport (B j)) ∧
      (∀ k, subpower atTop r (fun j => (D j k : ℝ)) 0) ∧
      (∀ k : ℕ, ∀ᶠ j in atTop, ContDiff ℝ k (B j) ∧
        ∀ i ≤ k, ∀ w, ‖iteratedFDeriv ℝ i (B j) w‖ ≤ D j i) ∧
      ∀ k (v : Fin k → Amp), (∀ i, Annular (v i)) →
        ∀ᶠ R in atTop, ∀ y ∈ launchCentres P R, ∀ j, active R j →
          ∃ b > (0 : ℝ), ∀ q ∈ closedBall (0 : Fin k → ℝ) b, ∀ u : Space3,
            let z := DS.translate u (nativePlane R j y v q)
            B j (label (T j).modes z) = (T j).localSymbol ((T j).project z) := by
  classical
  obtain ⟨ε, A, hAWidth, hA, hGerms⟩ := regularFraction_scheduled_launch_germs_of_stage_prices pair
  obtain ⟨η, lower, hη, hInstall⟩ :=
    regularHeatScheduledTube_paid_install pair ε (fun n i => (hAWidth n i).1)
  let W n := max (A n) (max (((η n false)⁻¹)^2) (((η n true)⁻¹)^2))
  have hW n : 0 ≤ W n := (hA n).trans (le_max_left _ _)
  refine ⟨W, hW, ?_⟩
  intro base U F s P S hBank hBankPaid hModes
    hCost hPaid hProj hMatch hNorm hSlab d H l K hH hL hMargin hProbeRows
  have hWidth : ∀ᶠ j in atTop, ∀ i, ((η (s.m j) i)⁻¹)^2 ≤ 2 * s.band j :=
    hPaid.mono fun j hj i => by
      apply le_trans _ (hj.trans (min_le_right _ _))
      apply (le_max_right _ _).trans'
      cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
  have hAPaid := hPaid.mono fun j hj => (show A (s.m j) ≤ W (s.m j) from le_max_left _ _).trans (hj.trans (min_le_left _ _))
  let ρ j := 1 / s.band j ^ (8 : ℕ)
  have hBand₀ j : 0 < s.band j := (s.slow s.band (by simp)).2.2 j
  have hBand : ∀ᶠ j in atTop, 2 ≤ s.band j :=
    (s.slow s.band (by simp)).1.eventually_ge_atTop 2
  have hMargin' : ∀ᶠ j in atTop, 2 ≤ s.band j ∧ 0 ≤ s.band j ∧
      0 < d j ∧ 0 < H j ∧ 0 < l j ∧ 0 < ρ j ∧ ρ j ≤ 1 / s.band j ^ (8 : ℕ) ∧
      (d j)⁻¹ ≤ 2 * s.band j ∧ K j ≤ 2 * s.band j := by
    filter_upwards [hMargin, hBand] with j hj h
    exact ⟨h, (hBand₀ j).le, hj.1, hj.2.1, hj.2.2.1,
      div_pos one_pos (pow_pos (hBand₀ j) _), le_rfl, hj.2.2.2.1, hj.2.2.2.2⟩
  obtain ⟨R₀, hR₀, hStages⟩ :=
    hInstall S s.band ρ d H l K
      (hCost.mono fun _ h => referenceActivationCost_mono h (min_le_right _ _)) hWidth hSlab hMargin' hProbeRows
  obtain ⟨first, hFirst⟩ := eventually_atTop.mp hStages
  let T j := if h : first ≤ j then (hFirst j h).choose else S j
  have hLate (j : ℕ) (hj : first ≤ j) : T j = (hFirst j hj).choose := dite_eq_left hj
  have hId j : (T j).modes = (S j).modes ∧ (T j).project = (S j).project ∧
      (T j).count = (S j).count ∧ HEq (T j).probe (S j).probe ∧
      (T j).edge = (S j).edge ∧ (T j).cutoff = (S j).cutoff ∧
      (T j).taper = (S j).taper ∧ (T j).radialData = (S j).radialData := by
    by_cases hj : first ≤ j
    · rw [hLate j hj]
      obtain ⟨_, _, hm, hP, hC, hPr, hE, hCut, hT, hR, _, _⟩ := (hFirst j hj).choose_spec
      exact ⟨hm, hP, hC, hPr, hE, hCut, hT, hR⟩
    · rw [show T j = S j from dite_eq_right hj]
      exact ⟨rfl, rfl, rfl, HEq.rfl, rfl, rfl, rfl, rfl⟩
  have hTAdmit : ∀ᶠ j in atTop, (T j).valid ∧
      ∀ γ : regularHeatScheduledTubeActivationIndex s R₀ j,
        (pair.ref γ.val.2.1).evolution.launch 8 + γ.val.2.2 ∈
          regularHeatScheduledTubeSlab pair (s.m j) γ.val.2.1 ∧
        ∀ q ∈ NativeCoefficientPlacedCover.placedCoefficients (T j)
          (regularHeatScheduledTubeReference pair γ) (s.band j) (ρ j),
          amplitude (T j) q ∈ (T j).tube ∧ l j ≤ aperture (T j) q ∧
          Function.support (weight (T j).probe (T j).cutoff (amplitude (T j) q)) ⊆
            closedBall (0 : Space3) (H j + s.band j) ∧
          xNorm 6 (dilatedEnergy (γ.val.1 / r j)⁻¹
            (toEnergy units (NativeRadialRatio.datum (T j) q)) -
              referencePath pair γ.val.2.1 γ.val.2.2) < ε (s.m j) γ.val.2.1 := by
    filter_upwards [eventually_ge_atTop first, hSlab] with j hj hSlab
    rw [hLate j hj]
    obtain ⟨hValid, _, _, _, _, _, _, _, _, _, hChart, _⟩ := (hFirst j hj).choose_spec
    refine ⟨hValid, fun γ => ⟨hSlab _ γ.property.2.1 _ _ γ.property.2.2, ?_⟩⟩
    intro q hq
    obtain ⟨hTube, hFloor, _, hSupport, hOverlap⟩ := hChart γ q hq
    exact ⟨hTube, hFloor, hSupport, hOverlap.trans_le ((hη _ _).2.1)⟩
  have hBankT j : (F (s.m j)).stageMatches (T j) :=
    ⟨(hId j).2.2.1.trans (hBank j).1, (hId j).2.2.2.1.trans (hBank j).2.1,
      (hId j).2.2.2.2.1.trans (hBank j).2.2.1,
      (hId j).2.2.2.2.2.1.trans (hBank j).2.2.2⟩
  have hProjT : ∀ᶠ j in atTop, ∀ z : Amp, Amplitude z →
      scalar ((T j).project z) = scalar (nativeRadialPhysicalProject s j z) :=
    hProj.mono fun j h z hz => by rw [(hId j).2.1]; exact h z hz
  obtain ⟨hEdge, hProbeCost, hProbeNorm, hTail, C, hC, hCS, hCut, hMult⟩ :=
    regularFraction_paid_depthBank_prices pair P F T hBankT hBankPaid
      (hCost.mono fun _ h => referenceActivationCost_mono h (min_le_right _ _)) hProjT hMatch
  obtain ⟨B, D, _, hSupport, _, hD, hJets, hGerm⟩ :=
    hGerms P T hEdge hProbeCost hProbeNorm hTail C hC hCS hCut hMult
      (hModes.mono fun j h => (hId j).1.trans h) hCost hAPaid
      hProjT hMatch hNorm H l (hMargin.mono fun j h => ⟨h.2.1.le, h.2.2.1⟩) hH hL hTAdmit
  refine ⟨T, B, D, hId, ?_, hSupport, hD, hJets, hGerm⟩
  filter_upwards [eventually_ge_atTop first] with j hj
  rw [hLate j hj]
  obtain ⟨hV, _, _, _, _, _, _, _, _, _, _, hAgree⟩ := (hFirst j hj).choose_spec
  exact ⟨hV, hAgree⟩

end QG.Scalar.Fields
