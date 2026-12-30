import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeMeshRead
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRegistered
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeWidth

/-! Use the paid chart widths at the literal registered scalar read. -/

noncomputable section

open MeasureTheory Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Geometry NativeAntiWickCoherent NativeAperture NativeCoefficientPlacedCover
  NativeMeshInputSymbol NativeRadialRatio
open QG.Scalar.Integration
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification

/-- The supplied selected widths are used at their actual activation
dates. A derivative budget on each placed open coefficient chart pays
the closed collar for the registered read. The physical rows and
literal local symbol are those of the supplied stage. -/
theorem regularHeatScheduledTube_registeredStage_of_paid_charts {c : Constants} {x : Realized c}
    {F : Sectors x.H} {s : Schedule} {j : ℕ} {J : ℝ} {a : QG.Canonical.BH.Pair J}
    (P : FittedPath s a) (S : Stage s j) (hValid : S.valid) (W : ScheduledHeatRows x F S)
    {R₀ H ρ σ : ℝ} (hR₀ : 0 < R₀) (hρ : 0 < ρ) (hσ : 0 < σ)
    (ε : Bool → ℝ) (M D : ℕ → ℝ) (hM₀ : ∀ n, 0 ≤ M n) (hD₀ : ∀ n, 0 ≤ D n)
    (hSlab : ∀ (γ : regularHeatScheduledTubeActivationIndex s R₀ j),
      (a.ref γ.val.2.1).evolution.launch 8 + γ.val.2.2 ∈
        regularHeatScheduledTubeSlab a (s.m j) γ.val.2.1)
    (hSelected : ∀ i (t : regularHeatScheduledTubeSlab a (s.m j) i) {L : ℝ}, 0 < L →
      ∀ {I : Set (Coeff S)}, IsOpen I →
        (∀ q ∈ I, amplitude S q ∈ S.tube ∧
          xNorm 6 (dilatedEnergy L⁻¹ (toEnergy units (datum S q)) - (a.ref i).evolution.y t) < ε i) →
        ∀ q ∈ I, ContDiffAt ℝ 4 (ratio S) q)
    (hAmp : ∀ (γ : regularHeatScheduledTubeActivationIndex s R₀ j) (f : Bool),
      Amplitude (toAmp units (regularHeatScheduledPath (referencePath a) P.z f
        γ.val.2.1 γ.val.1 γ.val.2.2)))
    (hMismatch : ∀ (γ : regularHeatScheduledTubeActivationIndex s R₀ j) (f : Bool),
      let z := native γ.val.1 j (regularHeatScheduledPath (referencePath a) P.z f
        γ.val.2.1 γ.val.1 γ.val.2.2)
      lpNorm (fun p => z p sc - regularHeatScheduledTubeReference a γ p sc) 2 volume < ρ / 4)
    (hBall : ∀ (γ : regularHeatScheduledTubeActivationIndex s R₀ j) (f : Bool) (y : Space3),
      let z := native γ.val.1 j (regularHeatScheduledPath (referencePath a) P.z f
        γ.val.2.1 γ.val.1 γ.val.2.2)
      S.edge < probePower S.probe (S.project (DS.translate y z)) → y ∈ closedBall 0 H)
    (hMesh : ∀ (γ : regularHeatScheduledTubeActivationIndex s R₀ j) (y : Space3), y ∈ closedBall 0 H →
      let w := DS.translate y (regularHeatScheduledTubeReference a γ)
      lpNorm (fun p => S.project w p sc - w p sc) 2 volume ≤ ρ / 4)
    (hChart : ∀ (γ : regularHeatScheduledTubeActivationIndex s R₀ j),
      ∀ p ∈ placedCoefficients S (regularHeatScheduledTubeReference a γ) H ρ,
        amplitude S p ∈ S.tube ∧
        (xNorm 6 (dilatedEnergy (γ.val.1 / r j)⁻¹ (toEnergy units (datum S p)) -
          referencePath a γ.val.2.1 γ.val.2.2) < ε γ.val.2.1) ∧
        ∀ n ≤ 4, ‖iteratedFDeriv ℝ n (ratio S) p‖ ≤ D n)
    (hMultiplier : ∀ n ≤ 4, ∀ p : Coeff S, ‖iteratedFDeriv ℝ n (regularHeatNativeMultiplier S) p‖ ≤ M n) :
    let U := closure (regularHeatScheduledTubeRaw P S R₀)
    let b := ρ / (16 * ((S.modes.d : ℝ) + 1))
    IsCompact U →
    ∃ Z : RegisteredPreparedHeatStage x F S,
      (Z.fourth : ℝ) = regularHeatNativeDerivativePrice S b σ M D 4 ∧
      Z.wide = W.wide ∧ Z.taper = W.taper ∧ Z.rows = W.rows ∧
      ∀ v ∈ U, Z.symbol v = S.localSymbol (amplitude S (projectCoefficients S v)) := by
  intro U b hU
  have hCover := (regularHeatScheduledTube_activation_cover P S hR₀ hρ hAmp hMismatch hBall hMesh
    (fun γ p => (xNorm 6 (dilatedEnergy (γ.val.1 / r j)⁻¹ (toEnergy units (datum S p)) -
      referencePath a γ.val.2.1 γ.val.2.2) < ε γ.val.2.1) ∧
        ∀ n ≤ 4, ‖iteratedFDeriv ℝ n (ratio S) p‖ ≤ D n) hChart).2
  refine regularHeatScheduledTube_registeredStage P S hValid W hρ hσ M D hM₀ hD₀ hU ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨_, _, _, hpI, h⟩ := hCover p hp
    exact (h p hpI).1
  · intro p hp
    obtain ⟨γ, I, hI, hpI, h⟩ := hCover p (thickening_subset_cthickening _ _ hp)
    have hL : 0 < γ.val.1 / r j :=
      (by norm_num : (0 : ℝ) < 1 / 4).trans_le (active_ratio _ _ γ.property.2.1).1
    exact (hSelected γ.val.2.1 ⟨_, hSlab γ⟩ hL hI
      (fun q hq => ⟨(h q hq).1, (h q hq).2.1⟩) p hpI).contDiffWithinAt
  · exact fun n hn p _ => hMultiplier n hn p
  · intro n hn p hp
    obtain ⟨_, _, _, hpI, h⟩ := hCover p hp
    exact (h p hpI).2.2 n hn

/-- The supplied selected widths are used at their actual activation
dates. A derivative budget on each placed open coefficient chart pays
the closed collar for the registered read. The physical rows and
literal local symbol are those of the supplied stage. -/
theorem regularHeatScheduledTube_registeredStage_of_paid_mesh_charts {c : Constants} {x : Realized c}
    {F : Sectors x.H} {s : Schedule} {j : ℕ} {J : ℝ} {a : QG.Canonical.BH.Pair J}
    (P : FittedPath s a) (S : Stage s j) (hValid : S.valid) (W : ScheduledHeatRows x F S)
    {R₀ H ρ σ : ℝ} (hR₀ : 0 < R₀) (hρ : 0 < ρ) (hσ : 0 < σ)
    (ε : Bool → ℝ) (M D : ℕ → ℝ) (hM₀ : ∀ n, 0 ≤ M n) (hD₀ : ∀ n, 0 ≤ D n)
    (hSlab : ∀ (γ : regularHeatScheduledTubeActivationIndex s R₀ j),
      (a.ref γ.val.2.1).evolution.launch 8 + γ.val.2.2 ∈
        regularHeatScheduledTubeSlab a (s.m j) γ.val.2.1)
    (hSelected : ∀ i (t : regularHeatScheduledTubeSlab a (s.m j) i) {L : ℝ}, 0 < L →
      ∀ {I : Set (Coeff S)}, IsOpen I →
        (∀ q ∈ I, amplitude S q ∈ S.tube ∧
          xNorm 6 (dilatedEnergy L⁻¹ (toEnergy units (datum S q)) - (a.ref i).evolution.y t) < ε i) →
        ∀ q ∈ I, ContDiffAt ℝ 4 (ratio S) q)
    (hAmp : ∀ (γ : regularHeatScheduledTubeActivationIndex s R₀ j) (f : Bool),
      Amplitude (toAmp units (regularHeatScheduledPath (referencePath a) P.z f
        γ.val.2.1 γ.val.1 γ.val.2.2)))
    (hMismatch : ∀ (γ : regularHeatScheduledTubeActivationIndex s R₀ j) (f : Bool),
      let z := native γ.val.1 j (regularHeatScheduledPath (referencePath a) P.z f
        γ.val.2.1 γ.val.1 γ.val.2.2)
      lpNorm (fun p => z p sc - regularHeatScheduledTubeReference a γ p sc) 2 volume < ρ / 4)
    (hBall : ∀ (γ : regularHeatScheduledTubeActivationIndex s R₀ j) (f : Bool) (y : Space3),
      let z := native γ.val.1 j (regularHeatScheduledPath (referencePath a) P.z f
        γ.val.2.1 γ.val.1 γ.val.2.2)
      S.edge < probePower S.probe (S.project (DS.translate y z)) → y ∈ closedBall 0 H)
    (hMesh : ∀ (γ : regularHeatScheduledTubeActivationIndex s R₀ j) (y : Space3), y ∈ closedBall 0 H →
      let w := DS.translate y (regularHeatScheduledTubeReference a γ)
      lpNorm (fun p => S.project w p sc - w p sc) 2 volume ≤ ρ / 4)
    (hChart : ∀ (γ : regularHeatScheduledTubeActivationIndex s R₀ j),
      ∀ p ∈ placedCoefficients S (regularHeatScheduledTubeReference a γ) H ρ,
        amplitude S p ∈ S.tube ∧
        (xNorm 6 (dilatedEnergy (γ.val.1 / r j)⁻¹ (toEnergy units (datum S p)) -
          referencePath a γ.val.2.1 γ.val.2.2) < ε γ.val.2.1) ∧
        ∀ n ≤ 4, ‖iteratedFDeriv ℝ n (ratio S) p‖ ≤ D n)
    (hMultiplier : ∀ n ≤ 4, ∀ p : Coeff S, ‖iteratedFDeriv ℝ n (regularHeatNativeMultiplier S) p‖ ≤ M n) :
    let U := closure (regularHeatScheduledTubeRaw P S R₀)
    let b := ρ / (16 * ((S.modes.d : ℝ) + 1))
    IsCompact U →
    ∃ Z : RegisteredPreparedHeatStage x F S,
      (Z.fourth : ℝ) = regularHeatScheduled_profilePrice S
        (regularHeatScheduled_meshCutoffPrice S.modes.d b)
        (regularHeatScheduled_meshCutoffPrice S.modes.d σ) M D 4 ∧
      Z.wide = W.wide ∧ Z.taper = W.taper ∧ Z.rows = W.rows ∧
      ∀ v ∈ U, Z.symbol v = S.localSymbol (amplitude S (projectCoefficients S v)) := by
  intro U b hU
  have hCover := (regularHeatScheduledTube_activation_cover P S hR₀ hρ hAmp hMismatch hBall hMesh
    (fun γ p => (xNorm 6 (dilatedEnergy (γ.val.1 / r j)⁻¹ (toEnergy units (datum S p)) -
      referencePath a γ.val.2.1 γ.val.2.2) < ε γ.val.2.1) ∧
        ∀ n ≤ 4, ‖iteratedFDeriv ℝ n (ratio S) p‖ ≤ D n) hChart).2
  refine regularHeatScheduledTube_registeredStage_of_mesh_cutoffs P S hValid W hρ hσ M D hM₀ hD₀ hU ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨_, _, _, hpI, h⟩ := hCover p hp
    exact (h p hpI).1
  · intro p hp
    obtain ⟨γ, I, hI, hpI, h⟩ := hCover p (thickening_subset_cthickening _ _ hp)
    have hL : 0 < γ.val.1 / r j :=
      (by norm_num : (0 : ℝ) < 1 / 4).trans_le (active_ratio _ _ γ.property.2.1).1
    exact (hSelected γ.val.2.1 ⟨_, hSlab γ⟩ hL hI
      (fun q hq => ⟨(h q hq).1, (h q hq).2.1⟩) p hpI).contDiffWithinAt
  · exact fun n hn p _ => hMultiplier n hn p
  · intro n hn p hp
    obtain ⟨_, _, _, hpI, h⟩ := hCover p hp
    exact (h p hpI).2.2 n hn

end QG.Scalar.Fields
