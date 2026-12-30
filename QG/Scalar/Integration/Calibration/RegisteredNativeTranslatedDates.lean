import QG.Scalar.Integration.Calibration.RegisteredNativeTranslatedBias
import QG.Scalar.Integration.Calibration.RegisteredNativeAmplitudeComparison
import QG.Scalar.Geometry.Radial.Mesh.RadialFittedAmplitude

/-! The fixed-stage translated bias on the two actual registered paths. -/

noncomputable section
set_option autoImplicit false

open Filter Set MeasureTheory
open scoped Topology ContDiff NNReal

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Boson Witness QG.Approximation
open Canonical.BH Canonical.BH.FractionSymbol
open QG.Scalar.Geometry
open NativeAntiWickCoherent (MeshSpace label)
open Canonical.ClockMargins (referencePath)
open private nativeLength_pos from QG.Scalar.Integration.Calibration.RegisteredNativeAntiWick

section Registered

variable {c : Constants} {P : WeightedAxes} {m : ℕ → ℕ}
  {F : FactorFamily (elementaryBoundary c)} {p : CutPlan F.finalLaws P m}
  {o : OperatingData completedHilbert} {J : ℝ} {barrier : Barrier}
  (B : Canonical.BH.System (Fields.field F.finalLaws p o) (registeredFactors F p o) J barrier)

/-- The calibration record supplies one literal stage family with the
reference-path fit identity on both original activation slabs. -/
theorem registeredPair_referenceFitStages :
    ∃ S : ∀ j, Stage B.clock.s j, (∀ j ≥ B.clock.s.floor, (S j).valid) ∧
      ∀ᶠ R : ℝ in atTop, ∀ i t, t ∈ Icc 0 (2 * activation B.clock.s R / R) →
        ∀ j ≥ B.clock.s.floor, active R j →
        let z := native R j (referencePath B.pair i t)
        B.Y.path.symbols.fraction j z = (S j).fitted z := by
  obtain ⟨S, hValid, _, hCal⟩ := B.Y.fractionSymbol
  let v : Fin 0 → Amp := Fin.elim0
  have h := hCal 0 v (fun i => Fin.elim0 i)
  refine ⟨S, hValid, ?_⟩
  filter_upwards [h] with R hR i t ht j hj ha
  obtain ⟨η, hη, hGerm⟩ := hR (referencePath B.pair i t) ⟨i, t, ht, Or.inr rfl⟩ j hj ha
  have hZero := hGerm.self_of_nhds.2.1
  simpa [v] using hZero

/-- The two-reference amplitude rate follows from a direction-uniform
annular derivative rate on the same activation slabs. -/
theorem registeredPair_fittedPath_amplitudeRate
    (hDerivative : ∀ i (n : ℕ), ∀ᶠ R : ℝ in atTop,
      ∀ t ∈ Icc 0 (2 * activation B.clock.s R / R), ∀ v, ScalarModel.Annular v → ∃ d : ℝ,
        HasDerivAt (fun u => 2 * (pairAmp (toAmp units
          (B.Y.path.z i R u - referencePath B.pair i u)) v).im) d t ∧
        |d| ≤ (R ^ n)⁻¹ * normAmp v) (n : ℕ) :
    ∀ᶠ R : ℝ in atTop, ∀ i t, t ∈ Icc 0 (2 * activation B.clock.s R / R) →
      normAmp (toAmp units (B.Y.path.z i R t - referencePath B.pair i t)) ≤ (R ^ n)⁻¹ := by
  have h₀ := fittedPath_amplitude_rapid_of_annular_derivative B.Y.path false B.Y.active
    (hDerivative false) n
  have h₁ := fittedPath_amplitude_rapid_of_annular_derivative B.Y.path true B.Y.active
    (hDerivative true) n
  filter_upwards [h₀, h₁] with R h₀R h₁R i
  cases i
  · exact h₀R
  · exact h₁R

set_option maxHeartbeats 1400000 in
/-- On the tested dates the error is the count leakage, the two-leg
identification residual, and the translated finite heat bias. Passing to
the actual scheduled fitted column incurs the physical amplitude price.
The tested date sets may be the original compact subsets of the slabs. -/
theorem registeredPair_translatedBias_onFittedDates
    (K : Bool → Set ℝ) (S : ∀ j, Stage B.clock.s j)
    (b : ∀ j, MeshSpace (S j).modes → ℝ)
    (hb : ∀ j, ContDiff ℝ 2 (b j)) (hcb : ∀ j, HasCompactSupport (b j))
    (M : ℕ → ℕ → ℝ≥0) (hM : ∀ j i, i ≤ 2 → ∀ q, ‖iteratedFDeriv ℝ i (b j) q‖ ≤ M j i)
    (a : ∀ j, MeshSpace (S j).modes → ℝ)
    (ha : ∀ j, Continuous (a j)) (hca : ∀ j, HasCompactSupport (a j))
    (hSymbol : ∀ j, a j = NativeHeatCorrection.corrected (S j).modes (b j) (r j)⁻¹)
    (U : ℕ → Op (finalCut F p o).H)
    (hInstalled : ∀ j ≥ B.clock.s.floor,
      let T := B.clock.data.windows.counts.window (finalCut F p o).F.number j ((r j)^2)
      B.clock.data.windows.Z j = T * U j * T)
    (legError : ℝ → ℕ → Bool → ℝ → ℝ)
    (hDates : ∀ᶠ R : ℝ in atTop, ∀ i t, t ∈ K i → t ∈ Icc 0 (2 * activation B.clock.s R / R))
    (hMatch : ∀ᶠ R : ℝ in atTop, ∀ j ≥ B.clock.s.floor, active R j → ∀ i t, t ∈ K i →
      let z := native R j (referencePath B.pair i t)
      B.Y.path.symbols.fraction j z = (S j).fitted z ∧
      (∀ u : Space3, b j (label (S j).modes (DS.translate u z)) =
        (S j).localSymbol ((S j).project (DS.translate u z))) ∧
      |(ev (nativeVector (x := finalCut F p o) j z) (U j)).re -
        registeredNativeTranslatedMiddle (finalCut F p o) (S j) (a j) (ha j) (hca j) z| ≤
        legError R j i t)
    (hCount : ∀ᶠ R : ℝ in atTop, ∀ j ≥ B.clock.s.floor, active R j → ∀ i t, t ∈ K i →
      ∃ η > (0 : ℝ),
        let z := native R j (referencePath B.pair i t)
        rawMean (finalCut F p o).F.number (nativeVector (x := finalCut F p o) j z) ≤
          (r j)^2 * (B.clock.data.windows.counts.edge j - η) ∧
        B.clock.data.windows.counts.edge j ≤ r j * η^2)
    (n : ℕ)
    (hAmplitude : ∀ᶠ R : ℝ in atTop, ∀ i t, t ∈ Icc 0 (2 * activation B.clock.s R / R) →
      normAmp (toAmp units (B.Y.path.z i R t - referencePath B.pair i t)) ≤ (R ^ n)⁻¹) :
    ∀ᶠ R : ℝ in atTop, ∀ j ≥ B.clock.s.floor, active R j → ∀ i t, t ∈ K i →
      let z := native R j (referencePath B.pair i t)
      let zFit := native R j (B.Y.path.z i R t)
      let fraction := B.Y.path.symbols.fraction j z
      let cost := 2 * ‖U j‖ * Real.exp (-(R / 32)) + legError R j i t +
        ((r j)⁻¹ ^ 2 * nativeInputBiasCost (S j).modes (M j 2)) *
          ∫ u, nativeTranslatedProbeWeight (S j) z u
      |nativeRead B.clock j true z - fraction| ≤ cost ∧
      |nativeRead B.clock j true zFit - fraction| ≤
        2 * ‖B.clock.data.windows.Z j‖ * (R * (R ^ n)⁻¹) + cost := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), hMatch, hCount, hDates, hAmplitude,
    B.Y.path.follows false, B.Y.path.follows true] with
    R hR hMatchR hCountR hDatesR hAmpR h₀ h₁ j hj hActive i t ht
  intro z zFit fraction cost
  let x := finalCut F p o
  let y := referencePath B.pair i t
  let fitted := B.Y.path.z i R t
  have hy : Amplitude (toAmp units y) := ((B.pair.ref i).evolution.lift _).2.2.1
  have hz : Amplitude z := NativePlaneLocality.amplitude_native hR j hy
  have hzPhys : Amplitude (r j • dilate (length c (r j)) z) := by
    rw [DifferenceProof.real_smul_amp]
    exact amplitude_smul _ (dilate_valid (nativeLength_pos c j) hz)
  obtain ⟨hFraction, hTranslated, hLegs⟩ := hMatchR j hj hActive i t ht
  obtain ⟨η, hη, hMean, hMargin⟩ := hCountR j hj hActive i t ht
  have hCountBias := NativeCountCutoff.native_read_uncut_le_active B.clock j hActive hη hzPhys
    hMean hMargin (hInstalled j hj)
  have hMesh := registeredNative_translatedMiddle_bias x (S j) (b j) (hb j) (hcb j)
    (hM j) (a j) (ha j) (hca j) (hSymbol j) hz hTranslated
  have hReference : |nativeRead B.clock j true z - fraction| ≤ cost := by
    change |nativeRead B.clock j true z - B.Y.path.symbols.fraction j z| ≤ cost
    change B.Y.path.symbols.fraction j z = _ at hFraction
    rw [hFraction]
    exact (abs_sub_le _ (registeredNativeTranslatedMiddle x (S j) (a j) (ha j) (hca j) z) _).trans
      (add_le_add ((abs_sub_le _ (ev (nativeVector (x := x) j z) (U j)).re _).trans
        (add_le_add hCountBias hLegs)) hMesh)
  have hDate := hDatesR i t ht
  have hFollows : motion B.clock.s B.Y.path.symbols R (B.Y.path.z i R) t := by
    cases i
    · exact h₀ t hDate
    · exact h₁ t hDate
  have hfitted : Amplitude (toAmp units fitted) := hFollows.2.1
  have hTransfer := registeredNativeRead_amplitude_le B.clock hR j hfitted hy
  have hTransfer' : |nativeRead B.clock j true zFit - nativeRead B.clock j true z| ≤
      2 * ‖B.clock.data.windows.Z j‖ * (R * (R ^ n)⁻¹) :=
    hTransfer.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hAmpR i t hDate) hR.le) (by positivity))
  exact ⟨hReference, (abs_sub_le _ (nativeRead B.clock j true z) _).trans
    (add_le_add hTransfer' hReference)⟩

end Registered

end QG.Scalar.Integration
