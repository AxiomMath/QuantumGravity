import QG.Scalar.Integration.Calibration.RegisteredNativeAntiWick
import QG.Scalar.Geometry.CalibrationNative.NativeMeshInputSymbol
import QG.Scalar.Geometry.CalibrationNative.NativeHeatCorrection

/-! The input-mesh correction on the registered middle and its translated quartic integral. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology ContDiff NNReal InnerProductSpace

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Boson
open Canonical.BH Canonical.BH.FractionSymbol
open QG.Scalar.Geometry
open NativeAntiWickCoherent (MeshSpace label)
open NativeGaussianComparison (average)
open NativeGaussianMoments (gaussian)
open private vector_valid from QG.Scalar.Geometry.CalibrationNative.NativeAntiWickCoherent
open private nativeRadius_pos nativeLength_pos from QG.Scalar.Integration.Calibration.RegisteredNativeAntiWick
open private amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

def nativeInputBiasCost (P : DS.Modes) (M : ℝ≥0) : ℝ :=
  (M : ℝ) * P.d + (P.d : ℝ) / 2 * M

theorem nativeInputBiasCost_nonneg (P : DS.Modes) (M : ℝ≥0) :
    0 ≤ nativeInputBiasCost P M := by unfold nativeInputBiasCost; positivity

set_option maxHeartbeats 700000 in
/-- The finite-order estimate on the Gaussian diagonal of the actual registered middle.
Physical dilation keeps the coefficient space, Gaussian law, and heat trace because the
coefficient dimension is unchanged. -/
theorem registeredNative_correctedAverage_jets {c : Constants} (x : Realized c) (j : ℕ)
    (P : DS.Modes) (b : MeshSpace P → ℝ) {k : ℕ} (hb : ContDiff ℝ (k + 2 : ℕ) b)
    {M : ℕ → ℝ≥0} (hM : ∀ i ≤ k + 2, ∀ q, ‖iteratedFDeriv ℝ i b q‖ ≤ M i)
    (hCompact : HasCompactSupport b) :
    let a := average (gaussian P) (r j)⁻¹ (NativeHeatCorrection.corrected P b (r j)⁻¹)
    ContDiff ℝ k a ∧
      ∀ q, ‖iteratedFDeriv ℝ k (fun z => a z - b z) q‖ ≤
        (r j)⁻¹ ^ 2 * nativeInputBiasCost P (M (k + 2)) := by
  let Q := registeredAntiWickModes c j P
  let ε := (r j)⁻¹
  let a := NativeHeatCorrection.corrected P b ε
  have ha : Continuous a := (NativeHeatCorrection.corrected_contDiff P hb ε).continuous
  have hca : HasCompactSupport a := NativeHeatCorrection.corrected_compactSupport P hCompact ε
  let T := registeredNativeAntiWickMiddle x j P a ha hca
  let F := registeredAntiWickFock x.F
  have hT : DS.antiWick F Q (fun w => NativeHeatCorrection.corrected Q b ε (ε • label Q w)) T :=
    registeredNativeAntiWickMiddle_entries x j P a ha hca
  have hε : ε ≠ 0 := inv_ne_zero (nativeRadius_pos j).ne'
  have hBias := NativeHeatCorrection.coherent_bias Q F hε hT hb hM
  let D (q : MeshSpace Q) := (⟪F.D (Q.vector (ε⁻¹ • q)) F.o, T (F.D (Q.vector (ε⁻¹ • q)) F.o)⟫_ℂ).re
  have hEq : D = average (gaussian Q) ε (NativeHeatCorrection.corrected Q b ε) := by
    funext q
    change (⟪F.D (Q.vector (ε⁻¹ • q)) F.o, T (F.D (Q.vector (ε⁻¹ • q)) F.o)⟫_ℂ).re = _
    rw [NativeAntiWickBias.antiWick_coherent_average F Q hT (vector_valid Q _),
      NativeAntiWickCoherent.label_vector, smul_smul, mul_inv_cancel₀ hε, one_smul]
  change ContDiff ℝ k D ∧ ∀ q, ‖iteratedFDeriv ℝ k (fun z => D z - b z) q‖ ≤
    ε ^ 2 * nativeInputBiasCost P (M (k + 2)) at hBias
  rw [hEq] at hBias
  exact hBias

def nativeTranslatedProbeWeight {s : Schedule} {j : ℕ} (S : Stage s j) (z : Amp) (a : Space3) : ℝ :=
  probePower S.probe (DS.translate a z) ^ 2

/-- The uncut spatial diagonal uses the exact quartic weight of the two
translated legs and the actual registered middle on every translated column. -/
def registeredNativeTranslatedMiddle {c : Constants} (x : Realized c) {s : Schedule} {j : ℕ}
    (S : Stage s j) (a : MeshSpace S.modes → ℝ) (ha : Continuous a) (hca : HasCompactSupport a)
    (z : Amp) : ℝ :=
  ∫ u : Space3, nativeTranslatedProbeWeight S z u *
    (ev (nativeVector (x := x) j (DS.translate u z))
      (registeredNativeAntiWickMiddle x j S.modes a ha hca)).re

set_option maxHeartbeats 850000 in
/-- At a fixed stage the literal corrected middle and the translated local
symbol give the full fitted value within the quadratic bias times the
original integrated probe weight. All integrals use spatial Lebesgue measure. -/
theorem registeredNative_translatedMiddle_bias {c : Constants} (x : Realized c)
    {s : Schedule} {j : ℕ} (S : Stage s j) (b : MeshSpace S.modes → ℝ)
    (hb : ContDiff ℝ 2 b) (hcb : HasCompactSupport b)
    {M : ℕ → ℝ≥0} (hM : ∀ i ≤ 2, ∀ q, ‖iteratedFDeriv ℝ i b q‖ ≤ M i)
    (a : MeshSpace S.modes → ℝ) (ha : Continuous a) (hca : HasCompactSupport a)
    (hSymbol : a = NativeHeatCorrection.corrected S.modes b (r j)⁻¹)
    {z : Amp} (hz : Amplitude z)
    (hTranslated : ∀ u : Space3, b (label S.modes (DS.translate u z)) =
      S.localSymbol (S.project (DS.translate u z))) :
    |registeredNativeTranslatedMiddle x S a ha hca z - S.fitted z| ≤
      ((r j)⁻¹ ^ 2 * nativeInputBiasCost S.modes (M 2)) * ∫ u, nativeTranslatedProbeWeight S z u := by
  subst a
  let W := nativeTranslatedProbeWeight S z
  let q := fun u => label S.modes (DS.translate u z)
  let A := average (gaussian S.modes) (r j)⁻¹ (NativeHeatCorrection.corrected S.modes b (r j)⁻¹)
  let N := registeredNativeAntiWickMiddle x j S.modes
    (NativeHeatCorrection.corrected S.modes b (r j)⁻¹) ha hca
  let price := (r j)⁻¹ ^ 2 * nativeInputBiasCost S.modes (M 2)
  have hW : Integrable W := NativeProbeRegularity.integrable_native_probe_square S hz
  have hWpos (u : Space3) : 0 ≤ W u := sq_nonneg _
  have hq : Continuous q := by
    let g (u : Space3) : (Fin 0 → ℝ) × Space3 := (0, u)
    have hg : Continuous g := continuous_const.prodMk continuous_id
    have hh := (NativeMeshInputSymbol.affine_label_contDiff S hz
      (v := fun i : Fin 0 => Fin.elim0 i) (fun i => Fin.elim0 i) 0).continuous.comp hg
    convert hh using 1
    funext u
    simp [q, g]
  obtain ⟨hA, hPrice⟩ := registeredNative_correctedAverage_jets x j S.modes b
    (k := 0) (M := M) hb hM hcb
  have hBound (w : MeshSpace S.modes) : ‖A w - b w‖ ≤ price := by
    simpa only [norm_iteratedFDeriv_zero, zero_add] using hPrice w
  have hE (u : Space3) :
      (ev (nativeVector (x := x) j (DS.translate u z)) N).re = A (q u) := by
    apply registeredNativeAntiWickMiddle_diagonal
    rw [DifferenceProof.real_smul_amp]
    exact amplitude_smul _ (dilate_valid (nativeLength_pos c j) (amplitude_translated hz u))
  have hbBound (u : Space3) : ‖b (q u)‖ ≤ (M 0 : ℝ) := by
    simpa only [norm_iteratedFDeriv_zero] using hM 0 (by decide) (q u)
  have hG : Integrable (fun u => W u * b (q u)) := by
    refine (hW.mul_const (M 0 : ℝ)).mono'
      (hW.aestronglyMeasurable.mul (hb.continuous.comp hq).aestronglyMeasurable) (.of_forall fun u => ?_)
    rw [norm_mul, Real.norm_eq_abs (W u), abs_of_nonneg (hWpos u)]
    exact mul_le_mul_of_nonneg_left (hbBound u) (hWpos u)
  have hDiff : Integrable (fun u => W u * (A (q u) - b (q u))) := by
    refine (hW.mul_const price).mono'
      (hW.aestronglyMeasurable.mul ((hA.continuous.comp hq).sub (hb.continuous.comp hq)).aestronglyMeasurable)
      (.of_forall fun u => ?_)
    rw [norm_mul, Real.norm_eq_abs (W u), abs_of_nonneg (hWpos u)]
    exact mul_le_mul_of_nonneg_left (hBound (q u)) (hWpos u)
  have hWA : Integrable (fun u => W u * A (q u)) := by
    convert hDiff.add hG using 1
    funext u
    change W u * A (q u) = W u * (A (q u) - b (q u)) + W u * b (q u)
    ring
  have hRead : registeredNativeTranslatedMiddle x S
      (NativeHeatCorrection.corrected S.modes b (r j)⁻¹) ha hca z =
      ∫ u, W u * A (q u) := by
    exact integral_congr_ae (.of_forall fun u => congrArg (W u * ·) (hE u))
  have hFit : S.fitted z = ∫ u, W u * b (q u) := by
    exact integral_congr_ae (.of_forall fun u => congrArg (W u * ·) (hTranslated u).symm)
  rw [hRead, hFit, ← Real.norm_eq_abs]
  exact NativeAntiWickBias.weighted_middle_bias_le hW hWpos hWA hG (fun u => hBound (q u))

/-- The calibration supplies per-ray compact input symbols and all their finite prices. The
equality with the chosen operator's symbol and agreement on a common date family remain
distinct inputs to the registered comparison. -/
theorem registeredNative_exists_translatedInput {s : Schedule} {j : ℕ} (S : Stage s j)
    (hValid : S.valid) {R : ℝ} (hR : 0 < R) {y : Amp} (hy : Amplitude (toAmp units y))
    {n : ℕ} {v : Fin n → Amp} (hv : ∀ i, Annular (v i)) {d : ℝ} (hd : 0 < d) (k : ℕ)
    (hCompact : IsCompact (closure (NativeRatioExtension.activeCoefficients S (R := R) y v d)))
    (hChart : ∀ w ∈ closure (NativeRatioExtension.activeCoefficients S (R := R) y v d),
      ContDiffAt ℝ (k + 2 : ℕ) (NativeRadialRatio.ratio S) w)
    (hTube : ∀ w ∈ closure (NativeRatioExtension.activeCoefficients S (R := R) y v d),
      S.edge < probePower S.probe (NativeAperture.amplitude S w) →
        NativeAperture.amplitude S w ∈ S.tube) :
    ∃ b : MeshSpace S.modes → ℝ, ∃ M : ℕ → ℝ≥0, ContDiff ℝ (k + 2 : ℕ) b ∧
      HasCompactSupport b ∧
      (∀ i ≤ k + 2, ∀ q, ‖iteratedFDeriv ℝ i b q‖ ≤ M i) ∧
      ∀ p ∈ Metric.closedBall (0 : Fin n → ℝ) d, ∀ u : Space3,
        let z := DS.translate u (NativePlaneLocality.nativePlane R j y v p)
        b (label S.modes z) = S.localSymbol (S.project z) := by
  obtain ⟨b, hb, hcb, hM, hAgree⟩ :=
    NativeMeshInputSymbol.exists_native_inputSymbol S hValid hR hy hv hd (k + 2) hCompact hChart hTube
  let M (i : ℕ) : ℝ≥0 := if hi : i ≤ k + 2 then Classical.choose (hM i hi) else 0
  refine ⟨b, M, hb, hcb, fun i hi => ?_, hAgree⟩
  rw [show M i = Classical.choose (hM i hi) by simp only [M, dite_eq_left hi]]
  exact Classical.choose_spec (hM i hi)

end QG.Scalar.Integration
