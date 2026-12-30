import QG.Scalar.Geometry.CalibrationNative.NativeFractionFitRegularity
import QG.Scalar.Geometry.CalibrationNative.NativeFractionWeightedSurvivor
import QG.Scalar.Geometry.CalibrationNative.NativeFractionSmoothSandwich

/-! Comparison of the original translated fraction integral with its physical coherent middle. -/

noncomputable section
open Filter Set MeasureTheory Metric
open scoped Topology ContDiff NNReal

namespace QG.Scalar.Geometry.NativePhysicalFractionFit

open ScalarModel ScalarModel.BH Boson Recognition QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open NativeAntiWickCoherent NativeHeatCorrection NativePhysicalHeatMiddle NativeTranslatedHeatBias
open NativePlaneLocality NativeProbeRegularity NativeFractionFitRegularity NativeMeshInputSymbol
open NativeCountPair NativeFractionPairOperator NativeFractionSurvivorJets
open QG.Scalar.Fields NativeTranslatedPairFit
open private integrable_weighted_diagonal from QG.Scalar.Geometry.CalibrationNative.NativeFractionDiagonalDifference
set_option maxHeartbeats 1200000

private theorem measurable_weighted_label {s : Schedule} {j n : ℕ}
    (D : Stage s j) {w : Amp} (hw : Amplitude w) {v : Fin n → Amp}
    (hv : ∀ i, Amplitude (v i)) {B : MeshSpace D.modes → ℝ} (hB : Continuous B)
    (p : Fin n → ℝ) :
    AEStronglyMeasurable (fun a : Space3 =>
      B (label D.modes (DS.translate a (w + ∑ i, p i • v i)))) volume := by
  have hA : Continuous (fun a : Space3 => (p,a)) := continuous_const.prodMk continuous_id
  let L (b : (Fin n → ℝ) × Space3) :=
    label D.modes (DS.translate b.2 (w + ∑ i, b.1 i • v i))
  have hL : Continuous L := (affine_label_contDiff D hw hv 0).continuous
  exact ((hB.comp hL).comp hA).aestronglyMeasurable

/-- At a fixed active stage the uncapped diagonal and the literal fit have
smooth original native germs and the explicit quadratic Gaussian comparison. -/
theorem physical_gaussian_fit {c : Constants} (x : Realized c)
    {s : Schedule} {j n k : ℕ} (D : Stage s j) {R : ℝ} (hR : 0 < R)
    {y : Amp} {v : Fin n → Amp} (hy : Amplitude (toAmp units y)) (hv : ∀ i, Annular (v i))
    {B : MeshSpace D.modes → ℝ} {M : ℕ → ℝ≥0} {T : Op x.H}
    (hB : ContDiff ℝ (k + 2 : ℕ) B)
    (hM : ∀ i ≤ k + 2, ∀ z, ‖iteratedFDeriv ℝ i B z‖ ≤ M i)
    {d : ℝ} (hd : 0 < d)
    (hAgree : ∀ p ∈ closedBall (0 : Fin n → ℝ) d, ∀ a : Space3,
      B (label D.modes (DS.translate a (nativePlane R j y v p))) =
        D.localSymbol (D.project (DS.translate a (nativePlane R j y v p))))
    {hL : 0 < length c (r j)}
    (hT : let P := physicalModes D.modes hL
      DS.antiWick ((NativeAntiWickOperator.sectors x.F).fock 1) P
        (fun w => corrected D.modes B (r j)⁻¹ ((r j)⁻¹ • label P w)) T) :
    let z := nativePlane R j y v
    let F := fun p => D.fitted (z p)
    let S := NativeAntiWickOperator.sectors x.F
    let U := spatialTranslation S c.hbar
    let Q := fun p => ∫ a : Space3, probePower D.probe (DS.translate a (z p)) ^ 2 *
      (ev (U (length c (r j) • a) (nativeVector (x := x) j (z p))) T).re
    ContDiffAt ℝ k Q 0 ∧ ContDiffAt ℝ k F 0 ∧
      ∃ W : Space3 → ℝ, Integrable W ∧ ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧ ∃ L ≥ (0 : ℝ),
        let J (i : ℕ) := L ^ i *
          ((r j)⁻¹ ^ 2 * ((M (i + 2) : ℝ) * D.modes.d + (D.modes.d : ℝ) / 2 * M (i + 2)))
        ‖iteratedFDeriv ℝ k (Q - F) 0‖ ≤
          (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (C i * J (k - i))) * ∫ a, W a := by
  let z := nativePlane R j y v
  let F := fun p => D.fitted (z p)
  let S := NativeAntiWickOperator.sectors x.F
  let U := spatialTranslation S c.hbar
  let Q := fun p => ∫ a : Space3, probePower D.probe (DS.translate a (z p)) ^ 2 *
    (ev (U (length c (r j) • a) (nativeVector (x := x) j (z p))) T).re
  let e := (r j)⁻¹
  let G := diagonal D.modes B e
  let w := native R j y
  let b := fun i : Fin n => native R j (toEnergy units (v i))
  let Q' := fun p => ∫ a : Space3, probePower D.probe (DS.translate a (z p)) ^ 2 *
    G (label D.modes (DS.translate a (z p)))
  let F' := fun p => ∫ a : Space3, probePower D.probe (DS.translate a (z p)) ^ 2 *
    B (label D.modes (DS.translate a (z p)))
  have hw := amplitude_native hR j hy
  have hb (i : Fin n) := amplitude_native_direction hR j (hv i).1
  have hz : z = fun p => w + ∑ i, p i • b i := funext (nativePlane_eq_affine R j y v)
  have hAmp (p : Fin n → ℝ) := nativePlane_amplitude hR j hy (fun i => (hv i).1) p
  have hr : 0 < r j := by unfold r; positivity
  have hQeq : Q = Q' := by
    funext p
    apply integral_congr_ae
    exact .of_forall fun a => congrArg (_ * ·)
      (physical_uncut_diagonal x.F c.quantum D.modes hL hr.ne' hT (hAmp p) a)
  have hFeq : F =ᶠ[𝓝 0] F' := by
    filter_upwards [closedBall_mem_nhds (0 : Fin n → ℝ) hd] with p hp
    apply integral_congr_ae
    exact .of_forall fun a => congrArg (_ * ·) (hAgree p hp a).symm
  have hB' : ContDiff ℝ k B := hB.of_le (by exact_mod_cast (Nat.le_add_right k 2))
  have hG := (diagonal_bias D.modes hB hM e).1
  let N (i : ℕ) := e ^ 2 * ((M (i + 2) : ℝ) * D.modes.d + (D.modes.d : ℝ) / 2 * M (i + 2))
  have hGprice (i : ℕ) (hi : i ≤ k) (u : MeshSpace D.modes) :
      ‖iteratedFDeriv ℝ i G u‖ ≤ N i + M i := by
    have hi' := Nat.add_le_add_right hi 2
    have hBias := (diagonal_bias D.modes (hB.of_le (by exact_mod_cast hi'))
      (fun m hm => hM m (hm.trans hi')) e).2 u
    have hDf := iteratedFDeriv_sub_apply (hG.contDiffAt.of_le (by exact_mod_cast hi))
      (hB'.contDiffAt.of_le (by exact_mod_cast hi)) (x := u)
    change ‖iteratedFDeriv ℝ i G u‖ ≤ _
    rw [← sub_add_cancel (iteratedFDeriv ℝ i G u) (iteratedFDeriv ℝ i B u), ← hDf]
    exact (norm_add_le _ _).trans (add_le_add hBias (hM i (by omega) u))
  have hQ' : ContDiffAt ℝ k Q' 0 := by
    change ContDiffAt ℝ k (fun p => ∫ a : Space3, probePower D.probe (DS.translate a (z p)) ^ 2 *
      G (label D.modes (DS.translate a (z p)))) 0
    rw [hz]
    exact (weighted_label_contDiffOn D hw hb k hG hGprice).contDiffAt (ball_mem_nhds _ zero_lt_one)
  have hF' : ContDiffAt ℝ k F' 0 := by
    change ContDiffAt ℝ k (fun p => ∫ a : Space3, probePower D.probe (DS.translate a (z p)) ^ 2 *
      B (label D.modes (DS.translate a (z p)))) 0
    rw [hz]
    exact (weighted_label_contDiffOn D hw hb k hB' (fun i hi => hM i (by omega))).contDiffAt
      (ball_mem_nhds _ zero_lt_one)
  change ContDiffAt ℝ k Q 0 ∧ ContDiffAt ℝ k F 0 ∧ _
  refine ⟨hQeq.symm ▸ hQ', hF'.congr_of_eventuallyEq hFeq, ?_⟩
  have hIntegral : Q - F =ᶠ[𝓝 0] (fun p => ∫ a : Space3,
      let u := DS.translate a (w + ∑ l, p l • b l)
      probePower D.probe u ^ 2 * (G (label D.modes u) - B (label D.modes u))) := by
    filter_upwards [hFeq] with p hp
    let W := fun a : Space3 => probePower D.probe (DS.translate a (z p)) ^ 2
    have hWi := integrable_native_probe_square D (hAmp p)
    have hQi := integrable_weighted_diagonal U (spatialTranslation_cont S c.hbar) 1 T
      (nativeVector (x := x) j (z p)) (length c (r j)) hWi
    have hBi : Integrable (fun a : Space3 => W a * B (label D.modes (DS.translate a (z p)))) := by
      refine (hWi.norm.mul_const (M 0 : ℝ)).mono' (hWi.aestronglyMeasurable.mul ?_) ?_
      · change AEStronglyMeasurable (fun a : Space3 =>
          B (label D.modes (DS.translate a (z p)))) volume
        rw [hz]
        exact measurable_weighted_label D hw hb hB'.continuous p
      · exact .of_forall fun a => by
          rw [norm_mul]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          simpa only [norm_iteratedFDeriv_zero] using hM 0 (Nat.zero_le _) (label D.modes (DS.translate a (z p)))
    change Q p - F p = _
    rw [hp, ← integral_sub (by simpa only [one_apply_eq_self] using hQi) hBi]
    apply integral_congr_ae
    exact .of_forall fun a => by
      have hDiag : (ev (U (length c (r j) • a) (nativeVector (x := x) j (z p))) T).re =
          G (label D.modes (DS.translate a (z p))) :=
        physical_uncut_diagonal x.F c.quantum D.modes hL hr.ne' hT (hAmp p) a
      change W a * (ev (U (length c (r j) • a) (nativeVector (x := x) j (z p))) T).re -
        W a * B (label D.modes (DS.translate a (z p))) = _
      rw [hDiag, ← mul_sub]
      simp only [W, congrFun hz p]
  obtain ⟨W, hW, C, hC, L, hL', hPrice⟩ := weighted_gaussian_bias D hw hb
  exact ⟨W, hW, C, hC, L, hL', hPrice k hB hM hIntegral⟩

end QG.Scalar.Geometry.NativePhysicalFractionFit
