import QG.Scalar.Geometry.CalibrationNative.NativeHeatCorrection
import QG.Scalar.Geometry.CalibrationNative.NativeMeshInputSymbol

/-! The exact finite-mesh Gaussian bias after the two native probe legs. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology ContDiff NNReal

namespace QG.Scalar.Geometry.NativeTranslatedHeatBias

open ScalarModel ScalarModel.BH QG.Boson NativeAntiWickCoherent NativeHeatCorrection NativeMeshInputSymbol
open QG.Canonical.BH.FractionSymbol NativeProbeRegularity
open private pair_translate_affine from QG.Scalar.Geometry.CalibrationNative.NativeProbeRegularity
open private gaussian_integrable_sq from QG.Scalar.Geometry.CalibrationNative.NativeGaussianMoments

variable {s : Schedule} {j : ℕ}

/-- At each translation the native label is affine in the finite plane.
All its linear parts have a common bound over the whole translation space. -/
theorem affine_label_uniform_linear (S : Stage s j) {w : Amp} (hw : Amplitude w)
    {n : ℕ} {v : Fin n → Amp} (hv : ∀ i, Amplitude (v i)) :
    ∃ C ≥ (0 : ℝ), ∀ a : Space3, ∃ L : (Fin n → ℝ) →L[ℝ] MeshSpace S.modes,
      ‖L‖ ≤ C ∧ ∀ p : Fin n → ℝ,
        label S.modes (DS.translate a (w + ∑ i, p i • v i)) =
          label S.modes (DS.translate a w) + L p := by
  let J (a : Space3) : (Fin n → ℝ) →L[ℝ] MeshSpace S.modes :=
    ∑ i, (ContinuousLinearMap.proj (R := ℝ) i).smulRight (label S.modes (DS.translate a (v i)))
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin S.modes.d => ℂ)
  have hJval (a : Space3) (p : Fin n → ℝ) (l : Fin S.modes.d) :
      (J a p) l = ∑ i, p i • pairAmp (S.modes.b l) (DS.translate a (v i)) := by
    change e (J a p) l = _
    simp only [J, sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
    rfl
  have hEq {u : Amp} (hu : Amplitude u) (a : Space3) (p : Fin n → ℝ) :
      label S.modes (DS.translate a (u + ∑ i, p i • v i)) =
        label S.modes (DS.translate a u) + J a p := by
    ext l
    rw [PiLp.add_apply, hJval]
    exact pair_translate_affine (S.modes.valid l) hu hv p a
  have hJ (a : Space3) (p : Fin n → ℝ) :
      label S.modes (DS.translate a (0 + ∑ i, p i • v i)) = J a p := by
    rw [hEq zero_amplitude]
    have h0 : label S.modes (DS.translate a 0) = 0 := by
      ext i
      simp [label, DS.translate, pairAmp]
    rw [h0, zero_add]
  obtain ⟨K, hK, hLabel⟩ := affine_label_compact S zero_amplitude hv zero_le_one
  obtain ⟨C, hC⟩ := (hK.image continuous_norm).bddAbove
  refine ⟨max C 0, le_max_right _ _, fun a => ⟨J a, ?_, hEq hw a⟩⟩
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (le_max_right _ _)
  intro p hp
  have h := hLabel p (mem_closedBall_zero_iff.mpr hp.le) a
  rw [hJ] at h
  exact (hC ⟨J a p, h, rfl⟩).trans (le_max_left _ _)

/-- Gaussian convolution on the unprojected coefficient labels, in the exact
measure of the Fock middle. -/
def diagonal (P : DS.Modes) (B : MeshSpace P → ℝ) (ε : ℝ) : MeshSpace P → ℝ :=
  NativeGaussianComparison.average (NativeGaussianMoments.gaussian P) ε (corrected P B ε)

theorem diagonal_bias (P : DS.Modes) {B : MeshSpace P → ℝ} {k : ℕ} {M : ℕ → ℝ≥0}
    (hB : ContDiff ℝ (k + 2 : ℕ) B)
    (hM : ∀ i ≤ k + 2, ∀ z, ‖iteratedFDeriv ℝ i B z‖ ≤ M i) (ε : ℝ) :
    ContDiff ℝ k (diagonal P B ε) ∧ ∀ z,
      ‖iteratedFDeriv ℝ k (diagonal P B ε - B) z‖ ≤
        ε ^ 2 * ((M (k + 2) : ℝ) * P.d + (P.d : ℝ) / 2 * M (k + 2)) := by
  have hC (i : ℕ) (hi : i ≤ k) (z : MeshSpace P) :
      ‖iteratedFDeriv ℝ i (delta P B) z‖ ≤ (P.d : ℝ) / 2 * M (i + 2) := by
    have hi' := Nat.add_le_add_right hi 2
    exact (norm_iteratedFDeriv_delta_le P (hB.of_le (by exact_mod_cast hi')) z).trans
      (mul_le_mul_of_nonneg_left (hM _ hi' _) (by positivity))
  have h (z : MeshSpace P) := NativeGaussianFiniteJets.heatCorrected_average_iteratedFDeriv_le
    k B (delta P B) hB (delta_contDiff P hB) hM hC
    (NativeGaussianMoments.gaussian_integrable_norm P) (gaussian_integrable_sq P)
    (NativeGaussianMoments.gaussian_mean P) ε z
  refine ⟨(h 0).1, fun z => ?_⟩
  change ‖iteratedFDeriv ℝ k (fun w => diagonal P B ε w - B w) z‖ ≤ _
  unfold diagonal NativeHeatCorrection.corrected
  simpa only [smul_eq_mul,
    NativeGaussianMoments.gaussian_secondMoment] using (h z).2

/-- The weighted fit comparison has the original spatial Lebesgue measure.
The affine label factor is independent of the translation and the probe
weight is priced by the fourth moments of the actual affine inputs. -/
theorem weighted_gaussian_bias (S : Stage s j) {w : Amp} (hw : Amplitude w)
    {n : ℕ} {v : Fin n → Amp} (hv : ∀ i, Amplitude (v i)) :
    ∃ W : Space3 → ℝ, Integrable W ∧ ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧ ∃ L ≥ (0 : ℝ),
      ∀ (k : ℕ) {B : MeshSpace S.modes → ℝ} {M : ℕ → ℝ≥0} {ε : ℝ},
        ContDiff ℝ (k + 2 : ℕ) B →
        (∀ i ≤ k + 2, ∀ z, ‖iteratedFDeriv ℝ i B z‖ ≤ M i) →
        ∀ {Q Fit : (Fin n → ℝ) → ℝ},
          Q - Fit =ᶠ[𝓝 0] (fun p => ∫ a : Space3,
            let z := DS.translate a (w + ∑ l, p l • v l)
            probePower S.probe z ^ 2 *
              (diagonal S.modes B ε (label S.modes z) - B (label S.modes z))) →
          let D (i : ℕ) := L ^ i *
            (ε ^ 2 * ((M (i + 2) : ℝ) * S.modes.d + (S.modes.d : ℝ) / 2 * M (i + 2)))
          ‖iteratedFDeriv ℝ k (Q - Fit) 0‖ ≤
            (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (C i * D (k - i))) * ∫ a, W a := by
  obtain ⟨W, hW, C, hC, hWeight⟩ := weighted_affine_probe_bias_price S hw hv
  obtain ⟨L, hL, hAffine⟩ := affine_label_uniform_linear S hw hv
  refine ⟨W, hW, C, hC, L, hL, ?_⟩
  intro k B M ε hB hM Q Fit hEq
  let V := diagonal S.modes B ε - B
  let E := fun b : (Fin n → ℝ) × Space3 =>
    V (label S.modes (DS.translate b.2 (w + ∑ l, b.1 l • v l)))
  let D (i : ℕ) := L ^ i *
    (ε ^ 2 * ((M (i + 2) : ℝ) * S.modes.d + (S.modes.d : ℝ) / 2 * M (i + 2)))
  have hV : ContDiff ℝ k V := (diagonal_bias S.modes hB hM ε).1.sub
    (hB.of_le (by exact_mod_cast (Nat.le_add_right k 2)))
  have hE : ContDiff ℝ k E := hV.comp (affine_label_contDiff S hw hv k)
  have hD (i : ℕ) : 0 ≤ D i := by dsimp [D]; positivity
  refine hWeight k hE hD ?_ hEq
  intro i hi p _ a
  obtain ⟨T, hT, hAffine⟩ := hAffine a
  let u := label S.modes (DS.translate a w)
  have hSlice : (fun p => E (p,a)) = (fun z => V (u + z)) ∘ T := by
    funext p
    change V (label S.modes (DS.translate a (w + ∑ l, p l • v l))) = V (u + T p)
    rw [hAffine]
  have hTrans : ContDiff ℝ i (fun z => V (u + z)) :=
    (hV.of_le (by exact_mod_cast hi)).comp (contDiff_const.add contDiff_id)
  rw [hSlice, T.iteratedFDeriv_comp_right hTrans p le_rfl, iteratedFDeriv_comp_add_left]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hi' := Nat.add_le_add_right hi 2
  have hBias := (diagonal_bias S.modes (hB.of_le (by exact_mod_cast hi'))
    (fun m hm => hM m (hm.trans hi')) ε).2 (u + T p)
  change ‖iteratedFDeriv ℝ i V (u + T p)‖ * ‖T‖ ^ i ≤ D i
  dsimp only [D]
  rw [mul_comm (‖iteratedFDeriv ℝ i V (u + T p)‖)]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hT _) hBias (norm_nonneg _)
    (pow_nonneg hL _)

end QG.Scalar.Geometry.NativeTranslatedHeatBias
