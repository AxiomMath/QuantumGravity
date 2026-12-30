import QG.Scalar.Geometry.CalibrationNative.NativePhysicalFractionFit
import QG.Scalar.Geometry.CalibrationNative.NativeGaussianExplicitPrice
import QG.Scalar.Geometry.CalibrationNative.NativeFractionFit
import QG.Scalar.Geometry.CalibrationNative.NativeCountRates

/-! Coherent fraction jets on the installed quadratic count compression. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology ContDiff NNReal

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson
open QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry NativePhysicalFractionFit NativeAntiWickCoherent NativePhysicalHeatMiddle
open NativeTranslatedHeatBias NativeCountPair NativeFractionPairOperator NativeFractionSurvivorJets
open NativeTranslatedPairFit NativeStageLeakage NativePlaneLocality NativeProbeRegularity
open NativeFractionFit (NativeCoherentJets)
open NativeCountRates
open private measurable_weighted_label from QG.Scalar.Geometry.CalibrationNative.NativePhysicalFractionFit
open private integrable_weighted_diagonal from QG.Scalar.Geometry.CalibrationNative.NativeFractionDiagonalDifference
open private native_probe_fourth_moment_price_nonneg from QG.Scalar.Geometry.CalibrationNative.NativeFractionWeightedPrice

set_option maxHeartbeats 1800000

/-- The Gaussian coefficient price after factoring out the inverse square
of the selected dyadic scale. The quartic probe moment uses spatial
Lebesgue measure on the original native plane. -/
def regularFractionGaussianPrice {s : Schedule} {j n : ℕ} (S : Stage s j)
    (R : ℝ) (y : Amp) (v : Fin n → Amp) (k : ℕ) (M : ℕ → ℝ≥0) : ℝ :=
  native_probe_fourth_moment_price S R y v *
    (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (4 : ℝ)^i *
      (((R / r j) * ∑ l, normAmp (v l)) ^ (k - i) *
        ((M (k - i + 2) : ℝ) * S.modes.d + (S.modes.d : ℝ) / 2 * M (k - i + 2))))

private theorem regularFraction_gaussian_native {c : Constants} (x : Realized c)
    {s : Schedule} {j n k : ℕ} (S : Stage s j) {R : ℝ} (hR : 0 < R)
    {y : Amp} {v : Fin n → Amp} (hy : Amplitude (toAmp units y)) (hv : ∀ i, Annular (v i))
    {B : MeshSpace S.modes → ℝ} {M : ℕ → ℝ≥0} {T : Op x.H}
    (hB : ContDiff ℝ (k + 2 : ℕ) B)
    (hM : ∀ i ≤ k + 2, ∀ z, ‖iteratedFDeriv ℝ i B z‖ ≤ M i)
    {d : ℝ} (hd : 0 < d)
    (hAgree : ∀ p ∈ closedBall (0 : Fin n → ℝ) d, ∀ a : Space3,
      B (label S.modes (DS.translate a (nativePlane R j y v p))) =
        S.localSymbol (S.project (DS.translate a (nativePlane R j y v p))))
    {hL : 0 < length c (r j)}
    (hT : let P := physicalModes S.modes hL
      DS.antiWick ((NativeAntiWickOperator.sectors x.F).fock 1) P
        (fun w => NativeHeatCorrection.corrected S.modes B (r j)⁻¹ ((r j)⁻¹ • label P w)) T) :
    let z := nativePlane R j y v
    let F := fun p => S.fitted (z p)
    let U := spatialTranslation (NativeAntiWickOperator.sectors x.F) c.hbar
    let Q := fun p => ∫ a : Space3, probePower S.probe (DS.translate a (z p)) ^ 2 *
      (ev (U (length c (r j) • a) (nativeVector (x := x) j (z p))) T).re
    ContDiffAt ℝ k Q 0 ∧ ContDiffAt ℝ k F 0 ∧
      ‖iteratedFDeriv ℝ k (Q - F) 0‖ ≤ (r j)⁻¹ ^ 2 * regularFractionGaussianPrice S R y v k M := by
  intro z F U Q
  obtain ⟨hQ, hF, _⟩ := physical_gaussian_fit x S hR hy hv hB hM hd hAgree hT
  refine ⟨hQ, hF, ?_⟩
  have hr : 0 < r j := by unfold r; positivity
  have hEq : Q - F =ᶠ[𝓝 0] (fun p => ∫ a : Space3,
      let w := DS.translate a (z p)
      probePower S.probe w ^ 2 *
        (diagonal S.modes B (r j)⁻¹ (label S.modes w) - B (label S.modes w))) := by
    filter_upwards [closedBall_mem_nhds (0 : Fin n → ℝ) hd] with p hp
    have hap := nativePlane_amplitude hR j hy (fun i => (hv i).1) p
    let W := fun a : Space3 => probePower S.probe (DS.translate a (z p)) ^ 2
    have hWi := integrable_native_probe_square S hap
    have hQi := integrable_weighted_diagonal U (spatialTranslation_cont _ _) 1 T
      (nativeVector (x := x) j (z p)) (length c (r j)) hWi
    have hBi : Integrable (fun a : Space3 => W a * B (label S.modes (DS.translate a (z p)))) := by
      refine (hWi.norm.mul_const (M 0 : ℝ)).mono' (hWi.aestronglyMeasurable.mul ?_) ?_
      · change AEStronglyMeasurable (fun a : Space3 => B (label S.modes (DS.translate a (z p)))) volume
        dsimp only [z]
        rw [nativePlane_eq_affine R j y v p]
        exact measurable_weighted_label S (amplitude_native hR j hy)
          (fun i => amplitude_native_direction hR j (hv i).1) hB.continuous p
      · exact .of_forall fun a => by
          rw [norm_mul]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          simpa only [norm_iteratedFDeriv_zero] using
            hM 0 (Nat.zero_le _) (label S.modes (DS.translate a (z p)))
    have he : F p = (∫ a : Space3, W a * B (label S.modes (DS.translate a (z p)))) :=
      integral_congr_ae (.of_forall fun a => congrArg (W a * ·) (hAgree p hp a).symm)
    change Q p - F p = _
    rw [he, ← integral_sub (by simpa only [one_apply_eq_self] using hQi) hBi]
    apply integral_congr_ae
    exact .of_forall fun a => by
      change W a * (ev (U (length c (r j) • a) (nativeVector (x := x) j (z p))) T).re -
        W a * B (label S.modes (DS.translate a (z p))) = _
      have hDiag : (ev (U (length c (r j) • a) (nativeVector (x := x) j (z p))) T).re =
          diagonal S.modes B (r j)⁻¹ (label S.modes (DS.translate a (z p))) :=
        physical_uncut_diagonal x.F c.quantum S.modes hL hr.ne' hT hap a
      rw [hDiag, ← mul_sub]
  refine (weighted_native_gaussian_bias_explicit S hR hy (fun i => (hv i).1) hB hM hEq).trans_eq ?_
  unfold regularFractionGaussianPrice
  rw [mul_left_comm ((r j)⁻¹ ^ 2)]
  congr 1
  conv_rhs => rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- For the installed compression, the two occupation cutoffs contribute
rapid errors to the coherent jet. A subpower bound on the explicit
Gaussian coefficient price gives the canonical fitted jet at every
fixed order. The middle symbol is fixed at each stage before the test
list, centre and perturbation plane. -/
theorem regularFraction_nativeCoherentJets {c : Constants} {x : Realized c}
    {f : Factors x} {J : ℝ} (d : Canonical.BH.HighClock x f J)
    (S : ∀ j, Stage d.s j) (centres : ℝ → Set Amp)
    (B : ∀ j, MeshSpace (S j).modes → ℝ) (M : ℕ → Op x.H)
    (A : ∀ j, RegularCutPairAnalysis x.H (Fin (S j).count))
    (realizes : ∀ j,
      CountPairRealizes (NativeAntiWickOperator.sectors x.F) (x.F.number.P (Iic ((r j)^3))) (r j)
        (fun i => dilate (length c (r j)) ((S j).probe i)) (A j))
    (middle : ∀ j (hL : 0 < length c (r j)),
      let P := physicalModes (S j).modes hL
      DS.antiWick ((NativeAntiWickOperator.sectors x.F).fock 1) P
        (fun w => NativeHeatCorrection.corrected (S j).modes (B j) (r j)⁻¹ ((r j)⁻¹ • label P w))
        (M j))
    (installed : ∀ j,
      let T := d.data.windows.counts.window x.F.number j ((r j)^2)
      let U := spatialTranslation (NativeAntiWickOperator.sectors x.F) c.hbar
      d.data.windows.Z j = T * (((length c (r j))^3)⁻¹ •
        fractionPairOperator (M j) U (spatialTranslation_cont _ _) (A j)) * T)
    {C a : ℝ} (hC : 0 ≤ C)
    (pairPrice : ∀ᶠ R : ℝ in atTop, ∀ j, active R j →
      ((length c (r j))^3)⁻¹ * (∑ i, ∑ q, ‖M j‖ * ‖A j i q‖ ^ 2) ≤ C * R ^ a)
    (headroom : ∀ᶠ R : ℝ in atTop, ∀ y ∈ centres R, ∀ j, active R j →
      Amplitude (toAmp units y) ∧ ∃ η > (0 : ℝ),
        rawMean x.F.number (nativeVector (x := x) j (native R j y)) ≤
          (r j)^2 * (d.data.windows.counts.edge j - η) ∧
        d.data.windows.counts.edge j ≤ r j * η^2)
    (outerPrice : ∀ n (v : Fin n → Amp), (∀ i, Annular (v i)) →
      ∃ C a : ℝ, ∀ᶠ R : ℝ in atTop, ∀ y ∈ centres R, ∀ j, active R j →
        ‖M j‖ * native_probe_fourth_moment_price (S j) R y v ≤ C * R ^ a)
    (symbolPrice : ∀ n (v : Fin n → Amp), (∀ i, Annular (v i)) → ∀ (k : ℕ) (δ : ℝ), 0 < δ →
      ∀ᶠ R : ℝ in atTop, ∀ y ∈ centres R, ∀ j, active R j →
        ContDiff ℝ (k + 2 : ℕ) (B j) ∧
        ∃ (P : ℕ → ℝ≥0) (b : ℝ), 0 < b ∧
          (∀ i ≤ k + 2, ∀ z, ‖iteratedFDeriv ℝ i (B j) z‖ ≤ P i) ∧
          (∀ p ∈ closedBall (0 : Fin n → ℝ) b, ∀ u : Space3,
            let z := DS.translate u (nativePlane R j y v p)
            B j (label (S j).modes z) = (S j).localSymbol ((S j).project z)) ∧
          regularFractionGaussianPrice (S j) R y v k P ≤ (r j)^δ) :
    NativeCoherentJets d S centres := by
  intro n v hv k ε hε
  let counts := d.data.windows.counts
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hRealizes : ∀ᶠ R : ℝ in atTop, ∀ j, active R j →
      CountPairRealizes (NativeAntiWickOperator.sectors x.F) (x.F.number.P (Iic ((r j)^3))) (r j)
        (fun i => dilate (length c (r j)) ((S j).probe i)) (A j) :=
    .of_forall fun R j _ => realizes j
  obtain ⟨C₀, a₀, hOuter⟩ := outerPrice n v hv
  have hSmooth := native_smooth_pair_diagonal_jet_rapid x counts S v hv centres M A hRealizes
    hC a pairPrice headroom k 3
  have hSharp := weighted_native_diagonal_difference_jet_rapid x counts S v hv centres M A
    hRealizes (C := C₀) (q := a₀) hOuter headroom k 3
  have hLarge : ∀ᶠ R : ℝ in atTop, 32 * 4 ^ δ ≤ R ^ δ :=
    (tendsto_rpow_atTop hδ).eventually_ge_atTop _
  filter_upwards [hSmooth, hSharp, headroom, active_edge_eventually counts, symbolPrice n v hv k δ hδ,
    eventually_ge_atTop (4 : ℝ), hLarge] with R hSmoothR hSharpR hHead hEdge hSymbol hR hLargeR
    y hy j hj ha
  have hRpos : 0 < R := (by norm_num : (0 : ℝ) < 4).trans_le hR
  have hr : 0 < r j := by unfold r; positivity
  have hL : 0 < length c (r j) := mul_pos hr (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum))
  obtain ⟨hAmp, η, hη, hMean, hMargin⟩ := hHead y hy j ha
  obtain ⟨hB, P, b, hb, hP, hAgree, hPrice⟩ := hSymbol y hy j ha
  let z := nativePlane R j y v
  let u := fun p => nativeVector (x := x) j (z p)
  let U := spatialTranslation (NativeAntiWickOperator.sectors x.F) c.hbar
  let L := length c (r j)
  let Z := (L^3)⁻¹ • fractionPairOperator (M j) U (spatialTranslation_cont _ _) (A j)
  let Q := fun p => (ev (u p) (d.data.windows.Z j)).re
  let Q₁ := fun p => (ev (u p) Z).re
  let Q₂ := fun p => ∫ a : Space3, probePower (S j).probe (DS.translate a (z p)) ^ 2 *
    (ev (U (L • a) (u p)) (M j)).re
  let F := fun p => (S j).fitted (z p)
  have hu : ContDiff ℝ k u := (native_stage_jets x counts ha hη hAmp hv hMean hMargin (hEdge j ha) k).1
  have hDiagonal (T : Op x.H) : ContDiffAt ℝ k (fun p => (ev (u p) T).re) 0 :=
    (Complex.reCLM.contDiff.comp (hu.inner ℂ ((T.restrictScalars ℝ).contDiff.comp hu))).contDiffAt
  obtain ⟨hQ₂, hF, hGaussian⟩ :=
    regularFraction_gaussian_native x (S j) hRpos hAmp hv hB hP hb hAgree (middle j hL)
  have h₁ : ‖iteratedFDeriv ℝ k (Q - Q₁) 0‖ ≤ R ^ (-(3 : ℝ)) := by
    obtain ⟨hOp, _, hDeriv⟩ := hSmoothR y hy j ha
    have hInstalled : d.data.windows.Z j = counts.window x.F.number j ((r j)^2) * Z *
        counts.window x.F.number j ((r j)^2) := installed j
    change ‖iteratedFDeriv ℝ k (fun p => (ev (u p) (d.data.windows.Z j)).re - (ev (u p) Z).re) 0‖ ≤ _
    rw [hInstalled, hOp]
    exact hDeriv
  have h₂ : ‖iteratedFDeriv ℝ k (Q₁ - Q₂) 0‖ ≤ R ^ (-(3 : ℝ)) := hSharpR y hy j ha
  have hPos : 0 ≤ regularFractionGaussianPrice (S j) R y v k P := by
    unfold regularFractionGaussianPrice
    refine mul_nonneg (native_probe_fourth_moment_price_nonneg ..) (Finset.sum_nonneg fun i _ => ?_)
    have hV : 0 ≤ ∑ i, normAmp (v i) := Finset.sum_nonneg fun i _ => by
      rw [← ampLp_norm (hv i).1]
      positivity
    positivity
  have hGauss : ‖iteratedFDeriv ℝ k (Q₂ - F) 0‖ ≤ R ^ (-2 + ε) / 2 := by
    apply hGaussian.trans
    apply (active_middle_rate hRpos ha hδ.le hPos hPrice).trans
    calc
      _ = (R ^ (-2 + δ) * (32 * 4 ^ δ)) / 2 := by ring
      _ ≤ (R ^ (-2 + δ) * R ^ δ) / 2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hLargeR (Real.rpow_nonneg hRpos.le _)) (by norm_num)
      _ = _ := by
        rw [← Real.rpow_add hRpos, show -2 + δ + δ = -2 + ε by dsimp [δ]; ring]
  have hFast : R ^ (-(3 : ℝ)) ≤ R ^ (-2 + ε) / 4 := by
    have hSome : R ^ (-2 : ℝ) ≤ R ^ (-2 + ε) :=
      Real.rpow_le_rpow_of_exponent_le ((by norm_num : (1 : ℝ) ≤ 4).trans hR) (by linarith)
    refine le_trans ?_ (div_le_div_of_nonneg_right hSome (by norm_num))
    rw [show (-2 : ℝ) = -3 + 1 by norm_num, Real.rpow_add hRpos, Real.rpow_one]
    exact (le_div_iff₀ (by norm_num)).2 (mul_le_mul_of_nonneg_left hR (Real.rpow_nonneg hRpos.le _))
  change ContDiffAt ℝ k F 0 ∧ ‖iteratedFDeriv ℝ k (Q - F) 0‖ ≤ _
  refine ⟨hF, ?_⟩
  have hQ := hDiagonal (d.data.windows.Z j)
  have hQ₁ := hDiagonal Z
  have hSum : iteratedFDeriv ℝ k (Q - F) 0 = iteratedFDeriv ℝ k (Q - Q₁) 0 +
      iteratedFDeriv ℝ k (Q₁ - Q₂) 0 + iteratedFDeriv ℝ k (Q₂ - F) 0 := by
    rw [iteratedFDeriv_sub_apply hQ hF, iteratedFDeriv_sub_apply hQ hQ₁,
      iteratedFDeriv_sub_apply hQ₁ hQ₂, iteratedFDeriv_sub_apply hQ₂ hF]
    abel
  rw [hSum]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add (h₁.trans hFast) (h₂.trans hFast))) hGauss).trans_eq (by ring))

end QG.Scalar.Fields
