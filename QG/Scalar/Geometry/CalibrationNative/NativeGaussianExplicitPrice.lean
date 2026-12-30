import QG.Scalar.Geometry.CalibrationNative.NativeTranslatedHeatBias
import QG.Scalar.Geometry.CalibrationNative.NativeFractionWeightedPrice
import QG.Scalar.Geometry.CalibrationNative.NativeMeshLabelPrice

/-! Explicit native derivative price for the translated Gaussian bias. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology ContDiff NNReal

namespace QG.Scalar.Geometry.NativeTranslatedHeatBias

open ScalarModel ScalarModel.BH Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open NativePlaneLocality NativeAntiWickCoherent NativeProbeRegularity
open NativeMeshInputSymbol NativeFractionSurvivorJets

set_option maxHeartbeats 800000

/-- The weighted Gaussian error retains the exact stage count, probe
moments, and label norm of the original parameters. -/
theorem weighted_native_gaussian_bias_explicit {s : Schedule} {j : ℕ} (S : Stage s j)
    {R : ℝ} (hR : 0 < R) {y : Amp} (hy : Amplitude (toAmp units y))
    {n k : ℕ} {v : Fin n → Amp} (hv : ∀ i, Amplitude (v i))
    {B : MeshSpace S.modes → ℝ} {M : ℕ → ℝ≥0} {ε : ℝ}
    (hB : ContDiff ℝ (k + 2 : ℕ) B)
    (hM : ∀ i ≤ k + 2, ∀ t, ‖iteratedFDeriv ℝ i B t‖ ≤ M i)
    {Q F : (Fin n → ℝ) → ℝ}
    (hEq : Q - F =ᶠ[𝓝 0] (fun p => ∫ a : Space3,
      let z := DS.translate a (nativePlane R j y v p)
      probePower S.probe z ^ 2 *
        (diagonal S.modes B ε (label S.modes z) - B (label S.modes z)))) :
    let L := (R / r j) * ∑ i, normAmp (v i)
    let D (i : ℕ) := L ^ i *
      (ε ^ 2 * ((M (i + 2) : ℝ) * S.modes.d + (S.modes.d : ℝ) / 2 * M (i + 2)))
    ‖iteratedFDeriv ℝ k (Q - F) 0‖ ≤ native_probe_fourth_moment_price S R y v *
      (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (4 : ℝ)^i * D (k - i)) := by
  let L := (R / r j) * ∑ i, normAmp (v i)
  let D (i : ℕ) := L ^ i *
    (ε ^ 2 * ((M (i + 2) : ℝ) * S.modes.d + (S.modes.d : ℝ) / 2 * M (i + 2)))
  let z := nativePlane R j y v
  let w := native R j y
  let b (i : Fin n) := native R j (toEnergy units (v i))
  let W (a : Space3) := ∑ i : Fin S.count, ∑ l : Option (Fin n),
    ‖pairAmp (S.probe i) (scalar (DS.translate a (l.elim w b)))‖ ^ 4
  let C (i : ℕ) := (S.count : ℝ)^2 * (4 : ℝ)^i * ((n : ℝ) + 1)^4
  have hw := amplitude_native hR j hy
  have hb (i : Fin n) := amplitude_native_direction hR j (hv i)
  have hz : z = fun p => w + ∑ i, p i • b i := funext (nativePlane_eq_affine R j y v)
  have hL : 0 ≤ L := mul_nonneg (div_nonneg hR.le (by unfold r; positivity))
    (Finset.sum_nonneg fun i _ => by rw [← ampLp_norm (hv i)]; positivity)
  have hD (i : ℕ) : 0 ≤ D i := by dsimp [D]; positivity
  obtain ⟨hWi, _, hMoment, hWJet⟩ := native_probePower_sq_explicit_price S hR hy hv
  let V := diagonal S.modes B ε - B
  let E (p : (Fin n → ℝ) × Space3) :=
    V (label S.modes (DS.translate p.2 (z p.1)))
  let weight (p : (Fin n → ℝ) × Space3) :=
    probePower S.probe (DS.translate p.2 (z p.1)) ^ 2
  have hV : ContDiff ℝ k V := (diagonal_bias S.modes hB hM ε).1.sub
    (hB.of_le (by exact_mod_cast (Nat.le_add_right k 2)))
  have hE : ContDiff ℝ k E := by
    change ContDiff ℝ k (fun p : (Fin n → ℝ) × Space3 =>
      V (label S.modes (DS.translate p.2 (z p.1))))
    rw [hz]
    exact hV.comp (affine_label_contDiff S hw hb k)
  have hWeight : ContDiff ℝ k weight := by
    simpa only [weight, hz, NativeStageDifferentiation.outerPower] using
      (affine_outerPower_contDiff S hw hb k).pow 2
  have hParam (a : Space3) : ContDiff ℝ k (fun p : Fin n → ℝ => E (p,a)) :=
    hE.comp (contDiff_id.prodMk (contDiff_const (c := a)))
  have hMeas (p : Fin n → ℝ) : Measurable (fun a : Space3 => E (p,a)) :=
    (hE.continuous.comp ((continuous_const (y := p)).prodMk continuous_id)).measurable
  have hEPrice (i : ℕ) (hi : i ≤ k) (p : Fin n → ℝ) (a : Space3) :
      ‖iteratedFDeriv ℝ i (fun q : Fin n → ℝ => E (q,a)) p‖ ≤ D i := by
    obtain ⟨T, hT, hAff⟩ := native_label_linear_norm_le S.modes hR j hy hv a
    let u := label S.modes (DS.translate a w)
    have hSlice : (fun q : Fin n → ℝ => E (q,a)) = (fun t => V (u + t)) ∘ T := by
      funext q
      change V (label S.modes (DS.translate a (nativePlane R j y v q))) = V (u + T q)
      rw [hAff]
    have hTrans : ContDiff ℝ i (fun t => V (u + t)) :=
      (hV.of_le (by exact_mod_cast hi)).comp (contDiff_const.add contDiff_id)
    rw [hSlice, T.iteratedFDeriv_comp_right hTrans p le_rfl, iteratedFDeriv_comp_add_left]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
    have hi' := Nat.add_le_add_right hi 2
    have hBias := (diagonal_bias S.modes (hB.of_le (by exact_mod_cast hi'))
      (fun m hm => hM m (hm.trans hi')) ε).2 (u + T p)
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hT _) hBias (norm_nonneg _) (pow_nonneg hL _)
  have hJ := normalized_weighted_jet_le (L := 1) one_pos k hWeight hParam hMeas isOpen_ball
    (mem_ball_self zero_lt_one) (W := fun i a => C i * W a) (D := D) (D₀ := D)
    (fun i _ => hWi.const_mul (C i))
    (fun i _ p hp a => hWJet i p (ball_subset_closedBall hp) a)
    (fun i hi p _ a => hEPrice i hi p a) (fun i hi a => hEPrice i hi 0 a)
  have hIntegr : ‖iteratedFDeriv ℝ k (Q - F) 0‖ ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ((C i * ∫ a, W a) * D (k-i)) := by
    rw [(hEq.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
    simpa only [one_smul, one_pow, inv_one, one_mul, integral_const_mul, weight, E, V, Pi.sub_apply] using hJ
  change _ ≤ native_probe_fourth_moment_price S R y v * _
  rw [Finset.mul_sum]
  refine hIntegr.trans (Finset.sum_le_sum fun i _ => ?_)
  have hC : 0 ≤ C i := by dsimp only [C]; positivity
  have hPrice : C i * (∫ a, W a) ≤ (4 : ℝ)^i * native_probe_fourth_moment_price S R y v := by
    refine (mul_le_mul_of_nonneg_left hMoment hC).trans_eq ?_
    simp only [C, native_probe_fourth_moment_price]
    ring
  calc
    _ ≤ (k.choose i : ℝ) * (((4 : ℝ)^i * native_probe_fourth_moment_price S R y v) * D (k-i)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPrice (hD _)) (by positivity)
    _ = _ := by ring

end QG.Scalar.Geometry.NativeTranslatedHeatBias
