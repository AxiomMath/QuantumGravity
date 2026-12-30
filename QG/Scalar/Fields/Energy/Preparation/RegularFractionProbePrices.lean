import QG.Scalar.Fields.Energy.Preparation.RegularFractionCoherentJets
import QG.Scalar.Geometry.CalibrationNative.NativeFractionPairNormPrice
import QG.Scalar.Geometry.CalibrationNative.NativeFractionWeightedPrice
import QG.Scalar.Geometry.Radial.Mesh.RadialNativeProbeInstall
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

/-! Prices in the original scalar Lebesgue norms for the fixed native probes. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff ENNReal NNReal

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson
open QG.Canonical.BH (native)
open QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry NativeCountPair NativeFractionPairOperator NativeFractionSurvivorJets
open NativeAntiWickCoherent NativeStageLeakage
open NativeFractionFit (NativeCoherentJets nativePlane)
open NativePhysicalHeatMiddle NativeTranslatedPairFit
open private normAmp_scalar_part_le from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private tubeRatio_subpower_const tubeRatio_subpower_mul tubeRatio_subpower_add
  tubeRatio_subpower_max tubeRatio_subpower_pow tubeRatio_subpower_sum
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

set_option maxHeartbeats 900000

private theorem regularFraction_active_subpower {E : ℕ → ℝ}
    (hE : subpower atTop r E 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ j, active R j → E j ≤ (4 : ℝ)^ε * R^ε := by
  have hLate := eventually_active_stage_of_eventually
    (p := fun j _ => E j ≤ (r j)^ε) ((hE ε hε).mono fun j hj _ _ =>
      (le_abs_self (E j)).trans (by simpa only [zero_add] using hj))
  filter_upwards [hLate, eventually_gt_atTop (0 : ℝ)] with R hStage hR j hj
  calc
    E j ≤ (r j)^ε := hStage j hj
    _ ≤ (4 * R)^ε :=
      Real.rpow_le_rpow (by unfold r; positivity) hj.2 hε.le
    _ = _ := Real.mul_rpow (by norm_num) hR.le

private theorem regularFraction_probe_norm_cost {s : Schedule} {m : ℕ}
    (S : ∀ j, Stage s j) (p : Fin m → Amp) {e : ℝ} (he : 0 < e)
    (hp : ∀ i, Annular (p i) ∧ scalar (p i) = p i ∧ radialScalar (p i)) :
    subpower atTop r
      (fun j => native_pair_probe_norm_price (stageWithNativeProbes (S j) (S 0) p he hp)) 0 := by
  change subpower atTop r (fun _ =>
    (2 * Real.pi)^3 * (Fintype.card Component : ℝ) *
      (∑ i, (lpNorm (fun k => p i k sc) ⊤ volume)^2) *
      (∑ i, (lpNorm (fun k => p i k sc) 2 volume)^2)) 0
  exact tubeRatio_subpower_const _

private def regularFraction_fixed_probe_fourth_cost {m n : ℕ}
    (p : Fin m → Amp) (v : Fin n → Amp) (K : ℝ) : ℝ :=
  ((m : ℝ)^2 * ((n : ℝ) + 1)^4) *
    (∑ i, ∑ l : Option (Fin n),
      (2 * Real.pi)^3 * (lpNorm (fun a => p i a sc) ⊤ volume)^2 *
        (lpNorm (fun a => p i a sc) 2 volume)^2 *
        (l.elim (max 0 K) (fun q => (4 * normAmp (v q))^2))^2)

private theorem regularFraction_fixed_probe_fourth_cost_subpower {m n : ℕ}
    (p : Fin m → Amp) (v : Fin n → Amp) {K : ℕ → ℝ} (hK : subpower atTop r K 0) :
    subpower atTop r (fun j => regularFraction_fixed_probe_fourth_cost p v (K j)) 0 := by
  unfold regularFraction_fixed_probe_fourth_cost
  apply tubeRatio_subpower_mul (tubeRatio_subpower_const _)
  apply tubeRatio_subpower_sum
  intro i _
  apply tubeRatio_subpower_sum
  intro l _
  apply tubeRatio_subpower_mul (tubeRatio_subpower_const _)
  cases l with
  | none => exact tubeRatio_subpower_pow (tubeRatio_subpower_max (tubeRatio_subpower_const 0) hK) 2
  | some l => simpa only [Option.elim] using tubeRatio_subpower_const (((4 * normAmp (v l))^2)^2)

private theorem regularFraction_probe_fourth_le {s : Schedule} {j m n : ℕ}
    (S : Stage s j) (T : Stage s 0) (p : Fin m → Amp) (v : Fin n → Amp)
    {R e K : ℝ} {y : Amp} (he : 0 < e)
    (hp : ∀ i, Annular (p i) ∧ scalar (p i) = p i ∧ radialScalar (p i))
    (hR : 0 ≤ R) (ha : active R j) (hy : Amplitude (toAmp units y))
    (hv : ∀ i, Annular (v i))
    (hK : (R / r j)^2 * normAmp (toAmp units y)^2 ≤ K) :
    native_probe_fourth_moment_price
      (stageWithNativeProbes S T p he hp) R y v ≤ regularFraction_fixed_probe_fourth_cost p v K := by
  unfold native_probe_fourth_moment_price regularFraction_fixed_probe_fourth_cost
  change ((m : ℝ)^2 * ((n : ℝ) + 1)^4) * _ ≤ _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro l _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hr : 0 < r j := by unfold r; positivity
  have hRatio : R / r j ≤ 4 := (div_le_iff₀ hr).2 (by linarith [ha.1])
  have hRatio₀ : 0 ≤ R / r j := div_nonneg hR hr.le
  cases l with
  | none =>
    simp only [Option.elim]
    have hScalar : lpNorm (fun a => toAmp units y a sc) 2 volume ≤ normAmp (toAmp units y) := by
      rw [← normAmp_scalar_eq_lpNorm hy]
      exact normAmp_scalar_part_le hy
    have hSq := (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ lpNorm_nonneg hScalar 2) (sq_nonneg (R / r j))).trans
      (hK.trans (le_max_right (0 : ℝ) K))
    calc
      _ = ((R / r j)^2 * (lpNorm (fun a => toAmp units y a sc) 2 volume)^2)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hSq 2
  | some l =>
    simp only [Option.elim]
    have hScalar : lpNorm (fun a => v l a sc) 2 volume ≤ normAmp (v l) := by
      rw [← normAmp_scalar_eq_lpNorm (hv l).1]
      exact normAmp_scalar_part_le (hv l).1
    have hProd := mul_le_mul hRatio hScalar lpNorm_nonneg (by norm_num : (0 : ℝ) ≤ 4)
    calc
      _ = ((R / r j) * lpNorm (fun a => v l a sc) 2 volume)^4 := by ring
      _ ≤ (4 * normAmp (v l))^4 := pow_le_pow_left₀ (mul_nonneg hRatio₀ lpNorm_nonneg) hProd 4
      _ = _ := by ring


/-- The corrected physical middle and fixed probes give the polynomial
pair-analysis and spatial quartic estimates needed by the cutoff errors.
The occupation cap is in the native units `N/r_j²` on the same centres. -/
theorem regularFraction_fixed_probe_cutoff_prices {c : Constants} (x : Realized c)
    {s : Schedule} {m : ℕ} (S : ∀ j, Stage s j) (p : Fin m → Amp) {e : ℝ} (he : 0 < e)
    (hp : ∀ i, Annular (p i) ∧ scalar (p i) = p i ∧ radialScalar (p i))
    (centres : ℝ → Set Amp) (M : ℕ → Op x.H) (A : ℕ → RegularCutPairAnalysis x.H (Fin m))
    (realizes : ∀ j, CountPairRealizes (NativeAntiWickOperator.sectors x.F)
      (x.F.number.P (Iic ((r j)^3))) (r j)
      (fun i => dilate (length c (r j)) (p i)) (A j))
    (P : ℕ → ℕ → ℝ≥0) (hP₀ : subpower atTop r (fun j => (P j 0 : ℝ)) 0)
    (hP₂ : subpower atTop r (fun j => (P j 2 : ℝ)) 0)
    (hRank : subpower atTop r (fun j => ((S j).modes.d : ℝ)) 0)
    (hM : ∀ j, ‖M j‖ ≤ (P j 0 : ℝ) + (r j)⁻¹ ^ 2 * (((S j).modes.d : ℝ) / 2 * P j 2))
    {K : ℕ → ℝ} (hK : subpower atTop r K 0)
    (hCentres : ∀ᶠ R : ℝ in atTop, ∀ y ∈ centres R, ∀ j, active R j →
      Amplitude (toAmp units y) ∧ (R / r j)^2 * normAmp (toAmp units y)^2 ≤ K j) :
    let T (j : ℕ) := stageWithNativeProbes (S j) (S 0) p he hp
    (∀ᶠ R : ℝ in atTop, ∀ j, active R j →
      ((length c (r j))^3)⁻¹ * (∑ i, ∑ q, ‖M j‖ * ‖A j i q‖ ^ 2) ≤ 64 * R ^ (3 : ℝ)) ∧
    ∀ n (v : Fin n → Amp), (∀ i, Annular (v i)) →
      ∀ᶠ R : ℝ in atTop, ∀ y ∈ centres R, ∀ j, active R j →
        ‖M j‖ * native_probe_fourth_moment_price (T j) R y v ≤ 4 * R := by
  intro T
  let E (j : ℕ) := (P j 0 : ℝ) + ((S j).modes.d : ℝ) * P j 2
  have hE : subpower atTop r E 0 :=
    tubeRatio_subpower_add hP₀ (tubeRatio_subpower_mul hRank hP₂)
  have hMiddle (j : ℕ) : ‖M j‖ ≤ E j := by
    have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
    have hi : (r j)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by unfold r; positivity) (inv_le_one_of_one_le₀ hr)
    refine (hM j).trans (add_le_add_right ?_ _)
    calc
      _ ≤ ((S j).modes.d : ℝ) / 2 * (P j 2 : ℝ) :=
        mul_le_of_le_one_left (by positivity) hi
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_self (Nat.cast_nonneg _) (by norm_num)) (NNReal.coe_nonneg _)
  constructor
  · have hProd := tubeRatio_subpower_mul hE (regularFraction_probe_norm_cost S p he hp)
    have hBound := (regularFraction_active_subpower hProd zero_lt_one).mono fun R h j hj => by
      simpa only [Real.rpow_one] using h j hj
    have hPair := native_sharp_pair_operator_norm_price_eventually x T M A
      (.of_forall fun _ j _ => realizes j) E (.of_forall fun _ j _ => hMiddle j)
      (C := 4) (q := 1) (by
        simpa only [Real.rpow_one] using hBound)
    filter_upwards [hPair] with R h j hj
    have hPrice := h j hj
    change ((length c (r j))^3)⁻¹ * (∑ i : Fin m, ∑ q : Fin m, ‖M j‖ * ‖A j i q‖ ^ 2) ≤ _
      at hPrice
    simpa only [show (16 : ℝ) * 4 = 64 by norm_num, show (1 : ℝ) + 2 = 3 by norm_num] using hPrice
  · intro n v hv
    let Q (j : ℕ) := regularFraction_fixed_probe_fourth_cost p v (K j)
    have hQ (j : ℕ) : 0 ≤ Q j := by
      unfold Q regularFraction_fixed_probe_fourth_cost
      positivity
    have hProd := tubeRatio_subpower_mul hE (regularFraction_fixed_probe_fourth_cost_subpower p v hK)
    filter_upwards [regularFraction_active_subpower hProd zero_lt_one, hCentres,
      eventually_ge_atTop (0 : ℝ)] with R hPrice hCentresR hR y hy j hj
    obtain ⟨hValid, hCap⟩ := hCentresR y hy j hj
    have hPoint : native_probe_fourth_moment_price (T j) R y v ≤ Q j :=
      regularFraction_probe_fourth_le (S j) (S 0) p v he hp hR hj hValid hv hCap
    have hBound := ((mul_le_mul_of_nonneg_left hPoint (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (hMiddle j) (hQ j))).trans (hPrice j hj)
    simpa only [Real.rpow_one] using hBound

/-- At each fixed order the price of the coherent Gaussian coefficient is
subpower when the installed compact symbol has subpower global jet bounds.
The native centre norm is supplied by the same count cap as the taper. -/
theorem regularFraction_fixed_probe_gaussian_price {s : Schedule} {m n : ℕ}
    (S : ∀ j, Stage s j) (p : Fin m → Amp) {e : ℝ} (he : 0 < e)
    (hp : ∀ i, Annular (p i) ∧ scalar (p i) = p i ∧ radialScalar (p i))
    (centres : ℝ → Set Amp) (v : Fin n → Amp) (hv : ∀ i, Annular (v i))
    (k : ℕ) (P : ℕ → ℕ → ℝ≥0)
    (hP : ∀ i ≤ k + 2, subpower atTop r (fun j => (P j i : ℝ)) 0)
    (hRank : subpower atTop r (fun j => ((S j).modes.d : ℝ)) 0)
    {K : ℕ → ℝ} (hK : subpower atTop r K 0)
    (hCentres : ∀ᶠ R : ℝ in atTop, ∀ y ∈ centres R, ∀ j, active R j →
      Amplitude (toAmp units y) ∧ (R / r j)^2 * normAmp (toAmp units y)^2 ≤ K j) :
    let T (j : ℕ) := stageWithNativeProbes (S j) (S 0) p he hp
    ∀ δ : ℝ, 0 < δ → ∀ᶠ R : ℝ in atTop, ∀ y ∈ centres R, ∀ j, active R j →
      regularFractionGaussianPrice (T j) R y v k (P j) ≤ (r j)^δ := by
  intro T δ hδ
  let V := ∑ l, normAmp (v l)
  have hV : 0 ≤ V := Finset.sum_nonneg fun l _ => by
    rw [← ampLp_norm (hv l).1]
    positivity
  let D (j : ℕ) (i : ℕ) : ℝ :=
    (P j i : ℝ) * (S j).modes.d + (S j).modes.d / 2 * (P j i : ℝ)
  let G (j : ℕ) : ℝ := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (4 : ℝ)^i *
    ((4 * V)^(k-i) * D j (k-i+2))
  have hD {i : ℕ} (hi : i ≤ k + 2) : subpower atTop r (fun j => D j i) 0 := by
    unfold D
    exact tubeRatio_subpower_add (tubeRatio_subpower_mul (hP i hi) hRank)
      (tubeRatio_subpower_mul
        (by simpa only [div_eq_mul_inv] using tubeRatio_subpower_mul hRank (tubeRatio_subpower_const (2 : ℝ)⁻¹))
        (hP i hi))
  have hG : subpower atTop r G 0 := by
    unfold G
    refine tubeRatio_subpower_sum _ fun i _ => ?_
    exact tubeRatio_subpower_mul (tubeRatio_subpower_const _)
      (tubeRatio_subpower_mul (tubeRatio_subpower_const _) (hD (i := k - i + 2) (by omega)))
  let Q (j : ℕ) := regularFraction_fixed_probe_fourth_cost p v (K j)
  have hProd := tubeRatio_subpower_mul (tubeRatio_subpower_max
    (tubeRatio_subpower_const 0) (regularFraction_fixed_probe_fourth_cost_subpower p v hK)) hG
  have hStage := eventually_active_stage_of_eventually
    (p := fun j _ => max 0 (Q j) * G j ≤ (r j)^δ)
    ((hProd δ hδ).mono fun j hj _ _ =>
      (le_abs_self (max 0 (Q j) * G j)).trans (by simpa only [Q, zero_add] using hj))
  filter_upwards [hStage, hCentres, eventually_ge_atTop (0 : ℝ)] with R hStageR hCentresR hR
    y hy j hj
  obtain ⟨hValid, hCap⟩ := hCentresR y hy j hj
  have hFourth : native_probe_fourth_moment_price (T j) R y v ≤ max 0 (Q j) :=
    (regularFraction_probe_fourth_le (S j) (S 0) p v he hp hR hj hValid hv hCap).trans
      (le_max_right _ _)
  refine le_trans ?_ (hStageR j hj)
  unfold regularFractionGaussianPrice
  change native_probe_fourth_moment_price (T j) R y v *
      (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (4 : ℝ)^i *
        (((R / r j) * V)^(k-i) * D j (k-i+2))) ≤ _
  have hRatio₀ : 0 ≤ R / r j := div_nonneg hR (by unfold r; positivity)
  apply mul_le_mul hFourth _ _ (le_max_left _ _)
  swap
  · exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (mul_nonneg hRatio₀ hV) _)
        (by unfold D; positivity))
  unfold G
  have hRatio : R / r j ≤ 4 := (div_le_iff₀ (by unfold r; positivity)).2 (by linarith [hj.1])
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by unfold D; positivity)
  exact pow_le_pow_left₀ (mul_nonneg (by unfold r; positivity) hV)
    (mul_le_mul_of_nonneg_right hRatio hV) _


/-- The physical two-removal fraction has the canonical coherent jets on
the chosen compression. The remaining symbol input is agreement on a
whole translated native germ, with subpower global derivatives at each
fixed order. One symbol at each stage serves all probe orders. -/
theorem regularFraction_installed_coherentJets {c : Constants} {x : Realized c}
    {f : Factors x} {J : ℝ} (d : QG.Canonical.BH.HighClock x f J) {m : ℕ}
    (S : ∀ j, Stage d.s j) (p : Fin m → Amp) {e : ℝ} (he : 0 < e)
    (hp : ∀ i, Annular (p i) ∧ scalar (p i) = p i ∧ radialScalar (p i))
    (centres : ℝ → Set Amp) (B : ∀ j, MeshSpace (S j).modes → ℝ)
    (M : ℕ → Op x.H) (A : ℕ → RegularCutPairAnalysis x.H (Fin m))
    (realizes : ∀ j, CountPairRealizes (NativeAntiWickOperator.sectors x.F)
      (x.F.number.P (Iic ((r j)^3))) (r j)
      (fun i => dilate (length c (r j)) (p i)) (A j))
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
    (P : ℕ → ℕ → ℝ≥0) (hP : ∀ i, subpower atTop r (fun j => (P j i : ℝ)) 0)
    (hRank : subpower atTop r (fun j => ((S j).modes.d : ℝ)) 0)
    (hM : ∀ j, ‖M j‖ ≤ (P j 0 : ℝ) + (r j)⁻¹ ^ 2 * (((S j).modes.d : ℝ) / 2 * P j 2))
    {K : ℕ → ℝ} (hK : subpower atTop r K 0)
    (hCentres : ∀ᶠ R : ℝ in atTop, ∀ y ∈ centres R, ∀ j, active R j →
      Amplitude (toAmp units y) ∧ (R / r j)^2 * normAmp (toAmp units y)^2 ≤ K j ∧
      rawMean x.F.number (nativeVector (x := x) j (native R j y)) ≤
        (r j)^2 * (d.data.windows.counts.edge j - 1) ∧
      d.data.windows.counts.edge j ≤ r j)
    (hSymbolJets : ∀ k : ℕ, ∀ᶠ j in atTop, ContDiff ℝ k (B j) ∧
      ∀ i ≤ k, ∀ w, ‖iteratedFDeriv ℝ i (B j) w‖ ≤ P j i)
    (hAgree : ∀ n (v : Fin n → Amp), (∀ i, Annular (v i)) →
      ∀ᶠ R : ℝ in atTop, ∀ y ∈ centres R, ∀ j, active R j → ∃ b > (0 : ℝ),
        ∀ q ∈ Metric.closedBall (0 : Fin n → ℝ) b, ∀ u : Space3,
          let z := DS.translate u (nativePlane R j y v q)
          B j (label (S j).modes z) = (S j).localSymbol ((S j).project z)) :
    NativeCoherentJets d (fun j => stageWithNativeProbes (S j) (S 0) p he hp) centres := by
  let T (j : ℕ) := stageWithNativeProbes (S j) (S 0) p he hp
  have hCap : ∀ᶠ R : ℝ in atTop, ∀ y ∈ centres R, ∀ j, active R j →
      Amplitude (toAmp units y) ∧ (R / r j)^2 * normAmp (toAmp units y)^2 ≤ K j :=
    hCentres.mono fun _ h y hy j hj => ⟨(h y hy j hj).1, (h y hy j hj).2.1⟩
  obtain ⟨hPair, hOuter⟩ :=
    regularFraction_fixed_probe_cutoff_prices x S p he hp centres M A realizes P
      (hP 0) (hP 2) hRank hM hK hCap
  have hHead : ∀ᶠ R : ℝ in atTop, ∀ y ∈ centres R, ∀ j, active R j →
      Amplitude (toAmp units y) ∧ ∃ η > (0 : ℝ),
        rawMean x.F.number (nativeVector (x := x) j (native R j y)) ≤
          (r j)^2 * (d.data.windows.counts.edge j - η) ∧
        d.data.windows.counts.edge j ≤ r j * η^2 := hCentres.mono fun R h y hy j hj => by
    obtain ⟨hValid, _, hMean, hEdge⟩ := h y hy j hj
    exact ⟨hValid, 1, zero_lt_one, hMean, by simpa only [one_pow, mul_one] using hEdge⟩
  apply regularFraction_nativeCoherentJets d T centres B M A realizes middle installed
    (C := 64) (a := 3) (by norm_num) hPair hHead
  · exact fun n v hv => ⟨4, 1, (hOuter n v hv).mono fun R h y hy j hj => by
      simpa only [Real.rpow_one] using h y hy j hj⟩
  · intro n v hv k δ hδ
    have hPrice := regularFraction_fixed_probe_gaussian_price S p he hp centres v hv k P
      (fun i _ => hP i) hRank hK hCap δ hδ
    have hJets := eventually_active_stage_of_eventually
      ((hSymbolJets (k + 2)).mono fun _ h _ _ => h)
    filter_upwards [hPrice, hAgree n v hv, hJets] with R hPriceR hAgreeR hJetsR y hy j hj
    obtain ⟨b, hb, hEq⟩ := hAgreeR y hy j hj
    exact ⟨(hJetsR j hj).1, P j, b, hb, (hJetsR j hj).2, hEq, hPriceR y hy j hj⟩

end QG.Scalar.Fields
