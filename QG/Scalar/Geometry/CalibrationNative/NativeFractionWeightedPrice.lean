import QG.Scalar.Geometry.CalibrationNative.NativeFractionWeightedSurvivor
import QG.Scalar.Geometry.CalibrationNative.NativeProbeUniformPrice
import Mathlib.Data.Nat.Choose.Sum

/-! Explicit fourth-moment price for the sharp diagonal comparison. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped Topology InnerProductSpace ENNReal

namespace QG.Scalar.Geometry.NativeFractionSurvivorJets

open ScalarModel BH Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Scalar.Fields NativeTranslatedPairFit
open NativeCountPair NativeFractionPairOperator NativeStageLeakage NativeCoherentPlane
open NativeProbeRegularity NativeCountJets NativePlaneLocality NativeFractionExactDiagonal
open private survivorError_value_continuous survivorError_parameter_contDiff from
  QG.Scalar.Geometry.CalibrationNative.NativeFractionWeightedSurvivor
open private jetPrice_sum_le from QG.Scalar.Geometry.CalibrationNative.NativeFractionCutoffJets

set_option maxHeartbeats 1600000

/-- The quartic envelope's spatial Lebesgue cost, including its stage count
and plane dimension. The derivative order contributes a separate factor. -/
def native_probe_fourth_moment_price {s : Schedule} {j n : ℕ}
    (S : Stage s j) (R : ℝ) (y : Amp) (v : Fin n → Amp) : ℝ :=
  let G : Option (Fin n) → Amp := fun l => l.elim (toAmp units y) v
  ((S.count : ℝ)^2 * ((n : ℝ) + 1)^4) *
    (∑ i : Fin S.count, ∑ l : Option (Fin n),
      (2 * Real.pi)^3 * (lpNorm (fun a => S.probe i a sc) ⊤ volume)^2 *
        (lpNorm (fun a => S.probe i a sc) 2 volume)^2 *
        ((R / r j)^4 * (lpNorm (fun a => G l a sc) 2 volume)^4))

private theorem native_probe_fourth_moment_price_nonneg {s : Schedule} {j n : ℕ}
    (S : Stage s j) (R : ℝ) (y : Amp) (v : Fin n → Amp) :
    0 ≤ native_probe_fourth_moment_price S R y v := by
  unfold native_probe_fourth_moment_price
  positivity

/-- The sharp-survivor integral has its explicit original probe price at
every fixed derivative order. -/
theorem weighted_native_survivor_jet_explicit {c : Constants} (x : Realized c) (b : Plateau)
    {s : Schedule} {R η cap : ℝ} {j n : ℕ} (S : Stage s j) (ha : active R j) (hη : 0 < η)
    {y : Amp} {v : Fin n → Amp} (hy : Amplitude (toAmp units y)) (hv : ∀ i, Annular (v i))
    (hMean : rawMean x.F.number (nativeVector (x := x) j (native R j y)) ≤
      (r j)^2 * (b.edge j - η)) (hMargin : b.edge j ≤ r j * η^2) (he : b.edge j ≤ r j)
    (hHeadroom : 2 * b.edge j * (r j)^2 ≤ cap - 2) (k : ℕ) (M : Op x.H) :
    let z := nativePlane R j y v
    let u := fun p => nativeVector (x := x) j (z p)
    let A := fun i => jetPrice i (r j) (dirPrice v)
    ‖iteratedFDeriv ℝ k (fun p => ∫ a : Space3,
      probePower S.probe (DS.translate a (z p)) ^ 2 *
        survivorError x.F cap M (u p) (length c (r j) • a)) 0‖ ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        (((4 : ℝ)^i * native_probe_fourth_moment_price S R y v) *
          (2 * ‖M‖ * (∑ l ∈ Finset.range ((k-i) + 1), ((k-i).choose l : ℝ) *
            (A l * A (k-i-l))) * Real.exp (-(R / 128)))) := by
  let z := nativePlane R j y v
  let u := fun p => nativeVector (x := x) j (z p)
  let d (i : Fin n) := native R j (toEnergy units (v i))
  let w := native R j y
  let L := length c (r j)
  let A := fun i => jetPrice i (r j) (dirPrice v)
  let W (a : Space3) := ∑ i : Fin S.count, ∑ l : Option (Fin n),
    ‖pairAmp (S.probe i) (scalar (DS.translate a (l.elim w d)))‖ ^ 4
  let C (i : ℕ) := (S.count : ℝ)^2 * (4 : ℝ)^i * ((n : ℝ) + 1)^4
  have hR : 0 < R := by
    have hr : 0 < r j := by unfold r; positivity
    linarith [ha.2]
  have hw : Amplitude w := amplitude_native hR j hy
  have hd (i : Fin n) : Amplitude (d i) := amplitude_native_direction hR j (hv i).1
  have hPlane : z = fun p => w + ∑ i, p i • d i :=
    funext (nativePlane_eq_affine R j y v)
  obtain ⟨hWi, _, hMoment, hWJet⟩ := native_probePower_sq_explicit_price S hR hy (fun i => (hv i).1)
  have hu : ContDiff ℝ k u := (native_stage_jets x b ha hη hy hv hMean hMargin he k).1
  obtain ⟨D, hD⟩ := survivorError_local_jet_price x.F M cap hu
  let weight (p : (Fin n → ℝ) × Space3) := probePower S.probe (DS.translate p.2 (z p.1)) ^ 2
  let error (p : (Fin n → ℝ) × Space3) := survivorError x.F cap M (u p.1) (L • p.2)
  let D₀ (m : ℕ) := 2 * ‖M‖ * (∑ l ∈ Finset.range (m + 1), (m.choose l : ℝ) *
    (A l * A (m-l))) * Real.exp (-(R / 128))
  have hWeight : ContDiff ℝ k weight := by
    simpa only [weight, hPlane, NativeStageDifferentiation.outerPower] using
      (affine_outerPower_contDiff S hw hd k).pow 2
  have hCentre (i : ℕ) (a : Space3) :
      ‖iteratedFDeriv ℝ i (fun q => error (q, a)) 0‖ ≤ D₀ i :=
    survivorError_native_jet x b ha hη hy hv hMean hMargin he hHeadroom i M (L • a)
  have hParam (a : Space3) : ContDiff ℝ k (fun p => error (p, a)) :=
    survivorError_parameter_contDiff x.F M cap hu (L • a)
  have hMeas (p : Fin n → ℝ) : Measurable (fun a => error (p, a)) :=
    ((survivorError_value_continuous x.F M cap (u p)).comp (continuous_const_smul L)).measurable
  have hJ := normalized_weighted_jet_le (L := 1) one_pos k hWeight hParam hMeas isOpen_ball
    (mem_ball_self zero_lt_one) (W := fun i a => C i * W a) (D := D) (D₀ := D₀)
    (fun i _ => hWi.const_mul (C i))
    (fun i _ p hp a => hWJet i p (ball_subset_closedBall hp) a)
    (fun i hi p hp a => hD i hi p hp (L • a)) (fun i _ => hCentre i)
  have hBound :
      ‖iteratedFDeriv ℝ k (fun p => ∫ a : Space3,
        probePower S.probe (DS.translate a (z p))^2 * survivorError x.F cap M (u p) (L • a)) 0‖ ≤
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ((C i * ∫ a, W a) * D₀ (k-i)) := by
    simpa only [one_smul, one_pow, inv_one, one_mul, integral_const_mul, weight, error] using hJ
  refine hBound.trans (Finset.sum_le_sum fun i _ => ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ ((norm_nonneg _).trans (hCentre (k-i) 0))
  have hC : 0 ≤ C i := by dsimp only [C]; positivity
  refine (mul_le_mul_of_nonneg_left hMoment hC).trans_eq ?_
  simp only [C, native_probe_fourth_moment_price]
  ring

/-- On the actual sharp two-leg realization, the difference from the
uncapped translated physical integral has rapid jets uniformly over
eligible centres and active stages. Only the product of the middle norm
and the explicit outer quartic price needs a polynomial bound. -/
theorem weighted_native_diagonal_difference_jet_rapid {c : Constants} (x : Realized c) (b : Plateau)
    {s : Schedule} (S : ∀ j, Stage s j) {n : ℕ} (v : Fin n → Amp) (hv : ∀ i, Annular (v i))
    (centres : ℝ → Set Amp) (M : ℕ → Op x.H)
    (A : ∀ j, RegularCutPairAnalysis x.H (Fin (S j).count))
    (hRealizes : ∀ᶠ R : ℝ in atTop, ∀ j, active R j →
      CountPairRealizes (NativeAntiWickOperator.sectors x.F) (x.F.number.P (Iic ((r j)^3))) (r j)
        (fun i => dilate (length c (r j)) ((S j).probe i)) (A j))
    {C q : ℝ}
    (hPrice : ∀ᶠ R : ℝ in atTop, ∀ y ∈ centres R, ∀ j, active R j →
      ‖M j‖ * native_probe_fourth_moment_price (S j) R y v ≤ C * R ^ q)
    (hCentres : ∀ᶠ R : ℝ in atTop, ∀ y ∈ centres R, ∀ j, active R j →
      Amplitude (toAmp units y) ∧ ∃ η > (0 : ℝ),
        rawMean x.F.number (nativeVector (x := x) j (native R j y)) ≤
          (r j)^2 * (b.edge j - η) ∧ b.edge j ≤ r j * η^2)
    (k : ℕ) (p : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ y ∈ centres R, ∀ j, active R j →
      let z := nativePlane R j y v
      let u := fun t => nativeVector (x := x) j (z t)
      let F := NativeAntiWickOperator.sectors x.F
      let L := length c (r j)
      let U := spatialTranslation F c.hbar
      let Z := (L ^ 3)⁻¹ • fractionPairOperator (M j) U (spatialTranslation_cont F c.hbar) (A j)
      ‖iteratedFDeriv ℝ k (fun t => (ev (u t) Z).re -
        ∫ a : Space3, probePower (S j).probe (DS.translate a (z t)) ^ 2 *
          (ev (U (L • a) (u t)) (M j)).re) 0‖ ≤ R ^ (-p) := by
  let D := dirPrice v
  let K := (2 : ℝ)^k
  let B := 2 * max 0 C * (4 : ℝ)^k * K^2 * Real.exp 1
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hK : 0 < K := by dsimp only [K]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hRapid : ∀ᶠ R : ℝ in atTop, ∀ m ∈ Finset.range (k + 1), ∀ j, active R j →
      B * R ^ q * jetPrice m (r j) D * Real.exp (-(R / 128)) ≤ R ^ (-p) := by
    exact (Filter.eventually_all_finset _).2 fun m _ => jetPrice_exp_rapid hD hB m q p
  filter_upwards [hRealizes, hPrice, hCentres, active_edge_eventually b, native_sharp_headroom_eventually b,
    eventually_gt_atTop (0 : ℝ), hRapid] with R hReal hP hY he hHead hR hDecay y hy j ha
  obtain ⟨hAmp, η, hη, hMean, hMargin⟩ := hY y hy j ha
  have hr : 0 ≤ r j := by unfold r; positivity
  let Q := native_probe_fourth_moment_price (S j) R y v
  let e := Real.exp (-(R / 128))
  have hQ : 0 ≤ Q := native_probe_fourth_moment_price_nonneg (S j) R y v
  have hProd : ‖M j‖ * Q ≤ max 0 C * R ^ q :=
    (hP y hy j ha).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hR.le _))
  have hJet (m : ℕ) : 0 ≤ jetPrice m (r j) D := by unfold jetPrice; positivity
  dsimp only
  rw [((native_diagonal_difference_germ x (S j) ha hAmp hv (M j) (hReal j ha)).iteratedFDeriv
    (𝕜 := ℝ) k).eq_of_nhds]
  refine (weighted_native_survivor_jet_explicit x b (S j) ha hη hAmp hv hMean hMargin (he j ha)
    (hHead j ha) k (M j)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (R ^ (-p) / K) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      let m := k - i
      let T := ∑ l ∈ Finset.range (m + 1), (m.choose l : ℝ) *
        (jetPrice l (r j) D * jetPrice (m-l) (r j) D)
      have hm : m ≤ k := Nat.sub_le _ _
      have hT : 0 ≤ T := Finset.sum_nonneg fun l _ => mul_nonneg (by positivity) (mul_nonneg (hJet _) (hJet _))
      have hSum : T ≤ K * Real.exp 1 * jetPrice m (r j) D := by
        refine (jetPrice_sum_le m hr hD).trans ?_
        rw [mul_assoc K]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hm)
          (mul_nonneg (Real.exp_nonneg 1) (hJet m))
      have hFour : (4 : ℝ)^i ≤ (4 : ℝ)^k := pow_le_pow_right₀ (by norm_num) hi'
      have hScaled : ((4 : ℝ)^i * Q) * (2 * ‖M j‖ * T * e) * K ≤
          B * R ^ q * jetPrice m (r j) D * e := by
        calc
          _ = ((4 : ℝ)^i * (‖M j‖ * Q) * T) * (2 * e * K) := by ring
          _ ≤ ((4 : ℝ)^k * (max 0 C * R ^ q) * (K * Real.exp 1 * jetPrice m (r j) D)) *
              (2 * e * K) := by
            apply mul_le_mul_of_nonneg_right _ (by dsimp only [e]; positivity)
            apply mul_le_mul (mul_le_mul hFour hProd (mul_nonneg (norm_nonneg _) hQ) (by positivity))
              hSum hT
            positivity
          _ = _ := by dsimp only [B]; ring
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (le_div_iff₀ hK).2
      exact hScaled.trans (hDecay m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) j ha)
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      change K * (R ^ (-p) / K) = R ^ (-p)
      field_simp [hK.ne']

end QG.Scalar.Geometry.NativeFractionSurvivorJets
