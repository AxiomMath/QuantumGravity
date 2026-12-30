import QG.ScalarModel.Amplitudes
import QG.Scalar.Fields.Newton.Cubic.NewtonCenterIdentity

/-! Sum a ninth-power shell norm bound at the frozen momentum weights. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Measurements.Stations

open ScalarModel Boson
open private newton_normAmp_sq_integral from QG.Scalar.Fields.Newton.Cubic.NewtonCenterIdentity

set_option autoImplicit false

private theorem stationWaveGraph_sq_nonneg (f : Amp) (p : Space3) : 0 ≤ ScalarModel.sq f p :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private theorem stationWaveGraph_mask {f : Amp} (hf : Amplitude f)
    {S : Set Space3} (hS : MeasurableSet S) :
    (∫⁻ p in S, ENNReal.ofReal (ScalarModel.sq f p)) = ENNReal.ofReal (normAmp (S.indicator f)^2) := by
  classical
  have hsq : ScalarModel.sq (S.indicator f) = S.indicator (ScalarModel.sq f) := by
    funext p
    by_cases hp : p ∈ S <;> simp [hp, ScalarModel.sq]
  have hint : Integrable (ScalarModel.sq f) volume :=
    integrable_finsetSum _ fun i _ => (hf.1 i).integrable_norm_pow (by decide)
  have hnonneg : 0 ≤ᵐ[volume] S.indicator (ScalarModel.sq f) := by
    filter_upwards [] with p
    by_cases hp : p ∈ S
    · simpa only [Pi.zero_apply, indicator_of_mem hp] using stationWaveGraph_sq_nonneg f p
    · simp [hp]
  rw [newton_normAmp_sq_integral, hsq,
    ofReal_integral_eq_lintegral_ofReal (hint.indicator hS) hnonneg, ← lintegral_indicator hS]
  apply lintegral_congr
  intro p
  by_cases hp : p ∈ S <;> simp [hp]

private theorem stationWaveGraph_dyadic {N w : ℝ} (hN : 0 < N) (hw : N ≤ w) :
    ∃ k : ℕ, N*2^k ≤ w ∧ w < 2*(N*2^k) := by
  obtain ⟨k, hlo, hhi⟩ :=
    exists_nat_pow_near (show 1 ≤ w/N from (le_div_iff₀ hN).2 (by simpa using hw))
      (by norm_num : (1 : ℝ) < 2)
  refine ⟨k, ?_, ?_⟩
  · simpa only [mul_comm N] using (le_div_iff₀ hN).1 hlo
  · exact ((div_lt_iff₀ hN).1 hhi).trans_eq (by rw [pow_succ]; ring)

private theorem stationWaveGraph_geom {N B Q : ℝ} (hN : 0 < N) (hB : 0 ≤ B) (hQ : 0 ≤ Q)
    {j : ℕ} (hj : j ≤ 8) (k : ℕ) :
    let H := N*2^k
    (2*H)^(2*j) * (B*(N/H)^18*Q) ≤ (2:ℝ)^16*B*N^(2*j)*Q*(1/4:ℝ)^k := by
  intro H
  let x := (2:ℝ)^k
  have hx : 1 ≤ x := one_le_pow₀ (by norm_num)
  have hxp : 0 < x := zero_lt_one.trans_le hx
  have hScale : (2*H)^(2*j) ≤ (2:ℝ)^16*N^(2*j)*x^16 := by
    calc
      _ = (2:ℝ)^(2*j)*N^(2*j)*x^(2*j) := by
        change (2*(N*x))^(2*j) = _
        rw [← mul_assoc, mul_pow, mul_pow (2:ℝ) N]
      _ ≤ _ := mul_le_mul
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (pow_nonneg hN.le _))
        (pow_le_pow_right₀ hx (by omega)) (pow_nonneg hxp.le _) (by positivity)
  have hRatio : N/H = x⁻¹ := by
    change N/(N*x) = x⁻¹
    field_simp [hN.ne', hxp.ne']
  have hGeo : x^16 * (x⁻¹)^18 = (1/4:ℝ)^k := by
    calc
      _ = (x^2)⁻¹ := by
        field_simp [hxp.ne']
      _ = (((2:ℝ)^2)⁻¹)^k := by
        change (((2:ℝ)^k)^2)⁻¹ = _
        rw [← pow_mul, Nat.mul_comm k 2, pow_mul, inv_pow]
      _ = _ := by norm_num
  rw [hRatio]
  calc
    _ ≤ ((2:ℝ)^16*N^(2*j)*x^16) * (B*(x⁻¹)^18*Q) :=
      mul_le_mul_of_nonneg_right hScale (by positivity)
    _ = ((2:ℝ)^16*B*N^(2*j)*Q) * (x^16*(x⁻¹)^18) := by ring
    _ = _ := by rw [hGeo]

/-- A ninth-order norm tail on dyadic shells supplies the full weighted
amplitude graph at all integer orders through eight. -/
theorem stationWaveGraph {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C > (0:ℝ), ∀ {N Q b : ℝ}, 1 ≤ N → 0 ≤ Q → 0 ≤ b → ∀ {f : Amp}, Amplitude f →
      normAmp f ≤ A * Real.sqrt Q →
      (∀ H : ℝ, N ≤ H →
        normAmp ({p : Space3 | H ≤ 1+b*‖p‖ ∧ 1+b*‖p‖ < 2*H}.indicator f)^2 ≤
          B * (N/H)^18 * Q) →
      ∀ j : ℕ, j ≤ 8 → let g := weightedAmp f fun p => (1+b*‖p‖)^j
        Amplitude g ∧ normAmp g ≤ C*N^j*Real.sqrt Q := by
  classical
  let K : ℝ := A^2 + (2:ℝ)^16*B*(4/3)
  have hK : 0 ≤ K := add_nonneg (pow_nonneg hA _) (by positivity)
  refine ⟨Real.sqrt K + 1, by positivity, ?_⟩
  intro N Q b hN hQ hb f hf hNorm hShell j hj g
  have hNp : 0 < N := zero_lt_one.trans_le hN
  let W (p : Space3) : ℝ := 1+b*‖p‖
  have hW (p : Space3) : 0 ≤ W p := by dsimp [W]; positivity
  have hWm : Measurable W := measurable_const.add (measurable_const.mul measurable_norm)
  let D := fun p => ENNReal.ofReal (ScalarModel.sq f p)
  let F := fun p => ENNReal.ofReal (ScalarModel.sq g p)
  have hWeight (p : Space3) : ScalarModel.sq g p = W p^(2*j) * ScalarModel.sq f p := by
    simp only [g, ScalarModel.sq, weightedAmp, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
      show (1+b*‖p‖) = W p from rfl, abs_of_nonneg (pow_nonneg (hW p) j),
      mul_pow, ← pow_mul, Nat.mul_comm j 2, Finset.mul_sum]
  have hLocal (S : Set Space3) (hS : MeasurableSet S) {R : ℝ}
      (hR : ∀ p ∈ S, W p ≤ R) :
      (∫⁻ p in S, F p) ≤ ENNReal.ofReal (R^(2*j)) * ∫⁻ p in S, D p := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' hS
    intro p hp
    dsimp only [F, D]
    rw [hWeight, ENNReal.ofReal_mul (pow_nonneg (hW p) _)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (hW p) (hR p hp) _)) le_rfl
  have hWhole : (∫⁻ p, D p) = ENNReal.ofReal (normAmp f ^ 2) := by
    simpa [D] using stationWaveGraph_mask hf (S := univ) MeasurableSet.univ
  let S : Set Space3 := {p | W p < N}
  let H (k : ℕ) : ℝ := N*2^k
  let T (k : ℕ) : Set Space3 := {p | H k ≤ W p ∧ W p < 2*H k}
  have hS : MeasurableSet S := measurableSet_lt hWm measurable_const
  have hT (k : ℕ) : MeasurableSet (T k) :=
    (measurableSet_le measurable_const hWm).inter (measurableSet_lt hWm measurable_const)
  have hCover : S ∪ ⋃ k, T k = univ := by
    apply eq_univ_of_forall
    intro p
    by_cases hp : W p < N
    · exact Or.inl hp
    · obtain ⟨k, hk⟩ := stationWaveGraph_dyadic hNp (le_of_not_gt hp)
      exact Or.inr (mem_iUnion.mpr ⟨k, hk⟩)
  have hLow : (∫⁻ p in S, F p) ≤ ENNReal.ofReal (A^2*N^(2*j)*Q) := by
    refine (hLocal S hS (fun _ hp => (show W _ < N from hp).le)).trans ?_
    calc
      _ ≤ ENNReal.ofReal (N^(2*j)) * ∫⁻ p, D p :=
        mul_le_mul' le_rfl (setLIntegral_le_lintegral S _)
      _ = ENNReal.ofReal (N^(2*j) * normAmp f^2) := by
        rw [hWhole, ENNReal.ofReal_mul (pow_nonneg hNp.le _)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        have hSq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hNorm 2
        rw [mul_pow, Real.sq_sqrt hQ] at hSq
        exact (mul_le_mul_of_nonneg_left hSq (pow_nonneg hNp.le _)).trans_eq (by ring))
  let M : ℝ := (2:ℝ)^16*B*N^(2*j)*Q
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hHigh (k : ℕ) : (∫⁻ p in T k, F p) ≤ ENNReal.ofReal (M*(1/4:ℝ)^k) := by
    have hHN : N ≤ H k := le_mul_of_one_le_right hNp.le (one_le_pow₀ (by norm_num))
    have hHp : 0 < H k := hNp.trans_le hHN
    refine (hLocal (T k) (hT k) (fun _ hp => hp.2.le)).trans ?_
    rw [show (∫⁻ p in T k, D p) = ENNReal.ofReal (normAmp ((T k).indicator f)^2)
      from stationWaveGraph_mask hf (hT k)]
    rw [← ENNReal.ofReal_mul (pow_nonneg (mul_nonneg (by norm_num) hHp.le) _)]
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_left (hShell (H k) hHN)
      (pow_nonneg (mul_nonneg (by norm_num) hHp.le) _)).trans (stationWaveGraph_geom hNp hB hQ hj k)
  have hQuarter₀ : (0:ℝ) ≤ 1/4 := by norm_num
  have hQuarter₁ : (1/4:ℝ) < 1 := by norm_num
  have hGeo := (hasSum_geometric_of_lt_one hQuarter₀ hQuarter₁).mul_left M
  have hTotal : (∫⁻ p, F p) ≤ ENNReal.ofReal (K*N^(2*j)*Q) := by
    calc
      _ = ∫⁻ p in S ∪ ⋃ k, T k, F p := by rw [hCover, Measure.restrict_univ]
      _ ≤ (∫⁻ p in S, F p) + ∫⁻ p in ⋃ k, T k, F p := lintegral_union_le _ _ _
      _ ≤ ENNReal.ofReal (A^2*N^(2*j)*Q) + ∑' k : ℕ, ENNReal.ofReal (M*(1/4:ℝ)^k) :=
        add_le_add hLow ((lintegral_iUnion_le T F).trans (ENNReal.tsum_le_tsum hHigh))
      _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg hM (pow_nonneg hQuarter₀ k))
          hGeo.summable, hGeo.tsum_eq, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        norm_num [K, M]
        ring
  have hgm (i : Component) : AEStronglyMeasurable (fun p => g p i) volume := by
    change AEStronglyMeasurable (fun p => W p^j • f p i) volume
    exact ((hWm.pow_const j).aestronglyMeasurable.smul (hf.1 i).aestronglyMeasurable)
  have hSqMeas : AEStronglyMeasurable (ScalarModel.sq g) volume := by
    exact Finset.aestronglyMeasurable_fun_sum _ (fun i _ => (hgm i).norm.pow 2)
  have hSqNonneg : 0 ≤ᵐ[volume] ScalarModel.sq g := ae_of_all _ (stationWaveGraph_sq_nonneg g)
  have hSqInt : Integrable (ScalarModel.sq g) volume :=
    ⟨hSqMeas, (hasFiniteIntegral_iff_ofReal hSqNonneg).2 (hTotal.trans_lt ENNReal.ofReal_lt_top)⟩
  constructor
  · refine ⟨fun i => (memLp_two_iff_integrable_sq_norm (hgm i)).2 ?_, ?_⟩
    · apply hSqInt.mono' ((hgm i).norm.pow 2)
      exact ae_of_all _ fun p => by
        change ‖‖g p i‖^2‖ ≤ ScalarModel.sq g p
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact Finset.single_le_sum (fun a _ => sq_nonneg ‖g p a‖) (Finset.mem_univ i)
    · exact hf.2.mono fun p hp => screen_smul ((W p^j : ℝ) : ℂ) hp
  · have hSqBound := ENNReal.toReal_mono ENNReal.ofReal_ne_top hTotal
    rw [ENNReal.toReal_ofReal (by positivity), ← integral_eq_lintegral_of_nonneg_ae hSqNonneg hSqMeas,
      ← newton_normAmp_sq_integral] at hSqBound
    have hBound : normAmp g ≤ Real.sqrt K*N^j*Real.sqrt Q := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt hK, Real.sq_sqrt hQ, ← pow_mul, Nat.mul_comm j 2]
      exact hSqBound
    exact hBound.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (pow_nonneg hNp.le _))
      (Real.sqrt_nonneg _))

end QG.Scalar.Measurements.Stations
