import QG.Canonical.RadialDelay
import QG.Scalar.Fields.Newton.Profiles.NewtonColourCharge
import QG.Scalar.Fields.Newton.Profiles.NewtonColourPlateau

/-! The two occupation factors are one on the opening shells with small square sum. -/

noncomputable section

open Filter
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Recognition
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

private theorem opening_charge_le_squares (c : Constants) (B t : ℝ) {n : ℕ} (k : Shell n) :
    (newtonColourCharge c B t).value n k ≤ ∑ i, frequency c (k i)^2 := by
  simp only [newtonColourCharge]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs
  · exact min_le_left _ _
  · exact sq_nonneg _

private theorem opening_log_power_bound {η : ℝ} (hη : 0 < η) :
    ∀ᶠ s : ℝ in atTop, ∀ j : ℝ, 3 ≤ j → j ≤ 1 + Real.log (1 + s) →
      j^33 / s^(1/2 : ℝ) ≤ η := by
  let M : ℝ := 2 * 2^33
  have hM : 0 < M := by dsimp only [M]; positivity
  have hShift : Tendsto (fun s : ℝ => 1 + s) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 tendsto_id
  have hSmall := (isLittleO_log_rpow_rpow_atTop 33 (s := 1/2) (by norm_num)).bound
    (div_pos hη hM)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hShift.eventually hSmall] with s hs hSmall
  intro j hj hjLog
  have hs₀ := zero_lt_one.trans_le hs
  have hLog : 0 ≤ Real.log (1 + s) := by linarith only [hj, hjLog]
  have hPow : Real.log (1 + s)^33 ≤ η / M * (1 + s)^(1/2 : ℝ) := by
    simpa only [Real.rpow_ofNat, Real.norm_of_nonneg (pow_nonneg hLog 33),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + s) (1/2 : ℝ))] using hSmall
  have hHalf : (1 + s)^(1/2 : ℝ) ≤ 2 * s^(1/2 : ℝ) := calc
    _ ≤ (2 * s)^(1/2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith only [hs]) (by norm_num)
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hs₀.le]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hs₀.le _)
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (1/2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hs₀ _)).mpr
  calc
    j^33 ≤ (2 * Real.log (1 + s))^33 :=
      pow_le_pow_left₀ (by linarith only [hj]) (by linarith only [hj, hjLog]) _
    _ = (2 : ℝ)^33 * Real.log (1 + s)^33 := mul_pow _ _ _
    _ ≤ (2 : ℝ)^33 * (η / M * (1 + s)^(1/2 : ℝ)) := mul_le_mul_of_nonneg_left hPow (by positivity)
    _ ≤ (2 : ℝ)^33 * (η / M * (2 * s^(1/2 : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHalf (div_nonneg hη.le hM.le)) (by positivity)
    _ = (η / M * M) * s^(1/2 : ℝ) := by dsimp only [M]; ring
    _ = _ := by rw [div_mul_cancel₀ _ hM.ne']

/-- Both factors of the colour cut are on their plateau under the opening energy
and square-frequency bounds, uniformly over the charge cutoff and shell. -/
theorem opening_small_profile (c : Constants) (W : Windows) {δ a K : ℝ}
    (hδ : 0 < δ) (ha : 0 < a) (hK : 0 < K) :
    ∀ᶠ L : ℝ in atTop, ∀ B s j : ℝ, L^(2/3 : ℝ) ≤ s → 3 ≤ j →
      j ≤ 1 + Real.log (1 + s) → (s ≤ L^5 → j ≤ (W.stage (L^5) : ℝ)) →
      ∀ {n : ℕ} (k : Shell n), Canonical.RadialDelay.energy c k ≤ L^2 →
        (∑ i, frequency c (k i)^2) ≤ K * (W.stage (L^5) : ℝ)^(-5/8 : ℝ) →
        newtonColourCut δ a j ((newtonColourCharge c B (1/s)).value n k)
          ((newtonColourCharge c B (j^32/s)).value n k) = 1 := by
  let η := min (δ^2 / a) (δ^2 / 4)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hStage : Tendsto (fun L : ℝ => (W.stage (L^5) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (W.unbounded.comp (tendsto_pow_atTop (by decide : (5 : ℕ) ≠ 0)))
  have hDecay : Tendsto (fun L : ℝ => K * (W.stage (L^5) : ℝ)^(-1/8 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero, neg_div] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/8)).comp hStage).const_mul K
  obtain ⟨s₀, hLog⟩ := eventually_atTop.mp (opening_log_power_bound hη)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hDecay.eventually_le_const hη,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2/3)).eventually_ge_atTop s₀]
    with L hL hSmall hStart
  intro B s j hs hj hjLog hStageBound n k hEnergy hSquares
  have hL₀ := zero_lt_one.trans_le hL
  have hs₀ := (Real.rpow_pos_of_pos hL₀ (2/3 : ℝ)).trans_le hs
  have hj₁ : 1 < j := (by norm_num : (1 : ℝ) < 3).trans_le hj
  have hj₀ := zero_lt_one.trans hj₁
  have hjHalf := Real.rpow_pos_of_pos hj₀ (1/2 : ℝ)
  let q := (newtonColourCharge c B (1/s)).value n k
  let y := (newtonColourCharge c B (j^32/s)).value n k
  let E := Canonical.RadialDelay.energy c k
  have hE₀ : 0 ≤ E := by
    simp only [E, Canonical.RadialDelay.energy, freeTotal_div_mass, sumEnergy, id_eq]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg (k i))
  obtain ⟨hq₀, hq⟩ := newtonColourCharge_bound c B (one_div_nonneg.mpr hs₀.le) n k
  obtain ⟨hy₀, hy⟩ := newtonColourCharge_bound c B (div_nonneg (pow_nonneg hj₀.le _) hs₀.le) n k
  have hCommon : ∃ T : ℝ, q ≤ T ∧ y ≤ T ∧ j^(1/2 : ℝ) * T ≤ η := by
    by_cases hNear : s ≤ L^5
    · let J := (W.stage (L^5) : ℝ)
      have hJ : j ≤ J := hStageBound hNear
      have hJ₀ := hj₀.trans_le hJ
      refine ⟨K * J^(-5/8 : ℝ), (opening_charge_le_squares c B _ k).trans hSquares,
        (opening_charge_le_squares c B _ k).trans hSquares, ?_⟩
      calc
        _ ≤ J^(1/2 : ℝ) * (K * J^(-5/8 : ℝ)) := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hj₀.le hJ (by norm_num)) (mul_nonneg hK.le (Real.rpow_nonneg hJ₀.le _))
        _ = K * J^(-1/8 : ℝ) := by
          rw [show J^(1/2 : ℝ) * (K * J^(-5/8 : ℝ)) =
            K * (J^(1/2 : ℝ) * J^(-5/8 : ℝ)) by ring, ← Real.rpow_add hJ₀]
          norm_num
        _ ≤ η := hSmall
    · have hE : E ≤ s^(1/2 : ℝ) := calc
        _ ≤ L^2 := hEnergy
        _ ≤ (L^5)^(1/2 : ℝ) := by
          rw [← Real.rpow_natCast L 2, ← Real.rpow_natCast L 5, ← Real.rpow_mul hL₀.le]
          exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
        _ ≤ _ := Real.rpow_le_rpow (pow_nonneg hL₀.le _) (le_of_lt (lt_of_not_ge hNear)) (by norm_num)
      have hCap : 1 / s ≤ j^32 / s :=
        div_le_div_of_nonneg_right (one_le_pow₀ hj₁.le) hs₀.le
      refine ⟨(j^32/s) * E, hq.trans (mul_le_mul_of_nonneg_right hCap hE₀), hy, ?_⟩
      have hjPower : j^(1/2 : ℝ) ≤ j :=
        (Real.rpow_le_rpow_of_exponent_le hj₁.le (by norm_num : (1/2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one j)
      calc
        _ ≤ j * ((j^32/s) * s^(1/2 : ℝ)) :=
          mul_le_mul hjPower (mul_le_mul_of_nonneg_left hE (div_nonneg (pow_nonneg hj₀.le _) hs₀.le))
            (mul_nonneg (div_nonneg (pow_nonneg hj₀.le _) hs₀.le) hE₀) hj₀.le
        _ = j^33 / s^(1/2 : ℝ) := by
          field_simp
          rw [pow_two, ← Real.rpow_add hs₀, show (1/2 + 1/2 : ℝ) = 1 by norm_num, Real.rpow_one]
        _ ≤ η := hLog s (hStart.trans hs) j hj hjLog
  obtain ⟨T, hqT, hyT, hT⟩ := hCommon
  apply newtonColourCut_one δ a j q y hδ ha hj₁ hq₀
  · rw [show (-1/2 : ℝ) = -(1/2) by norm_num, Real.rpow_neg hj₀.le, ← div_eq_mul_inv]
    apply (le_div_iff₀ hjHalf).mpr
    calc
      a * q * j^(1/2 : ℝ) = a * (j^(1/2 : ℝ) * q) := by ring
      _ ≤ a * η := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hqT hjHalf.le).trans hT) ha.le
      _ ≤ δ^2 := by
        rw [mul_comm a, ← le_div_iff₀ ha]
        exact min_le_left _ _
  · calc
      j^(1/64 : ℝ) * y ≤ j^(1/2 : ℝ) * y := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hj₁.le (by norm_num)) hy₀
      _ ≤ η := (mul_le_mul_of_nonneg_left hyT hjHalf.le).trans hT
      _ ≤ δ^2 / 4 := min_le_right _ _

end QG.Scalar.Dynamics.Einstein
