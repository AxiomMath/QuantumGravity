import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Selection of the energy ceiling and reciprocal probe scale. -/

noncomputable section

open Filter Asymptotics
open scoped Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem stationWickScale_const_bigO (a : ℝ) (n : ℕ) :
    (fun _ : ℝ => a) =O[atTop] (fun L => Real.log L ^ n) := by
  refine IsBigO.of_bound ‖a‖ ?_
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with L hL
  rw [Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hL) _)]
  exact le_mul_of_one_le_right (norm_nonneg a) (one_le_pow₀ hL)

private theorem stationWickScale_log_bigO :
    (fun L : ℝ => 1 + Real.log (2 + 2 * L)) =O[atTop] Real.log := by
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine IsBigO.of_bound (2 + Real.log 4) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with L hL hw
  have hL' := zero_lt_one.trans_le hL
  rw [Real.norm_of_nonneg (add_nonneg zero_le_one (Real.log_nonneg (by linarith))),
    Real.norm_of_nonneg (zero_le_one.trans hw)]
  calc
    _ ≤ 1 + Real.log (4 * L) := by
      rw [add_le_add_iff_left]
      exact Real.log_le_log (by linarith only [hL]) (by linarith only [hL])
    _ = 1 + Real.log 4 + Real.log L := by
      rw [Real.log_mul (by norm_num) hL'.ne', add_assoc]
    _ ≤ _ := by
      nlinarith only [mul_nonneg (add_nonneg zero_le_one h4) (sub_nonneg.mpr hw)]

private theorem stationWickScale_sqrt_bigO :
    (fun L : ℝ => Real.sqrt ((1 + Real.log L) ^ 7)) =O[atTop] (fun L => Real.log L ^ 4) := by
  have hlog : (fun L : ℝ => 1 + Real.log L) =O[atTop] Real.log := by
    have h1 : (fun _ : ℝ => (1 : ℝ)) =O[atTop] Real.log := by
      simpa only [pow_one] using stationWickScale_const_bigO 1 1
    exact h1.add (isBigO_refl Real.log atTop)
  refine (IsBigO.of_bound' (g := fun L : ℝ => (1 + Real.log L) ^ 4) ?_).trans (hlog.pow 4)
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with L hL
  have hw : 1 ≤ 1 + Real.log L := le_add_of_nonneg_right (zero_le_one.trans hL)
  have hw₀ : 0 ≤ 1 + Real.log L := zero_le_one.trans hw
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (pow_nonneg hw₀ _)]
  exact Real.sqrt_le_iff.mpr ⟨pow_nonneg hw₀ _, by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hw (by decide)⟩

/-- For every sufficiently large dilation, the probe scale makes the
endpoint and commutation estimates fit the common tolerance. -/
theorem stationWickScale (h M C H K : ℝ) (m : ℕ) (δ : ℝ)
    (hh : 0 < h) (hM : 0 < M) (hC : 0 < C) (hH : 0 < H) (hK : 0 ≤ K) (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop,
      let T := M * (1 + Real.log (2 + 2 * L)) ^ 2
      let D := C * Real.sqrt ((1 + Real.log L) ^ 7) / L * (1 + T / h) ^ 3 * (1 + T) ^ 3
      let B := K * (1 + T) ^ m + 1
      1 ≤ T ∧ h⁻¹ * D ≤ 1 ∧ ∃ t > (0 : ℝ),
        let U := t⁻¹ * Real.sqrt B
        6 * H * (t * K * Real.sqrt B) + h⁻¹ * D * (U + U ^ 2 + U ^ 3) ≤ δ := by
  let T (L : ℝ) := M * (1 + Real.log (2 + 2 * L)) ^ 2
  let D (L : ℝ) :=
    C * Real.sqrt ((1 + Real.log L) ^ 7) / L * (1 + T L / h) ^ 3 * (1 + T L) ^ 3
  let B (L : ℝ) := K * (1 + T L) ^ m + 1
  let q := δ / (12 * H * (K + 1))
  have hq : 0 < q := by dsimp [q]; positivity
  have hT : T =O[atTop] (fun L => Real.log L ^ 2) :=
    (stationWickScale_log_bigO.pow 2).const_mul_left M
  have hT₁ : (fun L => 1 + T L) =O[atTop] (fun L => Real.log L ^ 2) :=
    (stationWickScale_const_bigO 1 2).add hT
  have hTh : (fun L => 1 + T L / h) =O[atTop] (fun L => Real.log L ^ 2) := by
    simpa only [div_eq_inv_mul] using
      (stationWickScale_const_bigO 1 2).add (hT.const_mul_left h⁻¹)
  have hB : B =O[atTop] (fun L => Real.log L ^ (2 * m)) := by
    have hPow : (fun L => (1 + T L) ^ m) =O[atTop] (fun L => Real.log L ^ (2 * m)) := by
      simpa only [← pow_mul] using hT₁.pow m
    exact (hPow.const_mul_left K).add (stationWickScale_const_bigO 1 (2 * m))
  have hU : (fun L => 1 + q⁻¹ * B L) =O[atTop] (fun L => Real.log L ^ (2 * m)) :=
    (stationWickScale_const_bigO 1 (2 * m)).add (hB.const_mul_left q⁻¹)
  let S (L : ℝ) := h⁻¹ * (C * Real.sqrt ((1 + Real.log L) ^ 7) *
    (1 + T L / h) ^ 3 * (1 + T L) ^ 3 * (1 + q⁻¹ * B L) ^ 3)
  have hS : S =O[atTop] (fun L => Real.log L ^ (4 + 2 * 3 + 2 * 3 + (2 * m) * 3)) := by
    simpa only [S, ← pow_mul, ← pow_add] using
      (((((stationWickScale_sqrt_bigO.const_mul_left C).mul (hTh.pow 3)).mul (hT₁.pow 3)).mul
        (hU.pow 3)).const_mul_left h⁻¹)
  have hRate : Tendsto (fun L => h⁻¹ * D L * (1 + q⁻¹ * B L) ^ 3) atTop (𝓝 0) := by
    refine (hS.trans_isLittleO Real.isLittleO_pow_log_id_atTop).tendsto_div_nhds_zero.congr
      (fun L => ?_)
    simp only [S, D, id_eq, div_eq_mul_inv]
    ac_rfl
  change ∀ᶠ L : ℝ in atTop, 1 ≤ T L ∧ h⁻¹ * D L ≤ 1 ∧ ∃ t > (0 : ℝ),
    let U := t⁻¹ * Real.sqrt (B L)
    6 * H * (t * K * Real.sqrt (B L)) + h⁻¹ * D L * (U + U ^ 2 + U ^ 3) ≤ δ
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (Real.sqrt M⁻¹),
    hRate.eventually_le_const (lt_min zero_lt_one (half_pos hδ))] with L hL hLog hSmall
  have hL' := zero_lt_one.trans_le hL
  have hTlarge : 1 ≤ T L := by
    have hle : Real.sqrt M⁻¹ ≤ 1 + Real.log (2 + 2 * L) :=
      hLog.trans ((Real.log_le_log hL' (by linarith)).trans (le_add_of_nonneg_left zero_le_one))
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rw [Real.sq_sqrt (inv_nonneg.mpr hM.le)] at hsq
    simpa only [T, mul_inv_cancel₀ hM.ne'] using mul_le_mul_of_nonneg_left hsq hM.le
  have hD₀ : 0 ≤ h⁻¹ * D L := by dsimp only [D]; positivity
  have hB₀ : 0 < B L := by dsimp only [B]; positivity
  have hU₀ : 0 ≤ q⁻¹ * B L := by positivity
  have hOne : 1 ≤ (1 + q⁻¹ * B L) ^ 3 :=
    one_le_pow₀ (le_add_of_nonneg_right hU₀)
  have hDsmall : h⁻¹ * D L ≤ 1 := calc
    _ ≤ h⁻¹ * D L * (1 + q⁻¹ * B L) ^ 3 := le_mul_of_one_le_right hD₀ hOne
    _ ≤ 1 := hSmall.trans (min_le_left _ _)
  let t := q / Real.sqrt (B L)
  have ht : 0 < t := div_pos hq (Real.sqrt_pos.mpr hB₀)
  refine ⟨hTlarge, hDsmall, t, ht, ?_⟩
  have hEndpoint : 6 * H * (t * K * Real.sqrt (B L)) ≤ δ / 2 := calc
    _ = 6 * H * q * K := by
      dsimp only [t]
      field_simp [(Real.sqrt_pos.mpr hB₀).ne']
    _ = (δ / 2) * (K / (K + 1)) := by
      dsimp only [q]
      field_simp
      ring
    _ ≤ δ / 2 := mul_le_of_le_one_right (half_pos hδ).le
      ((div_le_one₀ (by positivity)).mpr (le_add_of_nonneg_right zero_le_one))
  have hScale : t⁻¹ * Real.sqrt (B L) = q⁻¹ * B L := by
    rw [show t⁻¹ = Real.sqrt (B L) / q from inv_div _ _, div_eq_inv_mul, mul_assoc,
      Real.mul_self_sqrt hB₀.le]
  have hComm : h⁻¹ * D L * (q⁻¹ * B L + (q⁻¹ * B L) ^ 2 + (q⁻¹ * B L) ^ 3) ≤ δ / 2 := calc
    _ ≤ h⁻¹ * D L * (1 + q⁻¹ * B L) ^ 3 := by
      apply mul_le_mul_of_nonneg_left _ hD₀
      nlinarith only [hU₀, sq_nonneg (q⁻¹ * B L)]
    _ ≤ δ / 2 := hSmall.trans (min_le_right _ _)
  dsimp only
  rw [hScale]
  exact (add_le_add hEndpoint hComm).trans_eq (by ring)

end QG.Scalar.Measurements.Stations
