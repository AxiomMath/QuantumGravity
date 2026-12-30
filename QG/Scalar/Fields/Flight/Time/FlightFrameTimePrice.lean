import QG.Scalar.Measurements.Stations.Variation.StationMomentumCoefficients

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null

namespace QG.Scalar.Fields

set_option autoImplicit false

theorem flight_frame_time_price (c : Constants) (m : ModeIndex) (hm : m.type = .odd)
    (n : ℤ) {H K R : ℝ} (hH : 1 ≤ H) (hR : 0 ≤ R)
    (h : (angular m)^7 * R ≤ K / (1+H+|(n:ℝ)|)^13) :
    |Real.sqrt (angular m/(angular m-2)) / Real.sqrt (c.gamma*c.hbar) / angular m| * R ≤
      (K / Real.sqrt (c.gamma*c.hbar)) / (1+H+(m.degree:ℝ)+|(n:ℝ)|)^13 := by
  let d : ℝ := m.degree
  let a := angular m
  let b := 1 + H + |(n : ℝ)|
  let t := 1 + H + d + |(n : ℝ)|
  let s := Real.sqrt (c.gamma * c.hbar)
  change a ^ 7 * R ≤ K / b ^ 13 at h
  change |Real.sqrt (a / (a - 2)) / s / a| * R ≤ (K / s) / t ^ 13
  have hDegree : 2 ≤ m.degree := m.high (by rw [hm]; decide)
  have hd : 2 ≤ d := by
    change (2 : ℝ) ≤ (m.degree : ℝ)
    exact_mod_cast hDegree
  have hd₀ : 0 ≤ d := by linarith only [hd]
  have ha : 6 ≤ a := by
    change 6 ≤ d * (d + 1)
    have hSucc : 3 ≤ d + 1 := by linarith only [hd]
    simpa only [show (2 : ℝ) * 3 = 6 by norm_num] using
      mul_le_mul hd hSucc (by norm_num) hd₀
  have haPos : 0 < a := by linarith only [ha]
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hSqrt : Real.sqrt (a / (a - 2)) ≤ a := by
    refine Real.sqrt_le_iff.mpr ⟨haPos.le, ?_⟩
    calc
      a / (a - 2) ≤ a := div_le_self haPos.le (by linarith only [ha])
      _ ≤ a ^ 2 := by
        simpa only [pow_two] using le_mul_of_one_le_right haPos.le (by linarith only [ha] : 1 ≤ a)
  have hb : 2 ≤ b := by
    dsimp [b]
    linarith only [hH, abs_nonneg (n : ℝ)]
  have hbPos : 0 < b := by linarith only [hb]
  have ht : t = b + d := by dsimp [t, b]; ring
  have htPos : 0 < t := ht.symm ▸ add_pos_of_pos_of_nonneg hbPos hd₀
  have hJoint : t ≤ d * b := by
    rw [ht]
    have hProduct := mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hb)
    nlinarith only [hProduct, hd, hb]
  have hDegreePower : d ^ 13 ≤ a ^ 7 := by
    have hSquare : d ^ 2 ≤ a := by
      change d ^ 2 ≤ d * (d + 1)
      nlinarith only [hd₀]
    calc
      d ^ 13 ≤ d ^ 14 :=
        pow_le_pow_right₀ (by linarith only [hd]) (by decide : 13 ≤ 14)
      _ = (d ^ 2) ^ 7 := by rw [← pow_mul]
      _ ≤ a ^ 7 := pow_le_pow_left₀ (sq_nonneg d) hSquare 7
  have hJointPower : t ^ 13 ≤ a ^ 7 * b ^ 13 := by
    calc
      t ^ 13 ≤ (d * b) ^ 13 := pow_le_pow_left₀ htPos.le hJoint 13
      _ = d ^ 13 * b ^ 13 := mul_pow _ _ _
      _ ≤ a ^ 7 * b ^ 13 := mul_le_mul_of_nonneg_right hDegreePower (pow_nonneg hbPos.le _)
  have hRBound : R ≤ K / t ^ 13 := by
    apply (le_div_iff₀ (pow_pos htPos 13)).mpr
    calc
      R * t ^ 13 ≤ R * (a ^ 7 * b ^ 13) := mul_le_mul_of_nonneg_left hJointPower hR
      _ = a ^ 7 * R * b ^ 13 := by ring
      _ ≤ K := (le_div_iff₀ (pow_pos hbPos 13)).mp h
  rw [abs_of_nonneg (div_nonneg (div_nonneg (Real.sqrt_nonneg _) hs) haPos.le)]
  calc
    Real.sqrt (a / (a - 2)) / s / a * R ≤ (a / s / a) * R :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hSqrt hs) haPos.le) hR
    _ = R / s := by rw [div_right_comm a s a, div_self haPos.ne', one_div_mul_eq_div]
    _ ≤ (K / t ^ 13) / s := div_le_div_of_nonneg_right hRBound hs
    _ = (K / s) / t ^ 13 := div_right_comm _ _ _

end QG.Scalar.Fields
