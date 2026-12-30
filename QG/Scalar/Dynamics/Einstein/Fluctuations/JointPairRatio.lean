import QG.Scalar.Laboratory.Communication.Controllers.JointRatio

/-! Energy ratios through two active legs on the joint free-energy and occupation scale. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Removal
open QG.Scalar.Measurements.Laboratory
open private joint_weight from QG.Scalar.Laboratory.Communication.Controllers.JointRatio
open private J_join scalar_ratios sum_leg_bound from QG.Boson.Removal.Ratio

/-- Positive unit occupation cost makes each active truncation equal to
one, so every ratio admits a purely polynomial majorant. -/
theorem joint_pair_ratio_bounds {h : ℝ} (hh : 0 ≤ h) (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {d e n : ℕ}, d + e ≤ 2 →
      ∀ (a : Modes d) (b : Modes e) (x : Modes n),
        let ω := leg h 1
        let A := J ω (join a x)
        let B := J ω (join b x)
        let R := C * jointCost (m + 1) a * jointCost (m + 1) b * weight ω a x * weight ω b x
        1 / B ≤ R ∧ A ^ m / B ^ (m + 1) ≤ R ∧ |A ^ m / B ^ m - 1| ≤ R := by
  let K := 1 + 2 * (h + 1)
  let C := ((m : ℝ) + 1) * K ^ (m + 1)
  have hK : 1 ≤ K := by dsimp [K]; linarith
  have hC : 1 ≤ C :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg m)) (one_le_pow₀ hK)
  refine ⟨C, zero_lt_one.trans_le hC, ?_⟩
  intro d e n hde a b x ω A B R
  let T := J ω x
  let Sₐ := ∑ i, ω (a.1 i)
  let Sᵦ := ∑ i, ω (b.1 i)
  let Pₐ := ∏ i, (1 + ‖a.1 i‖)
  let Pᵦ := ∏ i, (1 + ‖b.1 i‖)
  let P := Pₐ * Pᵦ
  let L := K * P
  have hω (k : Space3) : 0 ≤ ω k := zero_le_one.trans (jointLeg_ge_one hh k)
  have hT : 1 ≤ T := le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => hω _))
  have hTpos : 0 < T := zero_lt_one.trans_le hT
  have hSa : 0 ≤ Sₐ := Finset.sum_nonneg (fun _ _ => hω _)
  have hSb : 0 ≤ Sᵦ := Finset.sum_nonneg (fun _ _ => hω _)
  have hPa : 1 ≤ Pₐ := Finset.one_le_prod₀ (fun _ _ => le_add_of_nonneg_right (norm_nonneg _))
  have hPb : 1 ≤ Pᵦ := Finset.one_le_prod₀ (fun _ _ => le_add_of_nonneg_right (norm_nonneg _))
  have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le hPa hPb
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le hK hP
  have hdeg : (d : ℝ) + e ≤ 2 := by exact_mod_cast hde
  have hsum : 1 + Sₐ + Sᵦ ≤ L := by
    have hPaP : Pₐ ≤ P := le_mul_of_one_le_right (zero_le_one.trans hPa) hPb
    have hPbP : Pᵦ ≤ P := le_mul_of_one_le_left (zero_le_one.trans hPb) hPa
    have hₐ : Sₐ ≤ (d : ℝ) * (h + 1) * P :=
      (sum_leg_bound hh zero_le_one a).trans (mul_le_mul_of_nonneg_left hPaP (by positivity))
    have hᵦ : Sᵦ ≤ (e : ℝ) * (h + 1) * P :=
      (sum_leg_bound hh zero_le_one b).trans (mul_le_mul_of_nonneg_left hPbP (by positivity))
    calc
      _ ≤ 1 + ((d : ℝ) + e) * ((h + 1) * P) := by linarith
      _ ≤ P + 2 * ((h + 1) * P) :=
        add_le_add hP (mul_le_mul_of_nonneg_right hdeg (by positivity [zero_le_one.trans hP]))
      _ = L := by dsimp [K, L]; ring
  have hA : A = T + Sₐ := J_join ω a x
  have hB : B = T + Sᵦ := J_join ω b x
  have hTB : T ≤ B := hB ▸ le_add_of_nonneg_right hSb
  have hmax : max A B ≤ T * L := by
    have hmul := mul_le_mul_of_nonneg_left hsum hTpos.le
    rw [max_le_iff, hA, hB]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 hT) hSa, mul_nonneg (sub_nonneg.2 hT) hSb]
  have hdiff : |A - B| ≤ L := by rw [abs_le, hA, hB]; constructor <;> linarith
  obtain ⟨h₁, h₂⟩ := scalar_ratios m hT hL (hA ▸ le_add_of_nonneg_right hSa) hTB hmax hdiff
  have hPower : P ^ (m + 1) = jointCost (m + 1) a * jointCost (m + 1) b := by
    simp only [P, Pₐ, Pᵦ, jointCost, jointLabelWeight, mul_pow, Finset.prod_pow]
  have hWeight : 1 / T ≤ weight ω a x * weight ω b x := by
    rw [joint_weight hh, joint_weight hh]
    change 1 / T ≤ Real.sqrt (1 / T ^ d) * Real.sqrt (1 / T ^ e)
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 1 / T ^ d), div_mul_div_comm, one_mul, ← pow_add]
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, one_pow]
    exact one_div_le_one_div_of_le (pow_pos hTpos _) (pow_le_pow_right₀ hT (by omega))
  have hR : C * P ^ (m + 1) / T ≤ R := by
    rw [hPower]
    calc
      _ = (C * (jointCost (m + 1) a * jointCost (m + 1) b)) * (1 / T) := by
        rw [div_eq_mul_inv, one_div]
      _ ≤ (C * (jointCost (m + 1) a * jointCost (m + 1) b)) *
          (weight ω a x * weight ω b x) :=
        mul_le_mul_of_nonneg_left hWeight (mul_nonneg (zero_le_one.trans hC)
          (mul_nonneg (jointCost_pos _ a).le (jointCost_pos _ b).le))
      _ = R := by dsimp [R]; ring
  have hRL : ((m : ℝ) + 1) * L ^ (m + 1) / T ≤ R := by
    simpa only [C, L, mul_pow, mul_assoc] using hR
  refine ⟨?_, h₁.trans hRL, h₂.trans hRL⟩
  refine (one_div_le_one_div_of_le hTpos hTB).trans (le_trans ?_ hR)
  apply div_le_div_of_nonneg_right _ hTpos.le
  exact one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hP)

end QG.Scalar.Dynamics.Einstein
