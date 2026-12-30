import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed

/-! Uniform dyadic shell sums for the vacuum pole estimates. -/

noncomputable section

open Filter
open scoped BigOperators Topology

namespace QG.Scalar.Scattering

private theorem poleDyad_log_le (k : ℕ) :
    3 + Real.log (1 + (2 : ℝ)^k) ≤ 4 + (k : ℝ) := by
  have hk : 1 ≤ (2 : ℝ)^k := one_le_pow₀ (by norm_num)
  have hlog : Real.log (1 + (2 : ℝ)^k) ≤ Real.log ((2 : ℝ)^(k + 1)) := by
    apply Real.log_le_log (by positivity)
    rw [pow_succ]
    linarith
  have htwo : Real.log 2 ≤ 1 := by
    calc
      Real.log 2 ≤ (2 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      _ = 1 := by norm_num
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog
  linarith [mul_le_mul_of_nonneg_left htwo (show 0 ≤ (k : ℝ) + 1 by positivity)]

private theorem poleDyad_summable (m : ℕ) {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    Summable (fun k : ℕ => (4 + (k : ℝ))^m * q^k) := by
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq.le]
  have hs := summable_pow_mul_geometric_of_norm_lt_one m hnorm
  have ht := (summable_nat_add_iff (f := fun k : ℕ => (k : ℝ)^m * q^k) 4).mpr hs
  refine (ht.mul_right (q ^ (4 : ℕ))⁻¹).congr fun k => ?_
  simp only [Nat.cast_add, Nat.cast_ofNat, pow_add]
  field_simp
  ring

/-- All finite shell sums become small as the dyadic starting scale grows. -/
theorem poleDyad_small {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) :
    ∀ᶠ d : ℕ in atTop, ∀ ℓ : ℕ → ℝ,
      (∀ n, 1 ≤ ℓ n ∧ ℓ n ≤ 3 + Real.log (1 + (2 : ℝ)^(d+n))) →
      ∀ I : Finset ℕ, ∑ n ∈ I, K * ℓ n ^ 120 / (2 : ℝ)^(d+n) ≤ δ := by
  let F (k : ℕ) : ℝ := K * ((4 + (k : ℝ))^120 * ((2 : ℝ)⁻¹)^k)
  have hF : Summable F := (poleDyad_summable 120 (by norm_num) (by norm_num)).mul_left K
  have hlim : Tendsto (fun d : ℕ => ∑' n : ℕ, F (n + d)) atTop (𝓝 0) :=
    tendsto_sum_nat_add F
  filter_upwards [hlim.eventually (Iio_mem_nhds hδ)] with d hd ℓ hℓ I
  have htail : Summable (fun n : ℕ => F (n + d)) :=
    (summable_nat_add_iff (f := F) d).mpr hF
  calc
    _ ≤ ∑ n ∈ I, F (n + d) := by
      apply Finset.sum_le_sum
      intro n _
      have hℓ₀ : 0 ≤ ℓ n := zero_le_one.trans (hℓ n).1
      have hn := pow_le_pow_left₀ hℓ₀ ((hℓ n).2.trans (poleDyad_log_le (d+n))) 120
      calc
        _ ≤ K * (4 + ((d+n : ℕ) : ℝ))^120 / (2 : ℝ)^(d+n) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn hK) (by positivity)
        _ = F (n + d) := by simp only [F, inv_pow, Nat.add_comm d n, div_eq_mul_inv, mul_assoc]
    _ ≤ ∑' n : ℕ, F (n + d) := htail.sum_le_tsum I (fun n _ => by dsimp [F]; positivity)
    _ ≤ δ := hd.le

/-- The shells reaching the dilated annulus have a uniform inverse-power sum. -/
theorem poleDyad_annular {K b ε : ℝ} (hK : 0 ≤ K) (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (d : ℕ) (ℓ : ℕ → ℝ),
      (∀ n, 1 ≤ ℓ n ∧ ℓ n ≤ 3 + Real.log (1 + (2 : ℝ)^(d+n))) →
      ∀ I : Finset ℕ, (∀ n ∈ I, L ≤ 24 * b * (2 : ℝ)^(d+n) * ℓ n) →
        ∑ n ∈ I, K * ℓ n ^ 120 / (2 : ℝ)^(d+n) ≤ L^(-1+ε) := by
  let η : ℝ := min (ε / 2) (1/2)
  let z : ℝ := 1 - η
  have hη : 0 < η := lt_min (half_pos hε) (by norm_num)
  have hη₁ : η ≤ (1/2 : ℝ) := min_le_right _ _
  have hεη : 0 < ε - η := by linarith [min_le_left (ε / 2) (1/2 : ℝ)]
  have hz : 0 ≤ z := by dsimp [z]; linarith
  have hz₁ : z ≤ 1 := by dsimp [z]; linarith
  let q : ℝ := (2 : ℝ)^(-η)
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hη)
  let C : ℝ := K * (24 * b)^z
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let F (k : ℕ) : ℝ := C * ((4 + (k : ℝ))^121 * q^k)
  have hF : Summable F := (poleDyad_summable 121 hq hq₁).mul_left C
  have hF₀ (k : ℕ) : 0 ≤ F k := by dsimp [F]; positivity
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop hεη).eventually_ge_atTop (∑' k : ℕ, F k)] with L hL hbound d ℓ hℓ I hI
  refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos hL z)
  rw [← Real.rpow_add hL, show z + (-1 + ε) = ε - η by dsimp [z]; ring, Finset.mul_sum]
  calc
    _ ≤ ∑ n ∈ I, F (d+n) := by
      apply Finset.sum_le_sum
      intro n hn
      let r : ℝ := (2 : ℝ)^(d+n)
      have hr : 0 < r := by dsimp [r]; positivity
      have hℓ₀ : 0 ≤ ℓ n := zero_le_one.trans (hℓ n).1
      have hℓz : ℓ n ^ z ≤ ℓ n := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (hℓ n).1 hz₁
      have hR : r ^ z / r = q^(d+n) := by
        rw [← Real.rpow_sub_one hr.ne', show z - 1 = -η by dsimp [z]; ring]
        dsimp only [r, q]
        rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
          Real.rpow_natCast]
      calc
        _ ≤ (24 * b * r * ℓ n)^z * (K * ℓ n^120 / r) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hL.le (hI n hn) hz) (by positivity)
        _ = C * ((ℓ n^120 * ℓ n^z) * (r^z / r)) := by
          rw [Real.mul_rpow (by positivity : 0 ≤ 24 * b * r) hℓ₀,
            Real.mul_rpow (by positivity : 0 ≤ 24 * b) hr.le]
          dsimp only [C]
          ring
        _ ≤ F (d+n) := by
          rw [hR]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) hC
          calc
            ℓ n^120 * ℓ n^z ≤ ℓ n^120 * ℓ n :=
              mul_le_mul_of_nonneg_left hℓz (pow_nonneg hℓ₀ _)
            _ = ℓ n^121 := (pow_succ (ℓ n) 120).symm
            _ ≤ (4 + ((d+n : ℕ) : ℝ))^121 :=
              pow_le_pow_left₀ hℓ₀ ((hℓ n).2.trans (poleDyad_log_le (d+n))) _
    _ = ∑ k ∈ I.image (d + ·), F k := by
      rw [Finset.sum_image (fun _ _ _ _ h => Nat.add_left_cancel h)]
    _ ≤ ∑' k : ℕ, F k := hF.sum_le_tsum _ (fun k _ => hF₀ k)
    _ ≤ _ := hbound

end QG.Scalar.Scattering
