import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGaussian
import QG.Scalar.BlackHoles.Records.Histories.ThermalContactLaw

/-! The exact tilted geometric law underlying stationary trace mixing. The binomial
thinning is the same thermal occupation identity used in the driven record proof, applied
at each actual bin frequency. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Scalar.Records
open scoped Classical BigOperators ENNReal

namespace QG.Scalar.Microscopic

/-- Each retained bin is genuinely thermal before imposing the cavity
capacity, with precisely the mean used by `IdleLaw.conditional`. -/
theorem thermal_bin_thinning {v T : ℝ} (hv : 0 < v) (hT₀ : 0 ≤ T) (hT₁ : T ≤ 1)
    (a : ℕ) :
    thinnedOccupationWeight T (geometricOccupationWeight (Real.exp (-v))) a =
      let n := T / (Real.exp v - 1)
      (n / (1 + n)) ^ a / (1 + n) := by
  have he : 1 < Real.exp v := Real.one_lt_exp_iff.mpr hv
  have hnden : 0 < Real.exp v - 1 := sub_pos.mpr he
  have hsum : 0 < 1 + T / (Real.exp v - 1) := by positivity
  rw [thinnedOccupationWeight_geometric (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hv)) hT₀ hT₁]
  have hratio : thinnedGeometricParameter (Real.exp (-v)) T =
      (T / (Real.exp v - 1)) / (1 + T / (Real.exp v - 1)) := by
    unfold thinnedGeometricParameter
    rw [Real.exp_neg]
    have hd₁ : 1 - (Real.exp v)⁻¹ * (1 - T) = (Real.exp v - 1 + T) / Real.exp v := by
      field_simp
      ring
    have hd₂ : 1 + T / (Real.exp v - 1) = (Real.exp v - 1 + T) / (Real.exp v - 1) := by
      field_simp
    rw [hd₁, hd₂, inv_mul_eq_div, div_div_div_cancel_right₀ (Real.exp_ne_zero _),
      div_div_div_cancel_right₀ hnden.ne']
  rw [hratio]
  simp only [geometricOccupationWeight, div_eq_mul_inv]
  have h : 1 - T * (Real.exp v - 1)⁻¹ * (1 + T * (Real.exp v - 1)⁻¹)⁻¹ =
      (1 + T * (Real.exp v - 1)⁻¹)⁻¹ := by
    rw [← div_eq_mul_inv]
    field_simp
    ring
  rw [h, mul_comm]

private theorem tsum_fin_product (n : ℕ) (f : Fin n → ℕ → ℝ≥0∞) :
    (∑' a : Fin n → ℕ, ∏ i, f i (a i)) = ∏ i, ∑' k, f i k := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)).tsum_eq,
        ENNReal.tsum_prod', Fin.prod_univ_succ]
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero,
        Fin.cons_succ, ENNReal.tsum_mul_left, ih]
      rw [ENNReal.tsum_mul_right]

/-- Independent binomial thinning acts coordinate by coordinate in the
untruncated list. All sums are over the full occupation space. -/
theorem thermal_product_thinning (n : ℕ) (v T : Fin n → ℝ)
    (hpos : ∀ i, 0 < v i) (hT₀ : ∀ i, 0 ≤ T i) (hT₁ : ∀ i, T i ≤ 1)
    (a : Fin n → ℕ) :
    (∑' b : Fin n → ℕ, ∏ i, ENNReal.ofReal
        (geometricOccupationWeight (Real.exp (-v i)) (b i) *
          occupationThinningKernel (T i) (b i) (a i))) =
      ∏ i, ENNReal.ofReal (let m := T i / (Real.exp (v i) - 1)
                       (m / (1 + m)) ^ (a i) / (1 + m)) := by
  rw [tsum_fin_product n (fun i k => ENNReal.ofReal
    (geometricOccupationWeight (Real.exp (-v i)) k * occupationThinningKernel (T i) k (a i)))]
  apply Finset.prod_congr rfl
  intro i _
  let p := geometricOccupationWeight (Real.exp (-v i))
  let f (b : ℕ) := p b * occupationThinningKernel (T i) b (a i)
  have hp₀ : 0 ≤ Real.exp (-v i) := Real.exp_nonneg _
  have hp₁ : Real.exp (-v i) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (hpos i))
  have hp (b : ℕ) : 0 ≤ p b :=
    mul_nonneg (sub_nonneg.mpr hp₁.le) (pow_nonneg hp₀ b)
  have hf (b : ℕ) : 0 ≤ f b :=
    mul_nonneg (hp b) (occupationThinningKernel_nonneg (hT₀ i) (hT₁ i) _ _)
  have hle (b : ℕ) : occupationThinningKernel (T i) b (a i) ≤ 1 := by
    have hs : Summable (occupationThinningKernel (T i) b) := by
      apply summable_of_ne_finset_zero (s := Finset.range (b + 1))
      intro k hk
      have hb : b < k := by
        have hh : b + 1 ≤ k := Nat.le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))
        exact hh
      simp [occupationThinningKernel, Nat.choose_eq_zero_of_lt hb]
    simpa only [Finset.sum_singleton, occupationThinningKernel_sum] using
      hs.sum_le_tsum {a i} (fun k _ => occupationThinningKernel_nonneg (hT₀ i) (hT₁ i) _ _)
  have hfs : Summable f := (summable_geometricOccupationWeight hp₀ hp₁).of_nonneg_of_le hf
    (fun b => mul_le_of_le_one_right (hp b) (hle b))
  change (∑' b, ENNReal.ofReal (f b)) = _
  rw [← ENNReal.ofReal_tsum_of_nonneg hf hfs]
  exact congrArg ENNReal.ofReal (thermal_bin_thinning (hpos i) (hT₀ i) (hT₁ i) (a i))

/-- Tilting each occupation by at most half the inverse temperature
costs a factor at most two. This bound needs no low-frequency cutoff. -/
theorem geometric_tilt_ratio_le_two {u t ω : ℝ} (hω : 0 < ω) (hu : 0 < u)
    (ht : t ≤ u / 2) :
    (1 - Real.exp (-u * ω)) / (1 - Real.exp (-(u - t) * ω)) ≤ 2 := by
  have hv : 0 < u - t := by linarith
  let q := Real.exp (-(u - t) * ω)
  have hq₀ : 0 ≤ q := Real.exp_nonneg _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hv) hω)
  have hle : q ^ 2 ≤ Real.exp (-u * ω) := by
    dsimp [q]
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    calc
      _ = (-(2 * (u - t))) * ω := by push_cast; ring
      _ ≤ -u * ω := mul_le_mul_of_nonneg_right (by linarith) hω.le
  apply (div_le_iff₀ (sub_pos.mpr hq₁)).mpr
  nlinarith [sq_nonneg (q - 1)]

end QG.Scalar.Microscopic
