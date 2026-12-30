import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierDerivativeInterpolation
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Analysis.MeanInequalities

/-! Tame products from the adjacent Sobolev interpolation inequality.
The proof operates on physical measure and carries no Fourier cutoff,
carrier or volume constant. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- For a jet of order j out of m, the physical exponent is 2m/j.
At order zero it is the essential supremum. -/
def carrierJetExponent (m j : ℕ) : ℝ≥0∞ :=
  (ENNReal.ofReal ((j : ℝ) / (2 * m)))⁻¹

@[simp] theorem carrierJetExponent_zero (m : ℕ) : carrierJetExponent m 0 = ∞ := by
  simp [carrierJetExponent]

@[simp] theorem carrierJetExponent_self {m : ℕ} (hm : 0 < m) :
    carrierJetExponent m m = 2 := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have he : (m : ℝ) / (2 * m) = 2⁻¹ := by field_simp
  rw [carrierJetExponent, he, ENNReal.ofReal_inv_of_pos (by norm_num), inv_inv]
  norm_num

private theorem carrierJetExponent_holder {m j k : ℕ} (hm : 0 < m) (hjk : j + k = m) :
    ENNReal.HolderTriple (carrierJetExponent m j) (carrierJetExponent m k) 2 := by
  rw [← carrierJetExponent_self hm]
  refine ⟨?_⟩
  simp only [carrierJetExponent, inv_inv]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div, ← Nat.cast_add, hjk]

private theorem interpolated_budgets_mul_le {A B : ℕ → ℝ} {m j k : ℕ} {K : ℝ}
    (hm : 0 < m) (hjk : j + k = m) (hK : 1 ≤ K)
    (hA₀ : ∀ i, 0 ≤ A i) (hB₀ : ∀ i, 0 ≤ B i)
    (hA : ∀ i, i + 2 ≤ m → A (i+1)^2 ≤ K * A i * A (i+2))
    (hB : ∀ i, i + 2 ≤ m → B (i+1)^2 ≤ K * B i * B (i+2)) :
    A j * B k ≤ Real.exp (Real.log K * (m : ℝ)^2) * (A 0 * B m + A m * B 0) := by
  have hj : j ≤ m := by omega
  have hk : k ≤ m := by omega
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  let p := (j : ℝ) / m
  let q := (k : ℝ) / m
  have hp : 0 ≤ p := by positivity
  have hq : 0 ≤ q := by positivity
  have hsum : p + q = 1 := by
    dsimp [p,q]
    rw [← add_div, ← Nat.cast_add, hjk, div_self hm'.ne']
  have hA' := carrier_derivative_interpolation A m j hm hj hK hA₀ hA
  have hB' := carrier_derivative_interpolation B m k hm hk hK hB₀ hB
  change A j ≤ Real.exp _ * A 0 ^ (1-p) * A m ^ p at hA'
  change B k ≤ Real.exp _ * B 0 ^ (1-q) * B m ^ q at hB'
  rw [show 1-p = q by linarith] at hA'
  rw [show 1-q = p by linarith] at hB'
  refine (mul_le_mul hA' hB' (hB₀ _) (mul_nonneg (mul_nonneg (Real.exp_pos _).le
    (Real.rpow_nonneg (hA₀ _) _)) (Real.rpow_nonneg (hA₀ _) _))).trans ?_
  let r := Real.log K / 2 * (j : ℝ) * ((m : ℝ)-j)
  let s := Real.log K / 2 * (k : ℝ) * ((m : ℝ)-k)
  have hjm : (j : ℝ) ≤ m := by exact_mod_cast hj
  have hkm : (k : ℝ) ≤ m := by exact_mod_cast hk
  have hlog : 0 ≤ Real.log K := Real.log_nonneg hK
  have hr : r ≤ Real.log K / 2 * (m : ℝ) * (m : ℝ) := by
    dsimp [r]
    gcongr
    exact sub_le_self _ (Nat.cast_nonneg _)
  have hs : s ≤ Real.log K / 2 * (m : ℝ) * (m : ℝ) := by
    dsimp [s]
    gcongr
    exact sub_le_self _ (Nat.cast_nonneg _)
  have hes : Real.exp (r+s) ≤ Real.exp (Real.log K * (m : ℝ)^2) := by
    apply Real.exp_le_exp.mpr
    linarith only [hr, hs, show Real.log K / 2 * (m : ℝ) * (m : ℝ) +
        Real.log K / 2 * (m : ℝ) * (m : ℝ) = Real.log K * (m : ℝ)^2 by ring]
  have ham := Real.geom_mean_le_arith_mean2_weighted hq hp
    (mul_nonneg (hA₀ 0) (hB₀ m)) (mul_nonneg (hA₀ m) (hB₀ 0)) (by linarith)
  have hb : q * (A 0 * B m) + p * (A m * B 0) ≤ A 0 * B m + A m * B 0 :=
    add_le_add (mul_le_of_le_one_left (mul_nonneg (hA₀ _) (hB₀ _)) (by linarith))
      (mul_le_of_le_one_left (mul_nonneg (hA₀ _) (hB₀ _)) (by linarith))
  calc
    _ = Real.exp (r+s) * ((A 0 * B m)^q * (A m * B 0)^p) := by
      rw [Real.exp_add, Real.mul_rpow (hA₀ _) (hB₀ _), Real.mul_rpow (hA₀ _) (hB₀ _)]
      dsimp [r,s]
      ring
    _ ≤ _ := mul_le_mul hes (ham.trans hb)
      (mul_nonneg (Real.rpow_nonneg (mul_nonneg (hA₀ _) (hB₀ _)) _)
        (Real.rpow_nonneg (mul_nonneg (hA₀ _) (hB₀ _)) _)) (Real.exp_pos _).le

/-- A term in the differentiated product costs only the two endpoint
products when the full derivative budgets satisfy adjacent interpolation.
It includes the two endpoint terms, where one factor has exponent ∞. -/
theorem eLpNorm_carrier_tame_mul {X 𝕜 : Type*} [MeasurableSpace X] [NormedField 𝕜] {μ : Measure X}
    {m j k : ℕ} {K : ℝ} {A B : ℕ → ℝ} (hm : 0 < m) (hjk : j + k = m)
    (hK : 1 ≤ K) (hA₀ : ∀ i, 0 ≤ A i) (hB₀ : ∀ i, 0 ≤ B i)
    (hA : ∀ i, i + 2 ≤ m → A (i+1)^2 ≤ K * A i * A (i+2))
    (hB : ∀ i, i + 2 ≤ m → B (i+1)^2 ≤ K * B i * B (i+2))
    {f g : X → 𝕜} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hfj : eLpNorm f (carrierJetExponent m j) μ ≤ ENNReal.ofReal (A j))
    (hgk : eLpNorm g (carrierJetExponent m k) μ ≤ ENNReal.ofReal (B k)) :
    eLpNorm (f * g) 2 μ ≤ ENNReal.ofReal
      (Real.exp (Real.log K * (m : ℝ)^2) * (A 0 * B m + A m * B 0)) := by
  let _ := carrierJetExponent_holder hm hjk
  calc
    _ ≤ eLpNorm f (carrierJetExponent m j) μ * eLpNorm g (carrierJetExponent m k) μ :=
      eLpNorm_smul_le_mul_eLpNorm hf hg
    _ ≤ ENNReal.ofReal (A j) * ENNReal.ofReal (B k) := mul_le_mul' hfj hgk
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (hA₀ _)]
      exact ENNReal.ofReal_le_ofReal (interpolated_budgets_mul_le hm hjk hK hA₀ hB₀ hA hB)


/-- Product and first-derivative commutator sums have the same norm
bound. In the commutator the matched orders are the derivatives left
after taking one derivative on each factor. -/
theorem eLpNorm_carrier_tame_sum {X 𝕜 ι : Type*}
    [MeasurableSpace X] [NormedField 𝕜] {μ : Measure X}
    {m : ℕ} {K : ℝ} {A B : ℕ → ℝ} (hm : 0 < m)
    (hK : 1 ≤ K) (hA₀ : ∀ i, 0 ≤ A i) (hB₀ : ∀ i, 0 ≤ B i)
    (hA : ∀ i, i + 2 ≤ m → A (i+1)^2 ≤ K * A i * A (i+2))
    (hB : ∀ i, i + 2 ≤ m → B (i+1)^2 ≤ K * B i * B (i+2))
    (s : Finset ι) (j k : ι → ℕ) (hjk : ∀ i ∈ s, j i + k i = m)
    (f g : ι → X → 𝕜) (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ)
    (hg : ∀ i ∈ s, AEStronglyMeasurable (g i) μ)
    (hfj : ∀ i ∈ s, eLpNorm (f i) (carrierJetExponent m (j i)) μ ≤ ENNReal.ofReal (A (j i)))
    (hgk : ∀ i ∈ s, eLpNorm (g i) (carrierJetExponent m (k i)) μ ≤ ENNReal.ofReal (B (k i))) :
    eLpNorm (∑ i ∈ s, f i * g i) 2 μ ≤ (s.card : ℝ≥0∞) * ENNReal.ofReal
      (Real.exp (Real.log K * (m : ℝ)^2) * (A 0 * B m + A m * B 0)) := by
  refine (eLpNorm_sum_le (by norm_num)).trans ?_
  refine (Finset.sum_le_sum (fun i hi =>
    eLpNorm_carrier_tame_mul hm (hjk i hi) hK hA₀ hB₀ hA hB
      (hf i hi) (hg i hi) (hfj i hi) (hgk i hi))).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]

end QG.Scalar.Geometry.AuxiliaryPrice
