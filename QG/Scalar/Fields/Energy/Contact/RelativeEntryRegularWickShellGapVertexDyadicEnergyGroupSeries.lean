import QG.Scalar.Fields.Operators.PlateauFit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Nat.Choose.Bounds

/-! The exponential series of the finite energy cuts stabilize term by term. -/

noncomputable section

open Filter NormedSpace
open scoped Topology Nat

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private exponentialGroup exponentialAction from QG.Scalar.Fields.Operators.PlateauFit

variable {H : Hilbert}

private theorem wickVertexDyadic_windowPower_support (P B : ℕ → Op H)
    (hOut : ∀ j n (u : H.E), P j u = u → P (j+1) (B n u) = B n u)
    {j : ℕ} {u : H.E} (hu : P j u = u) (n k : ℕ) :
    P (j+k) ((B n ^ k) u) = (B n ^ k) u := by
  induction k with
  | zero => simpa using hu
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact hOut (j+k) n _ ih

theorem wickVertexDyadic_windowPower_stabilizes (P B : ℕ → Op H)
    (hOut : ∀ j n (u : H.E), P j u = u → P (j+1) (B n u) = B n u)
    (hExact : ∀ j n, j+1 ≤ n → ∀ (u : H.E), P j u = u → B n u = B (j+1) u)
    {j : ℕ} {u : H.E} (hu : P j u = u) (k : ℕ) {n m : ℕ} (hn : j+k ≤ n) (hm : j+k ≤ m) :
    (B n ^ k) u = (B m ^ k) u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      ih (by omega) (by omega)]
    have hs := wickVertexDyadic_windowPower_support P B hOut hu m k
    exact (hExact (j+k) n hn _ hs).trans (hExact (j+k) m hm _ hs).symm

private theorem wickVertexDyadic_windowPower_bound (P B : ℕ → Op H)
    (hOut : ∀ j n (u : H.E), P j u = u → P (j+1) (B n u) = B n u)
    (hExact : ∀ j n, j+1 ≤ n → ∀ (u : H.E), P j u = u → B n u = B (j+1) u)
    {K : ℝ} (hK : 0 ≤ K) (hBound : ∀ n, ‖B n‖ ≤ K * ((n : ℝ)+1))
    {j : ℕ} {u : H.E} (hu : P j u = u) (n k : ℕ) :
    ‖(B n ^ k) u‖ ≤ K^k * ((j+2).ascFactorial k : ℝ) * ‖u‖ := by
  have hOne (i : ℕ) (w : H.E) (hw : P i w = w) : ‖B n w‖ ≤ K * ((i : ℝ)+2) * ‖w‖ := by
    rcases le_total n (i+1) with h | h
    · refine ((B n).le_opNorm w).trans (mul_le_mul_of_nonneg_right ((hBound n).trans ?_) (norm_nonneg _))
      refine mul_le_mul_of_nonneg_left ?_ hK
      exact_mod_cast Nat.succ_le_succ h
    · rw [hExact i n h w hw]
      exact ((B (i+1)).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (by simpa [Nat.cast_add, add_assoc, show (1 : ℝ) + 1 = 2 by norm_num] using hBound (i+1)) (norm_nonneg _))
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have hs := wickVertexDyadic_windowPower_support P B hOut hu n k
    refine (hOne (j+k) _ hs).trans ?_
    calc
      _ ≤ K * (((j+k : ℕ) : ℝ)+2) * (K^k * ((j+2).ascFactorial k : ℝ) * ‖u‖) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by
        rw [Nat.ascFactorial_succ, pow_succ]
        push_cast
        ring

private def wickVertexDyadic_windowSeriesCoef (B : ℕ → Op H) (n k : ℕ) (u : H.E) : H.E :=
  ((k ! : ℂ)⁻¹ * Complex.I^k) • (B n ^ k) u

theorem wickVertexDyadic_windowSeriesCoef_bound (P B : ℕ → Op H)
    (hOut : ∀ j n (u : H.E), P j u = u → P (j+1) (B n u) = B n u)
    (hExact : ∀ j n, j+1 ≤ n → ∀ (u : H.E), P j u = u → B n u = B (j+1) u)
    {K : ℝ} (hK : 0 ≤ K) (hBound : ∀ n, ‖B n‖ ≤ K * ((n : ℝ)+1))
    {j : ℕ} {u : H.E} (hu : P j u = u) (n k : ℕ) :
    ‖wickVertexDyadic_windowSeriesCoef B n k u‖ ≤ ((2 : ℝ)^(j+1) * ‖u‖) * (2*K)^k := by
  have hfac : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have hChoose : (((j+1+k).choose k : ℕ) : ℝ) ≤ (2 : ℝ)^(j+1+k) := by
    exact_mod_cast Nat.choose_le_two_pow (j+1+k) k
  unfold wickVertexDyadic_windowSeriesCoef
  rw [norm_smul, norm_mul, norm_inv, norm_pow, Complex.norm_I, one_pow, mul_one]
  have hNorm : ‖(k ! : ℂ)‖ = (k ! : ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.norm_real, Real.norm_of_nonneg hfac.le]
  rw [hNorm]
  calc
    _ ≤ (k ! : ℝ)⁻¹ * (K^k * ((j+2).ascFactorial k : ℝ) * ‖u‖) :=
      mul_le_mul_of_nonneg_left (wickVertexDyadic_windowPower_bound P B hOut hExact hK hBound hu n k)
        (by positivity)
    _ = (K^k * ((j+1+k).choose k : ℝ)) * ‖u‖ := by
      rw [show j+2 = (j+1)+1 by omega, Nat.ascFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      field_simp
    _ ≤ (K^k * (2 : ℝ)^(j+1+k)) * ‖u‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hChoose (pow_nonneg hK _)) (norm_nonneg _)
    _ = _ := by rw [pow_add, mul_pow]; ring

private theorem wickVertexDyadic_exponentialGroup_series (B : ℕ → Op H)
    (hSelf : ∀ n, IsSelfAdjoint (B n)) (n : ℕ) (t : ℝ) (u : H.E) :
    exponentialGroup (B n) (hSelf n) t u = ∑' k, t^k • wickVertexDyadic_windowSeriesCoef B n k u := by
  let X : Op H := t • (Complex.I • B n)
  change exp X u = _
  rw [exp_eq_tsum ℂ]
  have hS : Summable (fun k : ℕ => (k ! : ℂ)⁻¹ • X^k) := expSeries_summable' X
  rw [show (∑' k : ℕ, (k ! : ℂ)⁻¹ • X^k) u =
      ∑' k : ℕ, ((k ! : ℂ)⁻¹ • X^k : Op H) u from
    (ContinuousLinearMap.apply ℂ H.E u).map_tsum hS]
  apply tsum_congr
  intro k
  simp only [X, wickVertexDyadic_windowSeriesCoef, smul_pow, smul_apply, mul_smul]
  exact smul_comm _ _ _

/-- Linear growth and a fixed finite transfer width imply a common time
radius for convergence of all cut exponential series on fixed-window vectors. -/
theorem wickVertexDyadic_energyGroup_local (P B : ℕ → Op H)
    (hSelf : ∀ n, IsSelfAdjoint (B n))
    (hOut : ∀ j n (u : H.E), P j u = u → P (j+1) (B n u) = B n u)
    (hExact : ∀ j n, j+1 ≤ n → ∀ (u : H.E), P j u = u → B n u = B (j+1) u)
    {K : ℝ} (hK : 0 ≤ K) (hBound : ∀ n, ‖B n‖ ≤ K * ((n : ℝ)+1))
    {j : ℕ} {u : H.E} (hu : P j u = u) {t : ℝ} (ht : |t| * (2*K) < 1) :
    Tendsto (fun n => exponentialGroup (B n) (hSelf n) t u) atTop
      (𝓝 (∑' k, t^k • wickVertexDyadic_windowSeriesCoef B (j+k) k u)) := by
  have hGeom : Summable (fun k : ℕ => ((2 : ℝ)^(j+1) * ‖u‖) * (|t| * (2*K))^k) :=
    (summable_geometric_of_lt_one (by positivity) ht).mul_left _
  have hTerm (k : ℕ) : Tendsto (fun n => t^k • wickVertexDyadic_windowSeriesCoef B n k u)
      atTop (𝓝 (t^k • wickVertexDyadic_windowSeriesCoef B (j+k) k u)) := by
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨j+k, fun n hn => ?_⟩)
    unfold wickVertexDyadic_windowSeriesCoef
    rw [wickVertexDyadic_windowPower_stabilizes P B hOut hExact hu k le_rfl hn]
  have hTermBound (n k : ℕ) : ‖t^k • wickVertexDyadic_windowSeriesCoef B n k u‖ ≤
      ((2 : ℝ)^(j+1) * ‖u‖) * (|t| * (2*K))^k := by
    rw [norm_smul, norm_pow, Real.norm_eq_abs, mul_pow, ← mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (wickVertexDyadic_windowSeriesCoef_bound P B hOut hExact hK hBound hu n k) (by positivity)
  simpa only [← wickVertexDyadic_exponentialGroup_series B hSelf] using
    tendsto_tsum_of_dominated_convergence hGeom hTerm (Eventually.of_forall hTermBound)

set_option maxHeartbeats 600000 in
/-- On a fixed energy clip, the finite-cut group limit has exactly the
first derivative prescribed by the stabilized one-step action. -/
theorem wickVertexDyadic_energyGroup_deriv (P B : ℕ → Op H)
    (hSelf : ∀ n, IsSelfAdjoint (B n))
    (hOut : ∀ j n (u : H.E), P j u = u → P (j+1) (B n u) = B n u)
    (hExact : ∀ j n, j+1 ≤ n → ∀ (u : H.E), P j u = u → B n u = B (j+1) u)
    {K : ℝ} (hK : 0 ≤ K) (hBound : ∀ n, ‖B n‖ ≤ K * ((n : ℝ)+1))
    {j : ℕ} {u : H.E} (hu : P j u = u) (V : ℝ → H.E) (hZero : V 0 = u)
    (hV : ∀ t, Tendsto (fun n => exponentialGroup (B n) (hSelf n) t u) atTop (𝓝 (V t))) :
    HasDerivAt V (Complex.I • B (j+1) u) 0 := by
  let C := (2 : ℝ)^(j+1) * ‖u‖
  let a (k : ℕ) := wickVertexDyadic_windowSeriesCoef B (j+k) k u
  have hA (k : ℕ) : ‖a k‖ ≤ C * (2*K)^k :=
    wickVertexDyadic_windowSeriesCoef_bound P B hOut hExact hK hBound hu _ _
  have hA₀ : a 0 = u := by simp [a, wickVertexDyadic_windowSeriesCoef]
  have hA₁ : a 1 = Complex.I • B (j+1) u := by simp [a, wickVertexDyadic_windowSeriesCoef]
  rw [hasDerivAt_iff_tendsto]
  simp only [sub_zero, hZero, ← hA₁, Real.norm_eq_abs]
  have hLim : Tendsto (fun t : ℝ => (2*C*(2*K)^2)*|t|) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_abs.tendsto (0 : ℝ)).const_mul (2*C*(2*K)^2))
  refine squeeze_zero' (Eventually.of_forall fun t => by positivity) ?_ hLim
  have hNear : ∀ᶠ t : ℝ in 𝓝 0, |t| *(2*K) < (1/2 : ℝ) := by
    have hQ : Tendsto (fun t : ℝ => |t| * (2*K)) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_abs.tendsto (0 : ℝ)).mul_const (2*K)
    exact hQ.eventually_lt_const (by norm_num)
  filter_upwards [hNear] with t ht
  let q := |t| * (2*K)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq₁ : q < 1 := lt_trans ht (by norm_num)
  let f (k : ℕ) := t^k • a k
  have hB (k : ℕ) : ‖f k‖ ≤ C*q^k := by
    change ‖f k‖ ≤ C * (|t| * (2*K))^k
    rw [show ‖f k‖ = |t|^k * ‖a k‖ by simp [f, norm_smul, Real.norm_eq_abs],
      mul_pow, ← mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hA k) (by positivity)
  have hF : Summable (fun k => ‖f k‖) :=
    ((summable_geometric_of_lt_one hq hq₁).mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _) hB
  have hValue : V t = f 0 + f 1 + ∑' k : ℕ, f (k+2) := by
    rw [tendsto_nhds_unique (hV t) (wickVertexDyadic_energyGroup_local P B hSelf hOut hExact hK hBound hu hq₁)]
    simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] using (hF.of_norm.sum_add_tsum_nat_add 2).symm
  have hTail : ‖∑' k : ℕ, f (k+2)‖ ≤ 2*C*q^2 := by
    have hShift : Summable (fun k : ℕ => ‖f (k+2)‖) := (summable_nat_add_iff 2).mpr hF
    have hTerm (k : ℕ) : ‖f (k+2)‖ ≤ (C*q^2)*q^k := by
      exact (hB (k+2)).trans_eq (by rw [pow_add]; ring)
    have hMajor := (summable_geometric_of_lt_one hq hq₁).mul_left (C*q^2)
    calc
      _ ≤ ∑' k : ℕ, ‖f (k+2)‖ := norm_tsum_le_tsum_norm hShift
      _ ≤ ∑' k : ℕ, (C*q^2)*q^k := hShift.tsum_le_tsum hTerm hMajor
      _ = (C*q^2)*(1-q)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq hq₁]
      _ ≤ 2*C*q^2 := by
        have hInv : (1-q)⁻¹ ≤ 2 := by rw [← one_div]; exact (div_le_iff₀ (show 0 < 1-q by linarith)).mpr (by linarith)
        calc
          _ ≤ (C*q^2)*2 := mul_le_mul_of_nonneg_left hInv (by dsimp [C]; positivity)
          _ = _ := by ring
  have hRem : V t - u - t • a 1 = ∑' k : ℕ, f (k+2) := by
    rw [hValue, show f 0 = u by simp [f, hA₀], show f 1 = t • a 1 by simp [f]]
    abel
  rw [hRem]
  calc
    _ ≤ |t|⁻¹ * (2*C*q^2) := mul_le_mul_of_nonneg_left hTail (by positivity)
    _ = _ := by
      dsimp [q]
      by_cases hz : t = 0
      · simp [hz]
      · have hAbs : |t| ≠ 0 := abs_ne_zero.mpr hz
        field_simp

end QG.Scalar.Fields
