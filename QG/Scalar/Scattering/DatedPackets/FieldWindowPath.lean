import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicEnergyGroupSeries
import QG.Scalar.Scattering.Products.OrderedFinite
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Finite Taylor paths stay in increasing number and energy windows,
with a geometric differential error up to any prescribed rate. -/

noncomputable section

open scoped Classical Topology Nat
namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition Fields
open private wickVertexDyadic_windowSeriesCoef wickVertexDyadic_windowPower_support from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicEnergyGroupSeries

variable {H : Hilbert}

private theorem fieldWindowPath_coef_succ (B : ℕ → Op H) (n k : ℕ) (u : H.E) :
    ((k+1 : ℕ) : ℝ) • wickVertexDyadic_windowSeriesCoef B n (k+1) u =
      Complex.I • B n (wickVertexDyadic_windowSeriesCoef B n k u) := by
  have hp : (B n ^ (k+1)) u = B n ((B n ^ k) u) := by rw [pow_succ', mul_apply_eq_comp]
  rw [wickVertexDyadic_windowSeriesCoef, wickVertexDyadic_windowSeriesCoef, hp,
    RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, smul_smul, smul_smul]
  change ((((k+1 : ℕ) : ℝ) : ℂ) * ((((k+1)! : ℕ) : ℂ)⁻¹ * Complex.I^(k+1))) •
    B n ((B n ^ k) u) = _
  rw [Complex.ofReal_natCast, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  congr 1
  have hk : ((k+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  field_simp [hk]

private theorem fieldWindowPath_pow_bound (L : ℕ) : ((L+1 : ℕ) : ℝ) ≤ 2^L := by
  exact_mod_cast (show L+1 ≤ 2^L by
    simpa only [Nat.choose_one_right] using Nat.choose_succ_le_two_pow L 1)

/-- The short time radius is independent of the initial cutoffs. A single
constant for each input works for every Taylor degree and every generator
whose window contains the path and its next coefficient. -/
theorem fieldWindowPath_exists (S : Sectors H) (P B : ℕ → Op H)
    (hOut : ∀ j n (u : H.E), P j u = u → P (j+1) (B n u) = B n u)
    (hExact : ∀ j n, j+1 ≤ n → ∀ (u : H.E), P j u = u → B n u = B (j+1) u)
    {K : ℝ} (hK : 0 ≤ K) (hBound : ∀ n, ‖B n‖ ≤ K * ((n : ℝ)+1))
    (hLow : ∀ n r (v : H.E), v ∈ orderedLow S r → B n v ∈ orderedLow S (r+1))
    (hZero : ∀ n (v : H.E), orderedCount S 0 (B n v) = 0)
    (hMono : ∀ j k, j ≤ k → ∀ v : H.E, P j v = v → P k v = v)
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    ∃ d > (0 : ℝ), ∀ j r (u : H.E), P j u = u → u ∈ orderedLow S r →
      orderedCount S 0 u = 0 → ∃ C ≥ (0 : ℝ), ∀ L : ℕ,
      ∃ w w' : ℝ → H.E, w 0 = u ∧ (∀ t, HasDerivAt w (w' t) t) ∧
        (∀ t, w t ∈ orderedLow S (r+L)) ∧ (∀ t, orderedCount S 0 (w t) = 0) ∧
        (∀ t, P (j+L) (w t) = w t) ∧
        ∀ t, |t| ≤ d → ‖w t‖ ≤ C ∧
          ∀ n, j+L+1 ≤ n → ‖w' t - Complex.I • B n (w t)‖ ≤ C*q^L := by
  let d := (q/2)/(2*K+1)
  have hDen : 0 < 2*K+1 := by positivity
  have hd : 0 < d := div_pos (half_pos hq) hDen
  refine ⟨d, hd, ?_⟩
  intro j r u hu hUr hU₀
  let A := (2 : ℝ)^(j+1) * ‖u‖
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let C := 2*A + A*(2*K)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let a (k : ℕ) := wickVertexDyadic_windowSeriesCoef B (j+k) k u
  have hA₀ : a 0 = u := by simp [a, wickVertexDyadic_windowSeriesCoef]
  have hANorm (k : ℕ) : ‖a k‖ ≤ A * (2*K)^k :=
    wickVertexDyadic_windowSeriesCoef_bound P B hOut hExact hK hBound hu _ _
  have hASupport (k : ℕ) : P (j+k) (a k) = a k := by
    simp only [a, wickVertexDyadic_windowSeriesCoef, map_smul,
      wickVertexDyadic_windowPower_support P B hOut hu]
  have hPowLow (n k : ℕ) : (B n ^ k) u ∈ orderedLow S (r+k) := by
    induction k with
    | zero => simpa using hUr
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact hLow n (r+k) _ ih
  have hALow (k : ℕ) : a k ∈ orderedLow S (r+k) :=
    (orderedLow S (r+k)).smul_mem _ (hPowLow (j+k) k)
  have hAZero (k : ℕ) : orderedCount S 0 (a k) = 0 := by
    cases k with
    | zero => simpa only [hA₀] using hU₀
    | succ k =>
      simp only [a, wickVertexDyadic_windowSeriesCoef, map_smul, pow_succ', mul_apply_eq_comp]
      rw [hZero, smul_zero]
  have hStable (k n : ℕ) (hn : j+k ≤ n) :
      a k = wickVertexDyadic_windowSeriesCoef B n k u := by
    simp only [a, wickVertexDyadic_windowSeriesCoef,
      wickVertexDyadic_windowPower_stabilizes P B hOut hExact hu k le_rfl hn]
  have hRec (k n : ℕ) (hn : j+k+1 ≤ n) : ((k+1 : ℕ) : ℝ) • a (k+1) = Complex.I • B n (a k) := by
    rw [hStable (k+1) n (by omega), hStable k n (by omega), fieldWindowPath_coef_succ]
  refine ⟨C, hC, fun L => ?_⟩
  let w (t : ℝ) := ∑ k ∈ Finset.range (L+1), t^k • a k
  let w' (t : ℝ) := ∑ k ∈ Finset.range L, t^k • (((k+1 : ℕ) : ℝ) • a (k+1))
  refine ⟨w, w', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (∑ k ∈ Finset.range (L+1), (0 : ℝ)^k • a k) = u
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range_succ_iff.mpr (Nat.zero_le L))]
    · simp only [pow_zero, one_smul, hA₀]
    · intro k _ hk
      rw [zero_pow hk, zero_smul]
  · intro t
    have hDeriv := HasDerivAt.fun_sum (u := Finset.range (L+1))
      fun k _ => (hasDerivAt_pow k t).smul_const (a k)
    have hSum :
        (∑ k ∈ Finset.range (L+1), ((k : ℝ) * t^(k-1)) • a k) = w' t := by
      rw [Finset.sum_range_succ']
      simp only [w', Nat.add_sub_cancel, Nat.cast_zero, zero_mul, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul, mul_comm]
    rw [hSum] at hDeriv
    exact hDeriv
  · intro t
    refine Submodule.sum_mem _ fun k hk => ?_
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    refine (orderedLow S (r+L)).smul_mem _ ?_
    exact orderedLow_mono S (Nat.add_le_add_left (Finset.mem_range_succ_iff.mp hk) _) (hALow k)
  · intro t
    simp only [w, map_sum, ContinuousLinearMap.map_smul_of_tower, hAZero,
      smul_zero, Finset.sum_const_zero]
  · intro t
    simp only [w, map_sum, ContinuousLinearMap.map_smul_of_tower]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hMono (j+k) (j+L) (Nat.add_le_add_left (Finset.mem_range_succ_iff.mp hk) j) _ (hASupport k)]
  · intro t ht
    let z := |t| * (2*K)
    have hz : 0 ≤ z := by dsimp [z]; positivity
    have hZ : z ≤ q/2 := by
      calc
        _ ≤ d*(2*K) := mul_le_mul_of_nonneg_right ht (by positivity)
        _ ≤ d*(2*K+1) := mul_le_mul_of_nonneg_left (by linarith) hd.le
        _ = q/2 := div_mul_cancel₀ _ hDen.ne'
    have hTerm (k : ℕ) : ‖t^k • a k‖ ≤ A*z^k := by
      rw [norm_smul, norm_pow, Real.norm_eq_abs]
      calc
        _ ≤ |t|^k * (A*(2*K)^k) := mul_le_mul_of_nonneg_left (hANorm k) (by positivity)
        _ = _ := by dsimp [z]; rw [mul_pow]; ring
    have hGeom : (∑ k ∈ Finset.range (L+1), (1/2 : ℝ)^k) ≤ 2 := by
      calc
        _ ≤ ∑' k : ℕ, (1/2 : ℝ)^k :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _
            (fun _ _ => by positivity)
        _ = _ := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    constructor
    · calc
        ‖w t‖ ≤ ∑ k ∈ Finset.range (L+1), ‖t^k • a k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range (L+1), A * (1/2 : ℝ)^k :=
          Finset.sum_le_sum fun k _ => (hTerm k).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz (hZ.trans (by linarith)) _) hA)
        _ ≤ A*2 := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hGeom hA
        _ ≤ C := by dsimp [C]; linarith [mul_nonneg hA (show 0 ≤ 2*K by positivity)]
    · intro n hn
      have hDiff : Complex.I • B n (w t) =
          w' t + t^L • (((L+1 : ℕ) : ℝ) • a (L+1)) := by
        simp only [w, map_sum, Finset.smul_sum, ContinuousLinearMap.map_smul_of_tower, w']
        rw [Finset.sum_range_succ]
        congr 1
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hk' : j+k+1 ≤ n := by have := Finset.mem_range.mp hk; omega
          rw [hRec k n hk', smul_comm Complex.I (t^k)]
        · rw [hRec L n hn, smul_comm Complex.I (t^L)]
      rw [hDiff, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg, norm_smul, norm_smul,
        norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ ((L+1 : ℕ) : ℝ))]
      calc
        _ ≤ |t|^L * (((L+1 : ℕ) : ℝ) * (A*(2*K)^(L+1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hANorm (L+1)) (by positivity))
            (by positivity)
        _ = ((L+1 : ℕ) : ℝ) * (A*(2*K)) * z^L := by
          dsimp [z]
          rw [pow_succ, mul_pow]
          ring
        _ ≤ (2 : ℝ)^L * (A*(2*K)) * (q/2)^L :=
          mul_le_mul (mul_le_mul_of_nonneg_right (fieldWindowPath_pow_bound L) (by positivity))
            (pow_le_pow_left₀ hz hZ L) (by positivity) (by positivity)
        _ = (A*(2*K))*q^L := by rw [mul_comm ((2 : ℝ)^L), mul_assoc, ← mul_pow]; ring
        _ ≤ C*q^L := mul_le_mul_of_nonneg_right
          (by dsimp [C]; linarith) (pow_nonneg hq.le _)

end QG.Scalar.Scattering
