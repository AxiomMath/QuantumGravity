import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickMovingGate
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

set_option maxHeartbeats 1000000

/-- At the attained length and moving cutoff, each momentum derivative loses
at most a fixed multiple of `ℓ / √K`. The polynomial prefactor includes the
original first-leg Fourier normalization. -/
theorem whiteWickAttained_powers {c₀ c₁ ν : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hν : 0 < ν) :
    ∃ D > 0, ∃ E > 0, ∀ᶠ K : ℝ in atTop, 1 ≤ K ∧
      ∀ {ℓ L : ℝ}, c₀ * K^(3/2 : ℝ) ≤ ℓ → ℓ ≤ c₁ * K^(3/2 : ℝ) →
        ν * K^(-1/4 : ℝ) ≤ L → L ≤ 1 →
        let s := ℓ/K
        let S := 2/((L/2)/s)
        let U := S * Real.sqrt (Real.log (2+S))
        let P := max (2*U) (2*s * ((L/2)^2)⁻¹)
        let V := (ℓ / (2*Real.pi))^(3/2 : ℝ) *
          ((U^5 * U^5) * ((S^(1/2 : ℝ) * Real.log (2+S)) * (L/2)^(-9/2 : ℝ)))
        1 ≤ ℓ ∧ 0 < L ∧ 1 ≤ U ∧ 1 ≤ P ∧ P ≤ ℓ ∧
        P/ℓ ≤ D * K^(-1/2 : ℝ) ∧ 0 ≤ V ∧ V ≤ E * K^17 := by
  let b := ν/2
  let S₀ := 2*c₁/b
  let H := 2+S₀
  let J := 2*H^(1/2 : ℝ)
  let U₀ := S₀*J^(1/2 : ℝ)
  let D := max (2*U₀/c₀) (2*b^(-2 : ℝ))
  let E := (c₁ / (2*Real.pi))^(3/2 : ℝ) *
    ((U₀^5 * U₀^5) * ((S₀^(1/2 : ℝ) * J) * b^(-9/2 : ℝ)))
  have hb : 0 < b := by positivity
  have hS₀ : 0 < S₀ := by positivity
  have hH : 0 < H := by positivity
  have hJ : 0 < J := by positivity
  have hU₀ : 0 < U₀ := by positivity
  have hD : 0 < D := lt_of_lt_of_le (by positivity : 0 < 2*U₀/c₀) (le_max_left _ _)
  have hE : 0 < E := by positivity
  refine ⟨D, hD, E, hE, ?_⟩
  have hLarge : ∀ᶠ K : ℝ in atTop, 1 ≤ c₀*K^(1/2 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).const_mul_atTop hc₀).eventually_ge_atTop 1
  have hSmall : ∀ᶠ K : ℝ in atTop, D*K^(-1/2 : ℝ) ≤ 1 := by
    have ht : Tendsto (fun K : ℝ => D*K^(-(1/2) : ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).const_mul D
    have h : ∀ᶠ K : ℝ in atTop, D*K^(-(1/2) : ℝ) < 1 := ht.eventually_lt_const zero_lt_one
    filter_upwards [h] with K hK using (by simpa only [neg_div] using hK.le)
  filter_upwards [eventually_ge_atTop (1:ℝ), hLarge, hSmall] with K hK hLarge hSmall
  refine ⟨hK, ?_⟩
  intro ℓ L hℓLo hℓHi hLLo hLHi s S U P V
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hHalf : 0 < L/2 := by
    have h := (mul_pos hν (Real.rpow_pos_of_pos hK₀ (-1/4 : ℝ))).trans_le hLLo
    positivity
  have hL : 0 < L := by linarith
  have hCut : b*K^(-1/4 : ℝ) ≤ L/2 := by dsimp [b]; linarith
  have hMulK : K^(3/2 : ℝ) = K^(1/2 : ℝ) * K := by
    rw [show (3/2 : ℝ) = 1/2+1 by norm_num, Real.rpow_add hK₀, Real.rpow_one]
  have hs₁ : 1 ≤ s := by
    change 1 ≤ ℓ/K
    apply (le_div_iff₀ hK₀).mpr
    simpa only [one_mul] using (calc
      1*K ≤ (c₀*K^(1/2 : ℝ))*K := mul_le_mul_of_nonneg_right hLarge hK₀.le
      _ = c₀*K^(3/2 : ℝ) := by rw [hMulK, mul_assoc]
      _ ≤ ℓ := hℓLo)
  have hs₀ : 0 < s := zero_lt_one.trans_le hs₁
  have hℓ₁ : 1 ≤ ℓ := hK.trans ((one_le_div hK₀).mp hs₁)
  have hℓ₀ : 0 < ℓ := zero_lt_one.trans_le hℓ₁
  have hS₁ : 1 ≤ S := by
    change 1 ≤ 2 / ((L/2)/s)
    apply (le_div_iff₀ (div_pos hHalf hs₀)).2
    have ht := (div_le_iff₀ hs₀).2 (show L/2 ≤ (1/2)*s by linarith)
    linarith
  have hS : 0 < S := zero_lt_one.trans_le hS₁
  have hLog : 1 ≤ Real.log (2+S) := by
    apply (show 1 ≤ Real.log 3 by linarith [Real.log_three_gt_d9]).trans
    exact Real.log_le_log (by norm_num) (by linarith)
  have hU : 1 ≤ U := one_le_mul_of_one_le_of_one_le hS₁ ((Real.one_le_sqrt).2 hLog)
  have hP : 1 ≤ P := by
    calc
      1 ≤ 2*U := by linarith
      _ ≤ P := le_max_left _ _
  have hsHi : s ≤ c₁*K^(1/2 : ℝ) := by
    change ℓ/K ≤ _
    apply (div_le_iff₀ hK₀).2
    simpa only [hMulK, mul_assoc] using hℓHi
  have hSHi : S ≤ S₀*K^(3/4 : ℝ) := by
    change 2/((L/2)/s) ≤ _
    rw [div_div_eq_mul_div]
    calc
      2*s/(L/2) ≤ (2*(c₁*K^(1/2 : ℝ)))/(b*K^(-1/4 : ℝ)) :=
        div_le_div₀ (by positivity) (by gcongr) (by positivity) hCut
      _ = S₀*K^(3/4 : ℝ) := by
        dsimp [S₀]
        rw [← mul_assoc 2 c₁, ← div_mul_div_comm,
          ← Real.rpow_sub hK₀]
        norm_num
  have hK₃₄ : 1 ≤ K^(3/4 : ℝ) := Real.one_le_rpow hK (by norm_num)
  have hHHi : 2+S ≤ H*K^(3/4 : ℝ) := by
    dsimp [H]
    nlinarith only [hSHi, hK₃₄]
  have hLogHi : Real.log (2+S) ≤ J*K^(3/8 : ℝ) := by
    calc
      _ ≤ (2+S)^(1/2 : ℝ)/(1/2) := Real.log_le_rpow_div (by positivity) (by norm_num)
      _ ≤ (H*K^(3/4 : ℝ))^(1/2 : ℝ)/(1/2) := by gcongr
      _ = _ := by
        dsimp [J]
        rw [Real.mul_rpow hH.le (by positivity), ← Real.rpow_mul hK₀.le]
        norm_num
        ring
  have hUHi : U ≤ U₀*K := by
    change S * Real.sqrt (Real.log (2+S)) ≤ _
    rw [Real.sqrt_eq_rpow]
    calc
      _ ≤ S₀*K^(3/4 : ℝ) * (J*K^(3/8 : ℝ))^(1/2 : ℝ) := by gcongr
      _ = U₀*K^(15/16 : ℝ) := by
        dsimp [U₀]
        rw [Real.mul_rpow hJ.le (by positivity), ← Real.rpow_mul hK₀.le]
        norm_num
        rw [mul_mul_mul_comm, ← Real.rpow_add hK₀]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_le hK (by norm_num : (15/16 : ℝ) ≤ 1))) hU₀.le
  have hInvPow {r : ℝ} (hr : r ≤ 0) : (L/2)^r ≤ b^r * K^((-1/4)*r) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hCut hr).trans_eq ?_
    rw [Real.mul_rpow hb.le (by positivity), ← Real.rpow_mul hK₀.le]
  have hKℓ : c₀*K ≤ ℓ*K^(-1/2 : ℝ) := by
    calc
      _ = (c₀*K^(3/2 : ℝ))*K^(-1/2 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hK₀]
        norm_num
      _ ≤ _ := by gcongr
  have hPHi : P ≤ ℓ * (D*K^(-1/2 : ℝ)) := by
    apply max_le
    · calc
        2*U ≤ 2*(U₀*K) := by gcongr
        _ = (2*U₀/c₀)*(c₀*K) := by field_simp
        _ ≤ (2*U₀/c₀)*(ℓ*K^(-1/2 : ℝ)) := by gcongr
        _ ≤ D*(ℓ*K^(-1/2 : ℝ)) := by
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ = _ := by ring
    · have hi := hInvPow (r := -2) (by norm_num)
      rw [show (-1/4:ℝ)*(-2) = 1/2 by norm_num, Real.rpow_neg hHalf.le,
        Real.rpow_two] at hi
      calc
        2*s*((L/2)^2)⁻¹ ≤ 2*s*(b^(-2 : ℝ)*K^(1/2 : ℝ)) := by gcongr
        _ = (2*b^(-2 : ℝ))*(ℓ*K^(-1/2 : ℝ)) := by
          dsimp [s]
          rw [div_eq_mul_inv, ← Real.rpow_neg_one K]
          rw [show (-1/2 : ℝ) = (-1:ℝ)+1/2 by norm_num, Real.rpow_add hK₀]
          ring
        _ ≤ D*(ℓ*K^(-1/2 : ℝ)) := by
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ = _ := by ring
  have hPℓ : P ≤ ℓ := hPHi.trans (mul_le_of_le_one_right hℓ₀.le hSmall)
  have hRatio : P/ℓ ≤ D*K^(-1/2 : ℝ) := (div_le_iff₀ hℓ₀).2 (by simpa only [mul_comm] using hPHi)
  refine ⟨hℓ₁, hL, hU, hP, hPℓ, hRatio, by positivity, ?_⟩
  have hNorm : (ℓ/(2*Real.pi))^(3/2 : ℝ) ≤ (c₁/(2*Real.pi))^(3/2 : ℝ)*K^3 := by
    calc
      _ ≤ ((c₁*K^(3/2 : ℝ))/(2*Real.pi))^(3/2 : ℝ) := by gcongr
      _ = (c₁/(2*Real.pi))^(3/2 : ℝ)*K^(9/4 : ℝ) := by
        rw [mul_div_right_comm, Real.mul_rpow (by positivity : 0 ≤ c₁/(2*Real.pi)) (by positivity),
          ← Real.rpow_mul hK₀.le]
        norm_num
      _ ≤ _ := by
        rw [← Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hK (by norm_num)) (by positivity)
  have hSqrt : S^(1/2 : ℝ) ≤ S₀^(1/2 : ℝ)*K := by
    calc
      _ ≤ (S₀*K^(3/4 : ℝ))^(1/2 : ℝ) := by gcongr
      _ = S₀^(1/2 : ℝ)*K^(3/8 : ℝ) := by
        rw [Real.mul_rpow hS₀.le (by positivity), ← Real.rpow_mul hK₀.le]
        norm_num
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left (by simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_le hK (by norm_num : (3/8 : ℝ) ≤ 1))) (by positivity)
  have hLogHi' : Real.log (2+S) ≤ J*K := hLogHi.trans (by
    exact mul_le_mul_of_nonneg_left (by simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hK (by norm_num : (3/8 : ℝ) ≤ 1))) hJ.le)
  have hLHi' : (L/2)^(-9/2 : ℝ) ≤ b^(-9/2 : ℝ)*K^2 := (hInvPow (by norm_num)).trans (by
    rw [← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hK (by norm_num)) (by positivity))
  calc
    V ≤ ((c₁/(2*Real.pi))^(3/2 : ℝ)*K^3) *
        (((U₀*K)^5 * (U₀*K)^5) * ((S₀^(1/2 : ℝ)*K * (J*K)) * (b^(-9/2 : ℝ)*K^2))) := by
      dsimp [V]
      gcongr
    _ = E*K^17 := by dsimp [E]; ring

end QG.Scalar.Laboratory
