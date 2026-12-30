import QG.ScalarModel.Shares

/-! The physical writer gain at the inverse square-root cell scale. -/

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares Filter

set_option autoImplicit false

theorem stationAppliedGain {K A ρ : ℝ} (hK : 1 ≤ K) (hA : 0 < A) (hρ : 0 < ρ)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ R ≥ (1:ℝ), ∀ {ξ : ℕ → ℝ}, rapid atTop (fun N : ℕ => (N:ℝ)) ξ →
    ∀ᶠ N : ℕ in atTop, ∀ (k : Scale N), ρ*N ≤ (k.rows:ℝ) →
    (k.rows:ℝ) ≤ γ*N → (k.cols:ℝ)*k.s ≤ γ*(N:ℝ)^2 →
    let d := (5*k.rows*k.cols:ℝ)
    let ε := (Real.sqrt d)⁻¹
    ∀ {σ b x : ℝ}, 0 < b → b/(A*N*d) ≤ σ →
    σ*x ≤ Real.sqrt k.s * (K*ε) + k.s*(K*ε^2) + ξ N →
    x ≤ R*N*Real.sqrt k.m/b := by
  let R := max 1 (A*(2*K+1))
  refine ⟨R, le_max_left _ _, ?_⟩
  intro ξ hξ
  obtain ⟨C, hC, hDecay⟩ := hξ 4 (by norm_num)
  have hNat : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hDecay, hNat.eventually_ge_atTop (2:ℝ),
    hNat.eventually_ge_atTop (8/(5*ρ)^2), hNat.eventually_ge_atTop (5*γ^2*C)]
    with N hDecayN hN hLogSize hErrorSize
  intro k hRows hRowsUpper hColsUpper d ε σ b x hb hWidth hBudget
  have hN₀ : (0:ℝ) < N := by linarith only [hN]
  have hs : (1:ℝ) ≤ k.s := Nat.one_le_cast.mpr k.usable.1
  have hs₀ : (0:ℝ) ≤ k.s := Nat.cast_nonneg _
  have hCols : (1:ℝ) ≤ k.cols := Nat.one_le_cast.mpr k.usable.2.2.2
  have hRows₀ : (0:ℝ) ≤ k.rows := Nat.cast_nonneg _
  have hdLower : 5*ρ*N ≤ d := calc
    _ = 5*(ρ*N) := by ring
    _ ≤ 5*(k.rows:ℝ) := mul_le_mul_of_nonneg_left hRows (by norm_num)
    _ ≤ d := le_mul_of_one_le_right (by positivity) hCols
  have hd : 0 < d := (show 0 < 5*ρ*(N:ℝ) by positivity).trans_le hdLower
  have hm : (k.m:ℝ) = k.s*d := by
    simp only [d, Scale.m, Nat.cast_mul, Nat.cast_ofNat]
    ring
  -- The logarithmic cap on the band count is eventually below the cell count.
  have hLogDomain : 0 ≤ 2+(N:ℝ) := by positivity
  have hLog := Real.log_le_rpow_div hLogDomain (show (0:ℝ) < 1/2 by norm_num)
  rw [← Real.sqrt_eq_rpow] at hLog
  have hBand : (k.s:ℝ) ≤ 2*Real.sqrt (2+(N:ℝ)) := by
    linarith only [k.usable.2.1, hLog]
  have hBandSq := pow_le_pow_left₀ hs₀ hBand 2
  rw [mul_pow, Real.sq_sqrt hLogDomain] at hBandSq
  have hSize : 8 ≤ (N:ℝ)*(5*ρ)^2 := (div_le_iff₀ (by positivity)).mp hLogSize
  have hsd : (k.s:ℝ) ≤ d := by
    apply le_trans _ hdLower
    apply le_of_sq_le_sq _ (by positivity)
    calc
      (k.s:ℝ)^2 ≤ 8*(N:ℝ) := by linarith only [hBandSq, hN]
      _ ≤ ((N:ℝ)*(5*ρ)^2)*N := mul_le_mul_of_nonneg_right hSize hN₀.le
      _ = (5*ρ*N)^2 := by ring
  have hsMode : (k.s:ℝ) ≤ Real.sqrt k.m := calc
    _ = Real.sqrt ((k.s:ℝ)^2) := (Real.sqrt_sq hs₀).symm
    _ ≤ Real.sqrt (k.s*d) := Real.sqrt_le_sqrt (by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left hsd hs₀)
    _ = _ := by rw [hm]
  -- The upper densities turn the signed rapid remainder into a bounded cell error.
  have hColsBound : (k.cols:ℝ) ≤ γ*(N:ℝ)^2 :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hs).trans hColsUpper
  have hdUpper : d ≤ (5*γ^2)*(N:ℝ)^3 := calc
    _ ≤ (5*(γ*N))*(γ*(N:ℝ)^2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hRowsUpper (by norm_num)) hColsBound
        (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring
  have hDecayDiv : |ξ N| ≤ C/(N:ℝ)^4 := by
    change |ξ N| ≤ C*|(N:ℝ)^(-(4:ℝ))| at hDecayN
    rw [abs_of_nonneg (Real.rpow_nonneg hN₀.le _)] at hDecayN
    simpa only [Real.rpow_neg hN₀.le,
      show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast, div_eq_mul_inv] using hDecayN
  have hError : d*ξ N ≤ 1 := calc
    _ ≤ d*|ξ N| := mul_le_mul_of_nonneg_left (le_abs_self _) hd.le
    _ ≤ ((5*γ^2)*(N:ℝ)^3)*(C/(N:ℝ)^4) :=
      mul_le_mul hdUpper hDecayDiv (abs_nonneg _) (by positivity)
    _ = (5*γ^2*C)/(N:ℝ) := by field_simp
    _ ≤ 1 := (div_le_iff₀ hN₀).2 (by simpa only [one_mul] using hErrorSize)
  have hSqrtD : 0 < Real.sqrt d := Real.sqrt_pos.2 hd
  have hLinearScale : d*ε = Real.sqrt d := by
    change d*(Real.sqrt d)⁻¹ = Real.sqrt d
    rw [← div_eq_mul_inv]
    exact (div_eq_iff hSqrtD.ne').2 (by rw [← pow_two, Real.sq_sqrt hd.le])
  have hQuadraticScale : d*ε^2 = 1 := by
    change d*((Real.sqrt d)⁻¹)^2 = 1
    rw [inv_pow, Real.sq_sqrt hd.le, mul_inv_cancel₀ hd.ne']
  have hLinear : d*(Real.sqrt k.s * (K*ε)) = K*Real.sqrt k.m := calc
    _ = K*(Real.sqrt k.s*(d*ε)) := by ring
    _ = _ := by rw [hLinearScale, hm, Real.sqrt_mul hs₀]
  have hQuadratic : d*((k.s:ℝ)*(K*ε^2)) = K*k.s := calc
    _ = K*k.s*(d*ε^2) := by ring
    _ = _ := by rw [hQuadraticScale, mul_one]
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hScaled : d*(σ*x) ≤ (2*K+1)*Real.sqrt k.m := calc
    _ ≤ d*(Real.sqrt k.s * (K*ε) + k.s*(K*ε^2) + ξ N) :=
      mul_le_mul_of_nonneg_left hBudget hd.le
    _ = K*Real.sqrt k.m + K*k.s + d*ξ N := by rw [mul_add, mul_add, hLinear, hQuadratic]
    _ ≤ K*Real.sqrt k.m + K*Real.sqrt k.m + Real.sqrt k.m :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsMode hK₀))
        (hError.trans (hs.trans hsMode))
    _ = _ := by ring
  have hR₀ : 0 ≤ R := zero_le_one.trans (le_max_left _ _)
  by_cases hx : 0 ≤ x
  · have hWidth' : b ≤ σ*(A*N*d) := (div_le_iff₀ (by positivity)).mp hWidth
    apply (le_div_iff₀ hb).2
    calc
      x*b = b*x := mul_comm _ _
      _ ≤ σ*(A*N*d)*x := mul_le_mul_of_nonneg_right hWidth' hx
      _ = (A*N)*(d*(σ*x)) := by ring
      _ ≤ (A*N)*((2*K+1)*Real.sqrt k.m) :=
        mul_le_mul_of_nonneg_left hScaled (by positivity)
      _ = (A*(2*K+1))*((N:ℝ)*Real.sqrt k.m) := by ring
      _ ≤ R*((N:ℝ)*Real.sqrt k.m) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = _ := (mul_assoc _ _ _).symm
  · exact (le_of_not_ge hx).trans (by positivity)

end QG.Scalar.Measurements.Stations
