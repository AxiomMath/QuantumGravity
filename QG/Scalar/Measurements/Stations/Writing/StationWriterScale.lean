import QG.Scalar.Measurements.Stations.Readout.StationReservedScale

/-! Exact writing width, graph scale and absorption of the ordinary comparison error. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares Filter

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- The installed density bounds make the small-angle and cubic tests
uniform. The pulse width uses the active count, including all five disks. -/
theorem stationWriterScale {ρ γ b L₀ : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ)
    (hb : 0 < b) (hL : 1 ≤ L₀) {ξ : ℕ → ℝ}
    (hξ : rapid atTop (fun N : ℕ => (N:ℝ)) ξ) :
    ∀ᶠ N : ℕ in atTop, ∀ (k : Scale N), ρ*N ≤ (k.rows:ℝ) → (k.rows:ℝ) ≤ γ*N →
    (k.cols:ℝ)*k.s ≤ γ*(N:ℝ)^2 →
    let d := (5*k.rows*k.cols:ℝ)
    let σ := stationWriterWidth k b/2
    let ω := (N:ℝ)/b
    let ε := (Real.sqrt d)⁻¹
    σ = b/(2*N*d) ∧ ε ≤ 1 ∧ 1 ≤ d*ε^2 ∧ σ*ω*d = 1/2 ∧
      L₀*(ω*σ) ≤ 1 ∧ 8*L₀^3*(L₀*(ω*σ)) ≤ 1/2 ∧ ξ N ≤ k.s*ε^3 ∧
      ∀ {M X : ℝ}, 0 ≤ M → |X| ≤ M*N*k.m/(k.s*b) → σ*|X| ≤ M := by
  obtain ⟨B,hB,hBound⟩ := hξ 10 (by norm_num)
  have hCast : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hBound, hCast.eventually_ge_atTop 1,
    hCast.eventually_ge_atTop (8*L₀^4/ρ), hCast.eventually_ge_atTop (B*(5*γ^2)^3)]
    with N hErr hN₁ hN₂ hN₃
  intro k hRows hRows' hCols d σ ω ε
  have hN := zero_lt_one.trans_le hN₁
  have hs : 1 ≤ (k.s:ℝ) := Nat.one_le_cast.mpr k.usable.1
  have hc : 1 ≤ (k.cols:ℝ) := Nat.one_le_cast.mpr k.usable.2.2.2
  have hd : 1 ≤ d :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
      (Nat.one_le_cast.mpr k.usable.2.2.1)) hc
  have hD := zero_lt_one.trans_le hd
  have hs₀ := zero_lt_one.trans_le hs
  have hRoot := Real.one_le_sqrt.mpr hd
  have hd₀ : 8*L₀^4 ≤ d := by
    calc
      _ ≤ ρ*N := by simpa only [mul_comm ρ] using (div_le_iff₀ hρ).mp hN₂
      _ ≤ k.rows := hRows
      _ ≤ 5*(k.rows:ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)
      _ ≤ d := le_mul_of_one_le_right (by positivity) hc
  have hCount : (k.m:ℝ) = k.s*d := by
    simp only [Scale.m, d, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hTime : σ = b/(2*N*d) := by
    dsimp only [σ,stationWriterWidth]
    rw [hCount]
    field_simp
  have hExact : ω*σ = 1/(2*d) := by
    rw [hTime]
    dsimp only [ω]
    field_simp
  refine ⟨hTime,inv_le_one_of_one_le₀ hRoot,?_,?_,?_,?_,?_,?_⟩
  · dsimp only [ε]
    rw [inv_pow,Real.sq_sqrt hD.le,mul_inv_cancel₀ hD.ne']
  · rw [mul_comm σ,hExact]
    field_simp
  · rw [hExact,← mul_div_assoc,mul_one]
    have h₁ : L₀ ≤ L₀^4 := by simpa using pow_le_pow_right₀ hL (show 1 ≤ (4:ℕ) by decide)
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hd₀,h₁,hL]
  · rw [hExact,← mul_div_assoc,← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hd₀]
  · have hd' : d ≤ 5*γ^2*(N:ℝ)^3 := by
      have hu := (le_mul_of_one_le_right (Nat.cast_nonneg _) hs).trans hCols
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hRows' (by norm_num)) hu
        (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
    have hRoot' : Real.sqrt d ≤ d := by nlinarith only [Real.sq_sqrt hD.le, hRoot]
    rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),Real.rpow_neg (Nat.cast_nonneg _),
      show (10:ℝ) = ↑(10:ℕ) by norm_num,Real.rpow_natCast] at hErr
    refine (le_abs_self _).trans (hErr.trans ?_)
    apply le_trans _ (le_mul_of_one_le_left (show 0 ≤ ε^3 by dsimp only [ε]; positivity) hs)
    rw [← div_eq_mul_inv,show ε^3 = 1/(Real.sqrt d)^3 by simp only [ε,inv_pow,one_div]]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      _ ≤ B*(5*γ^2*(N:ℝ)^3)^3 := by gcongr; exact hRoot'.trans hd'
      _ = B*(5*γ^2)^3*(N:ℝ)^9 := by ring
      _ ≤ (N:ℝ)*N^9 := mul_le_mul_of_nonneg_right hN₃ (by positivity)
      _ = _ := by ring
  · intro M X hM hX
    rw [hTime]
    refine (mul_le_mul_of_nonneg_left hX (by positivity)).trans ?_
    rw [hCount]
    exact le_trans (le_of_eq (show _ = M/2 by field_simp)) (half_le_self hM)

end QG.Scalar.Measurements.Stations
