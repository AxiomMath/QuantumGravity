import QG.Scalar.Measurements.Stations.Readout.StationReservedScale
import QG.Scalar.Measurements.Survey.Estimation.PilotRiskRates

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares Filter
open scoped Topology

set_option autoImplicit false

/-- The registered reader width, row count and comparison rates satisfy
the switched-reader inequalities with accumulation index `N`. -/
theorem stationReaderScale {b γ M U L₀ : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    (hM : γ ≤ M) (hU : 1 ≤ U) (hL₀ : 1 ≤ L₀) :
    ∀ᶠ N : ℕ in atTop, ∀ (k : Scale N) (r : ℕ), (r:ℝ) ≤ γ*N → (k.cols:ℝ)*k.s ≤ γ*(N:ℝ)^2 →
    let d := (k.cols:ℝ)
    let σ := stationReaderWidth k b/2
    let ω := (N:ℝ)/b
    let ε := (Real.sqrt d)⁻¹
    let δ := pilotDecay N (11/4)
    let ν := pilotDecay N (3/2)
    0 ≤ ε ∧ ε ≤ 1 ∧ 1 ≤ d*ε^2 ∧ σ*ω*d ≤ M ∧
      L₀*(ω*σ) ≤ 1 ∧ 8*L₀^3*(L₀*(ω*σ)) ≤ 1/2 ∧
      0 ≤ δ ∧ Real.sqrt 2*δ ≤ ν ∧ 0 ≤ ν ∧ ν ≤ 1/2 ∧ ν ≤ ε ∧
      Fintype.card (QG.Canonical.StationRows.Group k r) + 1 ≤ 2^N ∧
      (N:ℝ)*(2*U*(Real.sqrt 2*δ)) ≤ ν := by
  have hNat : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLogDecay : Tendsto (fun N : ℕ => pilotDecay N (1/4)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp hNat
  have hLogLimit : Tendsto (fun N : ℕ => (2*U*Real.sqrt 2)*pilotDecay N (1/4)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hLogDecay.const_mul (2*U*Real.sqrt 2)
  have hCountLimit :
      Tendsto (fun N : ℕ => (5*γ+1)*((N:ℝ)^2/(2:ℝ)^N)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ) < 2)).const_mul (5*γ+1)
  filter_upwards [hNat.eventually_ge_atTop (8:ℝ), hNat.eventually_ge_atTop γ,
    hNat.eventually_ge_atTop L₀, hNat.eventually_ge_atTop (8*L₀^4),
    hLogLimit.eventually_le_const (by norm_num : (0:ℝ) < 1),
    hCountLimit.eventually_le_const (by norm_num : (0:ℝ) < 1)]
    with N hN₈ hNγ hNL hNClose hLogSmall hCountSmall
  intro k r hRows hCols d σ ω ε δ ν
  have hN₂ : 2 ≤ N := by exact_mod_cast (show (2:ℝ) ≤ N by linarith only [hN₈])
  have hN : 0 < N := lt_of_lt_of_le (by decide : 0 < 2) hN₂
  have hN₀ : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hN₁ : (1:ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hs₁ : (1:ℝ) ≤ k.s := Nat.one_le_cast.mpr k.usable.1
  have hd : 1 ≤ d := Nat.one_le_cast.mpr k.usable.2.2.2
  have hd₀ : 0 < d := zero_lt_one.trans_le hd
  have hLNonneg : 0 ≤ L₀ := zero_le_one.trans hL₀
  have hSqrt : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd₀
  have hε₀ : 0 ≤ ε := inv_nonneg.mpr hSqrt.le
  have hε₁ : ε ≤ 1 := (inv_le_one₀ hSqrt).mpr (by simpa using Real.sqrt_le_sqrt hd)
  have hEnergy : d*ε^2 = 1 := by
    dsimp only [ε]
    rw [inv_pow, Real.sq_sqrt hd₀.le, mul_inv_cancel₀ hd₀.ne']
  have hWidth : ω*σ = (k.s:ℝ)/(2*(N:ℝ)^2) := by
    dsimp only [ω, σ, stationReaderWidth]
    field_simp [hb.ne', hN₀.ne']
  have hCapacity : σ*ω*d ≤ M := calc
    _ = (k.s:ℝ)*d/(2*(N:ℝ)^2) := by rw [mul_comm σ ω, hWidth]; ring
    _ ≤ γ*(N:ℝ)^2/(2*(N:ℝ)^2) := div_le_div_of_nonneg_right (by simpa only [d, mul_comm] using hCols)
      (by positivity)
    _ = γ/2 := by field_simp [hN₀.ne']
    _ ≤ M := by linarith only [hγ, hM]
  have hBand := (div_le_iff₀ (sq_pos_of_pos hN₀)).1 (stationReserved_bandRatio k hN₂)
  rw [show 48/(N:ℝ)*(N:ℝ)^2 = 48*(N:ℝ) by field_simp] at hBand
  have hsN : (k.s:ℝ) ≤ N := by
    apply le_of_sq_le_sq _ hN₀.le
    calc
      (k.s:ℝ)^2 ≤ 8*(N:ℝ) := by linarith only [hBand]
      _ ≤ (N:ℝ)^2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hN₈ hN₀.le
  have hShort : ω*σ ≤ 1/(2*(N:ℝ)) := calc
    _ = (k.s:ℝ)/(2*(N:ℝ)^2) := hWidth
    _ ≤ (N:ℝ)/(2*(N:ℝ)^2) := div_le_div_of_nonneg_right hsN (by positivity)
    _ = _ := by field_simp [hN₀.ne']
  have hWindow : L₀*(ω*σ) ≤ 1 := calc
    _ ≤ L₀*(1/(2*(N:ℝ))) := mul_le_mul_of_nonneg_left hShort hLNonneg
    _ ≤ (N:ℝ)*(1/(2*(N:ℝ))) := mul_le_mul_of_nonneg_right hNL (by positivity)
    _ = 1/2 := by field_simp [hN₀.ne']
    _ ≤ _ := by norm_num
  have hClose : 8*L₀^3*(L₀*(ω*σ)) ≤ 1/2 := calc
    _ ≤ 8*L₀^3*(L₀*(1/(2*(N:ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hShort hLNonneg) (by positivity)
    _ = (4*L₀^4)/(N:ℝ) := by field_simp [hN₀.ne']; ring
    _ ≤ _ := (div_le_iff₀ hN₀).mpr (by linarith only [hNClose])
  have hδ : 0 ≤ δ := (pilotDecay_pos hN _).le
  have hν : 0 ≤ ν := (pilotDecay_pos hN _).le
  have hHalf : ν ≤ 1/2 := calc
    ν ≤ pilotDecay N 1 := pilotDecay_antitone hN (by norm_num)
    _ = 1/(N:ℝ) := by simp [pilotDecay, Real.rpow_neg hN₀.le, one_div]
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by linarith only [hN₈])
  have hdN : d ≤ (N:ℝ)^3 := calc
    d ≤ (k.cols:ℝ)*k.s := le_mul_of_one_le_right hd₀.le hs₁
    _ ≤ γ*(N:ℝ)^2 := hCols
    _ ≤ (N:ℝ)*(N:ℝ)^2 := mul_le_mul_of_nonneg_right hNγ (sq_nonneg _)
    _ = _ := by ring
  have hSqrtN : Real.sqrt d ≤ (N:ℝ)^(3/2:ℝ) := calc
    _ ≤ Real.sqrt ((N:ℝ)^3) := Real.sqrt_le_sqrt hdN
    _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hN₀.le]; norm_num
  have hνε : ν ≤ ε := by
    change pilotDecay N (3/2) ≤ (Real.sqrt d)⁻¹
    rw [pilotDecay, Real.rpow_neg hN₀.le]
    exact inv_anti₀ hSqrt hSqrtN
  have hGrowth : pilotDecay N (-1) = (N:ℝ) := by norm_num [pilotDecay]
  have hDecay : (N:ℝ)*δ = pilotDecay N (1/4)*ν := by
    dsimp only [δ, ν]
    rw [← hGrowth, pilotDecay_mul hN, pilotDecay_mul hN]
    norm_num
  have hLog : (N:ℝ)*(2*U*(Real.sqrt 2*δ)) ≤ ν := calc
    _ = (2*U*Real.sqrt 2)*((N:ℝ)*δ) := by ring
    _ = ((2*U*Real.sqrt 2)*pilotDecay N (1/4))*ν := by rw [hDecay]; ring
    _ ≤ 1*ν := mul_le_mul_of_nonneg_right hLogSmall hν
    _ = _ := one_mul _
  have hδν : Real.sqrt 2*δ ≤ ν := by
    have hFactor : 1 ≤ (N:ℝ)*(2*U) :=
      (show 1 ≤ 2*U by linarith only [hU]).trans (le_mul_of_one_le_left (by positivity) hN₁)
    have h := le_mul_of_one_le_left (mul_nonneg (Real.sqrt_nonneg 2) hδ) hFactor
    exact h.trans (by simpa only [mul_assoc] using hLog)
  have hCount : Fintype.card (QG.Canonical.StationRows.Group k r) + 1 ≤ 2^N := by
    have hPolynomial : (Fintype.card (QG.Canonical.StationRows.Group k r):ℝ) + 1 ≤
        (5*γ+1)*(N:ℝ)^2 := by
      simp only [QG.Canonical.StationRows.Group, Fintype.card_prod, Fintype.card_fin,
        Nat.cast_mul, Nat.cast_ofNat]
      have hProd := mul_le_mul hsN (mul_le_mul_of_nonneg_left hRows (by norm_num : (0:ℝ) ≤ 5))
        (mul_nonneg (by norm_num) (Nat.cast_nonneg r)) hN₀.le
      have hSquare : 1 ≤ (N:ℝ)^2 := one_le_pow₀ hN₁
      nlinarith only [hProd, hSquare]
    have hExponential : (5*γ+1)*(N:ℝ)^2 ≤ (2:ℝ)^N := by
      have hScaled : (5*γ+1)*(N:ℝ)^2/(2:ℝ)^N ≤ 1 := by
        rw [mul_div_assoc]
        exact hCountSmall
      simpa only [one_mul] using
        (div_le_iff₀ (pow_pos (by norm_num : (0:ℝ) < 2) N)).mp hScaled
    exact_mod_cast hPolynomial.trans hExponential
  exact ⟨hε₀, hε₁, hEnergy.ge, hCapacity, hWindow, hClose, hδ, hδν, hν, hHalf, hνε, hCount, hLog⟩

end QG.Scalar.Measurements.Stations
