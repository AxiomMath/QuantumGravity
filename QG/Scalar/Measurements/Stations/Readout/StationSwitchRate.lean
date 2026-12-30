import QG.Scalar.Measurements.Stations.Readout.StationReaderScale

/-! Joint writer and reader switch tolerances at logarithmic band count. -/

noncomputable section
namespace QG.Scalar.Measurements.Stations

open Filter QG.ScalarModel QG.ScalarModel.Shares QG.Canonical

set_option autoImplicit false
set_option maxHeartbeats 1100000

private theorem switchRate_band {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∀ᶠ N : ℕ in atTop, ∀ k : Scale N, B^2*(k.s:ℝ)^5 ≤ A^3*N := by
  have hLog := isLittleO_log_rpow_rpow_atTop 5 (by norm_num : (0:ℝ) < 1)
  have hShift : Tendsto (fun N : ℕ => 2+(N:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ),
    hShift.eventually (hLog.bound (by positivity : 0 < A^3/(2*B^2)))] with N hn h
  intro k
  have h₂ : (2:ℝ) ≤ N := by exact_mod_cast hn
  have hN : 0 < 2+(N:ℝ) := by positivity
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg _) k.usable.2.1 5
  change ‖Real.log (2+(N:ℝ)) ^ (5:ℝ)‖ ≤ A^3/(2*B^2)*‖(2+(N:ℝ)) ^ (1:ℝ)‖ at h
  rw [Real.rpow_one,Real.norm_of_nonneg hN.le,Real.rpow_ofNat,Real.norm_eq_abs] at h
  have hu := hs.trans ((le_abs_self _).trans h)
  calc
    _ ≤ B^2*(A^3/(2*B^2)*(2+(N:ℝ))) := mul_le_mul_of_nonneg_left hu (sq_nonneg B)
    _ = A^3*((2+(N:ℝ))/2) := by field_simp
    _ ≤ A^3*N := mul_le_mul_of_nonneg_left (by linarith only [h₂]) (by positivity)

private theorem switchRate_cost {N : ℕ} (hn : 0 < N)
    {A B s d : ℝ} (hA : 0 < A) (hs : 0 < s) (hd : 0 < d)
    (hBand : B^2*s^5 ≤ A^3*N)
    (p q r : ℕ) (hr : 2*q+r+1 = 3*p)
    (hSize : A*(N:ℝ)^p ≤ d*s) :
    B*s*(N:ℝ)^q*(Real.sqrt d)⁻¹^3 ≤ pilotDecay N (r/2) := by
  have hn' : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have hPower : (pilotDecay N (r/2))^2 = ((N:ℝ)^r)⁻¹ := by
    rw [pilotDecay_pow,show (r:ℝ)/2*(2:ℕ) = r by push_cast; ring,
      pilotDecay_nat,zpow_neg,zpow_natCast]
  have hCap : (B*s*(N:ℝ)^q)^2*(N:ℝ)^r ≤ d^3 := by
    apply le_of_mul_le_mul_right _ (pow_pos hs 3)
    calc
      _ = (B^2*s^5)*(N:ℝ)^(2*q+r) := by
        rw [pow_add, Nat.mul_comm 2 q, pow_mul]; ring
      _ ≤ (A^3*N)*(N:ℝ)^(2*q+r) := mul_le_mul_of_nonneg_right hBand (by positivity)
      _ = (A*(N:ℝ)^p)^3 := by
        rw [mul_pow,← pow_mul,Nat.mul_comm p 3,← hr,pow_succ]; ring
      _ ≤ (d*s)^3 := pow_le_pow_left₀ (by positivity) hSize _
      _ = d^3*s^3 := mul_pow _ _ _
  apply le_of_sq_le_sq _ (pilotDecay_pos hn _).le
  rw [mul_pow,hPower,← pow_mul,show 3*2 = 2*3 by decide,pow_mul,inv_pow,Real.sq_sqrt hd.le,
    inv_pow,← div_eq_mul_inv,div_le_iff₀ (pow_pos hd 3),inv_mul_eq_div]
  exact (le_div_iff₀ (pow_pos hn' _)).mpr hCap

/-- The two switch sums obey separate deterministic bounds, uniformly
in the enabled list including the unused rows and all five disks. -/
theorem stationSwitchRate {ρ κ γ K K' : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) (hγ : 0 < γ)
    (hK : 1 ≤ K) (hK' : 1 ≤ K') :
    ∀ᶠ N : ℕ in atTop, ∀ {k : Scale N} (A : StationRows.Layout k),
      ρ*N ≤ (k.rows:ℝ) → κ*(N:ℝ)^2 ≤ (k.cols:ℝ)*k.s → (A.rows:ℝ) ≤ γ*N →
    ∀ j ≤ Fintype.card (StationRows.Group k A.rows),
    let ε := (Real.sqrt (5*k.rows*k.cols:ℝ))⁻¹
    let ε' := (Real.sqrt k.cols)⁻¹
    k.s*(K*ε^3) ≤ pilotDecay N 4 ∧ (j:ℝ)*(K'*ε'^3) ≤ pilotDecay N (3/2) := by
  have hK₀ := zero_lt_one.trans_le hK
  have hK₁ := zero_lt_one.trans_le hK'
  have hA : 0 < 5*ρ*κ := by positivity
  have hB : 0 < 5*γ*K' := by positivity
  filter_upwards [eventually_gt_atTop (0:ℕ),switchRate_band hA hK₀,switchRate_band hκ hB]
    with N hn hWriter hReader
  intro k A hRows hCols hFull j hj ε ε'
  have hs : (0:ℝ) < k.s := Nat.cast_pos.mpr k.usable.1
  have hd : (0:ℝ) < k.cols := Nat.cast_pos.mpr k.usable.2.2.2
  have hSize : 5*ρ*κ*(N:ℝ)^3 ≤ 5*k.rows*k.cols*(k.s:ℝ) := calc
    _ = 5*(ρ*N)*(κ*(N:ℝ)^2) := by ring
    _ ≤ 5*(k.rows:ℝ)*((k.cols:ℝ)*k.s) := by gcongr
    _ = _ := by ring
  have hr : (0:ℝ) < k.rows := Nat.cast_pos.mpr k.usable.2.2.1
  have hj' : (j:ℝ) ≤ 5*(k.s:ℝ)*(γ*N) := by
    have hj₀ : (j:ℝ) ≤ (Fintype.card (StationRows.Group k A.rows):ℝ) := Nat.cast_le.mpr hj
    simp only [StationRows.Group, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at hj₀
    apply hj₀.trans
    rw [← mul_assoc, mul_comm (k.s:ℝ) 5]
    exact mul_le_mul_of_nonneg_left hFull (by positivity)
  constructor
  · have hW := switchRate_cost hn hA hs (by positivity) (hWriter k) 3 0 8 (by decide) hSize
    simpa only [ε, pow_zero, mul_one, Nat.cast_ofNat, show (8:ℝ)/2 = 4 by norm_num,
      mul_comm, mul_assoc, mul_left_comm] using hW
  · calc
      _ ≤ 5*(k.s:ℝ)*(γ*N)*(K'*ε'^3) := mul_le_mul_of_nonneg_right hj' (by dsimp only [ε']; positivity)
      _ = (5*γ*K')*(k.s:ℝ)*(N:ℝ)^1*(Real.sqrt k.cols)⁻¹^3 := by dsimp only [ε']; ring
      _ ≤ _ := by
        simpa only [Nat.cast_ofNat] using switchRate_cost hn hκ hs hd (hReader k) 2 1 3
          (by decide) hCols

end QG.Scalar.Measurements.Stations
