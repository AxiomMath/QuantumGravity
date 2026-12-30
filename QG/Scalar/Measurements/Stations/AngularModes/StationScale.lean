import QG.ScalarModel.Shares

/-! Counts for the fixed-level station array with prescribed upper densities. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter QG.ScalarModel.Shares
open scoped Topology

set_option autoImplicit false

/-- The chosen integer number of bands tends to infinity with the scale. -/
theorem stationBands_tendsto : Tendsto (fun N : ℕ => ⌊Real.log (2 + (N : ℝ))⌋₊) atTop atTop := by
  have hCast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop (2 : ℝ) hCast)
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [hLog.eventually_ge_atTop (m : ℝ)] with N hN
  exact Nat.le_floor hN

private theorem floor_half_bounds {x : ℝ} (hx : 2 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) ∧ (⌊x⌋₊ : ℝ) ≤ x :=
  ⟨by linarith [Nat.lt_floor_add_one x], Nat.floor_le (by linarith)⟩

/-- One threshold on the cap and one on the scale suffice for every cap
above that threshold. The chosen array itself is determined by the scale,
the prescribed level and the upper row and column densities. -/
theorem stationScale_exists (level : ℕ) (hLevel : 14 ≤ level)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ k : Scale N,
      k.level = level ∧ k.s = ⌊Real.log (2 + (N : ℝ))⌋₊ ∧
      (ρ/2)*N ≤ (k.rows : ℝ) ∧ (k.rows : ℝ) ≤ ρ*N ∧
      (δ/2)*(N : ℝ)^2 ≤ (k.cols : ℝ)*k.s ∧ (k.cols : ℝ)*k.s ≤ δ*(N : ℝ)^2 ∧
      ∀ C ≥ C₀, Adequate k C ∧ (N : ℝ)^3/C ≤ (k.qubits : ℝ) ∧ (k.qubits : ℝ) ≤ C*(N : ℝ)^3 := by
  let C₀ := 1 + (level : ℝ) + ρ + δ + ρ*δ + 2/ρ + 2/δ + 16/(ρ*δ)
  have hLevel₀ : 0 ≤ (level : ℝ) := Nat.cast_nonneg level
  have hProduct₀ : 0 ≤ ρ*δ := by positivity
  have hRinv : 0 ≤ 2/ρ := by positivity
  have hCinv : 0 ≤ 2/δ := by positivity
  have hPinv : 0 ≤ 16/(ρ*δ) := by positivity
  have hC₀ : 1 ≤ C₀ := by
    dsimp only [C₀]
    linarith only [hLevel₀, hρ, hδ, hProduct₀, hRinv, hCinv, hPinv]
  have hCast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hN : ∀ᶠ N : ℕ in atTop, max 1 (max (2/ρ) (4/δ)) ≤ (N : ℝ) ∧
      2 ≤ ⌊Real.log (2 + (N : ℝ))⌋₊ :=
    (hCast.eventually_ge_atTop _).and (stationBands_tendsto.eventually_ge_atTop 2)
  obtain ⟨N₀, hTail⟩ := eventually_atTop.1 hN
  refine ⟨C₀, hC₀, N₀, fun N hN => ?_⟩
  let s := ⌊Real.log (2 + (N : ℝ))⌋₊
  let rows := ⌊ρ*(N : ℝ)⌋₊
  let cols := ⌊δ*(N : ℝ)^2/(s : ℝ)⌋₊
  obtain ⟨hBound, hs⟩ := hTail N hN
  have hN₁ : (1 : ℝ) ≤ N := (le_max_left _ _).trans hBound
  have hNPos : (0 : ℝ) < N := by linarith
  have hsPos : 0 < s := lt_of_lt_of_le (by decide : 0 < 2) hs
  have hsReal : 0 < (s : ℝ) := Nat.cast_pos.mpr hsPos
  have hsLog : (s : ℝ) ≤ Real.log (2+(N : ℝ)) := Nat.floor_le (Real.log_nonneg (by linarith))
  have hsUpper : (s : ℝ) ≤ 2*(N : ℝ) := by
    linarith [hsLog, Real.log_le_sub_one_of_pos (show 0 < 2 + (N : ℝ) by positivity)]
  have hRowsArg : 2 ≤ ρ*(N : ℝ) := by
    have h := ((le_max_left (2/ρ) (4/δ)).trans (le_max_right (1 : ℝ) _)).trans hBound
    simpa only [mul_comm ρ] using (div_le_iff₀ hρ).mp h
  have hColArg : 2 ≤ δ*(N : ℝ)^2/(s : ℝ) := by
    have h := ((le_max_right (2/ρ) (4/δ)).trans (le_max_right (1 : ℝ) _)).trans hBound
    have hMul := (div_le_iff₀ hδ).mp h
    apply (le_div_iff₀ hsReal).mpr
    nlinarith only [hsUpper, mul_le_mul_of_nonneg_right hMul hNPos.le]
  obtain ⟨hRowsLow, hRowsUp⟩ := floor_half_bounds hRowsArg
  obtain ⟨hColsLow, hColsUp⟩ := floor_half_bounds hColArg
  have hrPos : 0 < rows := by
    exact Nat.cast_pos.mp (lt_of_lt_of_le (by linarith : 0 < ρ*(N : ℝ)/2) hRowsLow)
  have hcPos : 0 < cols := by
    exact Nat.cast_pos.mp (lt_of_lt_of_le (by linarith : 0 < δ*(N : ℝ)^2/(s : ℝ)/2) hColsLow)
  let k : Scale N := ⟨s, rows, cols, ⟨hsPos, hsLog, hrPos, hcPos⟩, level, hLevel⟩
  have hrLow : (ρ/2)*N ≤ (k.rows : ℝ) := by simpa [k, rows, div_mul_eq_mul_div] using hRowsLow
  have hrUp : (k.rows : ℝ) ≤ ρ*N := hRowsUp
  have hcLow : (δ/2)*(N : ℝ)^2 ≤ (k.cols : ℝ)*k.s := by
    change _ ≤ (cols : ℝ)*s
    have h := mul_le_mul_of_nonneg_right hColsLow hsReal.le
    rw [div_right_comm, div_mul_cancel₀ _ hsReal.ne'] at h
    simpa [div_mul_eq_mul_div] using h
  have hcUp : (k.cols : ℝ)*k.s ≤ δ*(N : ℝ)^2 := by
    change (cols : ℝ)*s ≤ _
    exact (le_div_iff₀ hsReal).mp hColsUp
  refine ⟨k, rfl, rfl, hrLow, hrUp, hcLow, hcUp, fun C hC => ?_⟩
  have hCPos : 0 < C := lt_of_lt_of_le zero_lt_one (hC₀.trans hC)
  dsimp only [C₀] at hC
  have hρC : 2/ρ ≤ C := by linarith
  have hδC : 2/δ ≤ C := by linarith
  have hrC : ρ ≤ C := by linarith
  have hcC : δ ≤ C := by linarith
  have hlC : (k.level : ℝ) ≤ C := by change (level : ℝ) ≤ C; linarith
  have hProdLow : 16/(ρ*δ) ≤ C := by linarith
  have hProdUp : ρ*δ ≤ C := by linarith
  have hrc := (div_le_iff₀ hρ).mp hρC
  have hcc := (div_le_iff₀ hδ).mp hδC
  have hpc := (div_le_iff₀ (mul_pos hρ hδ)).mp hProdLow
  have hsQuarter : (k.s : ℝ)/4 ≤ ((k.s/2 : ℕ) : ℝ) := by
    have h : s ≤ 4*(s/2) := by omega
    change (s : ℝ)/4 ≤ ((s/2 : ℕ) : ℝ)
    have h' : (s : ℝ) ≤ (4 : ℝ)*((s/2 : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  have hsHalf : ((k.s/2 : ℕ) : ℝ) ≤ (k.s : ℝ) := by exact_mod_cast Nat.div_le_self k.s 2
  refine ⟨⟨?_, hrUp.trans (mul_le_mul_of_nonneg_right hrC hNPos.le), ?_,
    hcUp.trans (mul_le_mul_of_nonneg_right hcC (sq_nonneg _)), hlC⟩, ?_, ?_⟩
  · refine le_trans ((div_le_iff₀ hCPos).mpr ?_) hrLow
    nlinarith only [mul_le_mul_of_nonneg_right hrc hNPos.le]
  · refine le_trans ((div_le_iff₀ hCPos).mpr ?_) hcLow
    nlinarith only [mul_le_mul_of_nonneg_right hcc (sq_nonneg (N : ℝ))]
  · rw [Scale.qubits, Nat.cast_mul, Nat.cast_mul]
    have hCount := mul_le_mul_of_nonneg_left hsQuarter
      (mul_nonneg (Nat.cast_nonneg k.rows) (Nat.cast_nonneg k.cols))
    have hProduct := mul_le_mul hrLow hcLow (by positivity) (Nat.cast_nonneg k.rows)
    calc
      (N : ℝ)^3/C ≤ (ρ*δ)/16*(N : ℝ)^3 := by
        apply (div_le_iff₀ hCPos).mpr
        nlinarith only [mul_le_mul_of_nonneg_right hpc (show 0 ≤ (N : ℝ)^3 by positivity)]
      _ ≤ (k.rows : ℝ)*(k.cols : ℝ)*((k.s : ℝ)/4) := by nlinarith only [hProduct]
      _ ≤ _ := hCount
  · rw [Scale.qubits, Nat.cast_mul, Nat.cast_mul]
    have hCount := mul_le_mul_of_nonneg_left hsHalf
      (mul_nonneg (Nat.cast_nonneg k.rows) (Nat.cast_nonneg k.cols))
    have hProduct := mul_le_mul hrUp hcUp (by positivity) (by positivity)
    calc
      _ ≤ (k.rows : ℝ)*k.cols*k.s := hCount
      _ ≤ (ρ*δ)*(N : ℝ)^3 := by nlinarith only [hProduct]
      _ ≤ _ := mul_le_mul_of_nonneg_right hProdUp (by positivity)

end QG.Scalar.Measurements.Stations
