import QG.Scalar.Measurements.Stations.Readout.StationReserved
import QG.Scalar.Measurements.Stations.Recovery.StationRegister
import QG.Scalar.Measurements.Stations.Pulses.StationBudget

/-! Reader separation and writer-width bounds on the registered scale. -/

noncomputable section
open Filter Set
open scoped Classical Topology

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical.StationRows

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {N : ℕ}

/-- The simultaneous writer pulse has its exact design length. -/
def stationWriterWidth (k : Scale N) (b : ℝ) : ℝ := (k.s:ℝ)*b/((N:ℝ)*k.m)

private theorem stationModeCount_pos (k : Scale N) : 0 < (k.m : ℝ) := by
  have hr := k.usable.2.2.1
  have hc := k.usable.2.2.2
  have hs := k.usable.1
  unfold Scale.m
  positivity

theorem stationWriterWidth_pos (k : Scale N) {b : ℝ} (hb : 0 < b) (hN : 0 < N) :
    0 < stationWriterWidth k b := by
  have hs : (0 : ℝ) < k.s := Nat.cast_pos.mpr k.usable.1
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  exact div_pos (mul_pos hs hb) (mul_pos hn (stationModeCount_pos k))

theorem stationWriterWidth_upper (k : Scale N) {b : ℝ} (hb : 0 < b) (hN : 0 < N) :
    stationWriterWidth k b ≤ b/(5*(N:ℝ)) := by
  have hs : (0 : ℝ) < k.s := Nat.cast_pos.mpr k.usable.1
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hr : (1 : ℝ) ≤ k.rows := by exact_mod_cast k.usable.2.2.1
  have hc : (1 : ℝ) ≤ k.cols := by exact_mod_cast k.usable.2.2.2
  have hEq : stationWriterWidth k b = b/(5*(N:ℝ)*k.rows*k.cols) := by
    have hr₀ : (0 : ℝ) < k.rows := by linarith
    have hc₀ : (0 : ℝ) < k.cols := by linarith
    simp only [stationWriterWidth,Scale.m,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
  rw [hEq]
  refine div_le_div_of_nonneg_left hb.le (by positivity) ?_
  calc
    5*(N:ℝ) = 5*(N:ℝ)*1*1 := by ring
    _ ≤ _ := by gcongr

/-- These are the lower widths required by the station price theorem,
with the writer and receiver lengths chosen exactly. -/
theorem stationReserved_price_widths (k : Scale N) {b R : ℝ} (hb : 0 < b) (hN : 0 < N)
    (hR : 1 ≤ R) :
    0 < stationWriterWidth k b/2 ∧ 0 < stationReaderWidth k b/2 ∧
      (k.s:ℝ)*b/(R*N*k.m) ≤ 2*(stationWriterWidth k b/2) ∧
      (k.s:ℝ)*b/(R*(N:ℝ)^3) ≤ 2*(stationReaderWidth k b/2) := by
  have hw := stationWriterWidth_pos k hb hN
  have hr := stationReaderWidth_pos k hb hN
  refine ⟨half_pos hw,half_pos hr,?_,?_⟩
  · rw [show 2*(stationWriterWidth k b/2) = stationWriterWidth k b by ring]
    calc
      _ = stationWriterWidth k b/R := by
        rw [stationWriterWidth,div_div]
        congr 1
        ring
      _ ≤ _ := div_le_self hw.le hR
  · rw [show 2*(stationReaderWidth k b/2) = stationReaderWidth k b by ring]
    calc
      _ = stationReaderWidth k b/R := by
        rw [stationReaderWidth,div_div,mul_comm (b:ℝ) (k.s:ℝ),mul_comm R]
      _ ≤ _ := div_le_self hr.le hR

/-- An explicit band-ratio bound, using the logarithmic band cap of Scale. -/
theorem stationReserved_bandRatio (k : Scale N) (hN : 2 ≤ N) :
    6*(k.s:ℝ)^2/(N:ℝ)^2 ≤ 48/(N:ℝ) := by
  have hN₂ : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN₀ : (0 : ℝ) < N := by linarith
  have hX : (0 : ℝ) ≤ 2+(N:ℝ) := by positivity
  have hLog := Real.log_le_rpow_div hX (show (0 : ℝ) < 1/2 by norm_num)
  rw [← Real.sqrt_eq_rpow] at hLog
  have hs : (k.s:ℝ) ≤ 2*Real.sqrt (2+(N:ℝ)) := by
    linarith only [k.usable.2.1, hLog]
  have hs₂ := pow_le_pow_left₀ (Nat.cast_nonneg k.s) hs 2
  rw [mul_pow, Real.sq_sqrt hX] at hs₂
  apply (div_le_iff₀ (sq_pos_of_pos hN₀)).mpr
  calc
    6*(k.s:ℝ)^2 ≤ 48*(N:ℝ) := by linarith only [hs₂,hN₂]
    _ = (48/(N:ℝ))*(N:ℝ)^2 := by field_simp

/-- With the small-ratio condition at half the centre gap, distinct rows
retain at least half the physical separation between their pulse windows. -/
theorem stationReserved_rowGap {m : ℕ} {k : Scale N} {b C d : ℝ}
    (hb : 0 < b) (hN : 0 < N)
    (hSmall : 6*(k.s:ℝ)^2/(N:ℝ)^2 ≤ min 1 (d/2)) (centre : Fin m → ℝ)
    (hSep : ∀ i j, i < j → d*(b/N) ≤ centre j-centre i)
    (i j : Group k m) (hij : i.2.2 < j.2.2) :
    (d/2)*(b/N) + (stationRowCommand (k := k) b C centre i + stationReaderWidth k b/2)
        ≤ stationRowCommand (k := k) b C centre j - stationReaderWidth k b/2 := by
  have h := (stationReaderWidth_pos k hb hN).le
  have hi := (stationRowOffset_le _ h i).2
  have hj := (stationRowOffset_le _ h j).1
  have hW := (stationRowWidth_budget k hb hN hSmall).2
  have hD := hSep _ _ hij
  unfold stationRowCommand
  linarith only [hi,hj,hW,hD]

/-- The registered row and column densities retain the precise writer
band factor and fourth power of the scale. -/
theorem stationWriterWidth_density (k : Scale N) {b ρ δ : ℝ}
    (hb : 0 < b) (hρ : 0 < ρ) (hδ : 0 < δ) (hN : 0 < N)
    (hRows : (ρ/2)*N ≤ (k.rows:ℝ) ∧ (k.rows:ℝ) ≤ ρ*N)
    (hCols : (δ/2)*(N:ℝ)^2 ≤ (k.cols:ℝ)*k.s ∧ (k.cols:ℝ)*k.s ≤ δ*(N:ℝ)^2) :
    (k.s:ℝ)*b/(5*ρ*δ*(N:ℝ)^4) ≤ stationWriterWidth k b ∧
      stationWriterWidth k b ≤ 4*(k.s:ℝ)*b/(5*ρ*δ*(N:ℝ)^4) := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hLow : (5*ρ*δ/4)*(N:ℝ)^3 ≤ k.m := by
    have h := mul_le_mul hRows.1 hCols.1 (by positivity) (Nat.cast_nonneg k.rows)
    simp only [Scale.m,Nat.cast_mul,Nat.cast_ofNat]
    nlinarith only [h]
  have hHigh : (k.m:ℝ) ≤ (5*ρ*δ)*(N:ℝ)^3 := by
    have h := mul_le_mul hRows.2 hCols.2 (by positivity) (by positivity)
    simp only [Scale.m,Nat.cast_mul,Nat.cast_ofNat]
    nlinarith only [h]
  have hD : 0 < (N:ℝ)*k.m := mul_pos hn (stationModeCount_pos k)
  have hD₀ : 0 < (5*ρ*δ/4)*(N:ℝ)^4 := by positivity
  have hLow' : (5*ρ*δ/4)*(N:ℝ)^4 ≤ (N:ℝ)*k.m := by
    nlinarith only [mul_le_mul_of_nonneg_left hLow hn.le]
  have hHigh' : (N:ℝ)*k.m ≤ 5*ρ*δ*(N:ℝ)^4 := by
    nlinarith only [mul_le_mul_of_nonneg_left hHigh hn.le]
  have hNum : 0 ≤ (k.s:ℝ)*b := by positivity
  refine ⟨div_le_div_of_nonneg_left hNum hD hHigh',?_⟩
  calc
    stationWriterWidth k b ≤ (k.s:ℝ)*b/((5*ρ*δ/4)*(N:ℝ)^4) :=
      div_le_div_of_nonneg_left hNum hD₀ hLow'
    _ = _ := by field_simp

/-- Increasing the registered scale supplies the small group spacing ratio,
the advance margin, and the pilot-ready bound for the simultaneous writer. -/
theorem stationReserved_eventually {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (k : (j : ℕ) → Scale (n j)) {d b C η : ℝ} (hd : 0 < d) (hb : 0 < b) (hη : 0 < η) :
    ∀ᶠ j in atTop,
      6*((k j).s:ℝ)^2/(n j:ℝ)^2 ≤ min 1 d ∧
      (C/2+1)*(b/(n j:ℝ)) < η ∧
      0 < stationWriterWidth (k j) b/2 ∧ 3*(stationWriterWidth (k j) b/2) < η := by
  have hc : Tendsto (fun j => (n j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hMin : 0 < min (1:ℝ) d := lt_min zero_lt_one hd
  filter_upwards [hc.eventually_ge_atTop (2:ℝ),hc.eventually_ge_atTop (48/min 1 d),
    hc.eventually_gt_atTop ((C/2+1)*b/η),hc.eventually_gt_atTop (3*b/(10*η))]
    with j hj₂ hjSmall hjAdv hjWriter
  have hJ₂ : 2 ≤ n j := by exact_mod_cast hj₂
  have hJ : 0 < n j := by omega
  have hJ₀ : (0 : ℝ) < n j := Nat.cast_pos.mpr hJ
  refine ⟨(stationReserved_bandRatio (k j) hJ₂).trans ?_,?_,
    half_pos (stationWriterWidth_pos (k j) hb hJ),?_⟩
  · apply (div_le_iff₀ hJ₀).mpr
    simpa only [mul_comm] using (div_le_iff₀ hMin).mp hjSmall
  · rw [← mul_div_assoc]
    apply (div_lt_iff₀ hJ₀).mpr
    simpa only [mul_comm] using (div_lt_iff₀ hη).mp hjAdv
  · calc
      3*(stationWriterWidth (k j) b/2) ≤ 3*b/(10*(n j:ℝ)) := by
        have h := stationWriterWidth_upper (k j) hb hJ
        have hEq : 3*(b/(5*(n j:ℝ))/2) = 3*b/(10*(n j:ℝ)) := by
          field_simp
          norm_num
        linarith only [h,hEq]
      _ < η := by
        apply (div_lt_iff₀ (by positivity)).mpr
        have h := (div_lt_iff₀ (show 0 < 10*η by positivity)).mp hjWriter
        linarith only [h]

/-- The family and cap from station_register, with the reservation and writer
width conditions on a tail of the same family. -/
theorem station_register_reserved (level : ℕ) (hLevel : 14 ≤ level)
    {ρ δ d b C η : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hd : 0 < d) (hb : 0 < b)
    (hη : 0 < η) (start : ℕ) :
    FiveCode fiveEncoder ∧
    ∃ C₀ ≥ (1:ℝ), ∃ (N : ℕ → ℕ) (k : (n : ℕ) → Scale (N n)),
      Nonempty (∀ n, Shares.Code (k n) fiveEncoder) ∧
      Tendsto N atTop atTop ∧ Tendsto (fun n => (k n).s) atTop atTop ∧
      (∀ n, (k n).level = level ∧ start ≤ N n ∧ 9 ≤ N n ∧
        (k n).s = ⌊Real.log (2 + (N n : ℝ))⌋₊ ∧
        (ρ/2)*N n ≤ ((k n).rows : ℝ) ∧ ((k n).rows : ℝ) ≤ ρ*N n ∧
        (δ/2)*(N n : ℝ)^2 ≤ ((k n).cols : ℝ)*(k n).s ∧
        ((k n).cols : ℝ)*(k n).s ≤ δ*(N n : ℝ)^2) ∧
      (∀ K ≥ C₀, ∀ n, Adequate (k n) K ∧
        (N n : ℝ)^3/K ≤ ((k n).qubits : ℝ) ∧ ((k n).qubits : ℝ) ≤ K*(N n : ℝ)^3) ∧
      ∀ᶠ n in atTop,
        6*((k n).s:ℝ)^2/(N n:ℝ)^2 ≤ min 1 d ∧
        (C/2+1)*(b/(N n:ℝ)) < η ∧
        0 < stationWriterWidth (k n) b/2 ∧ 3*(stationWriterWidth (k n) b/2) < η := by
  obtain ⟨hFive,C₀,hC₀,N,k,hCodes,hN,hBands,hCounts,hCap⟩ :=
    station_register level hLevel hρ hδ start
  exact ⟨hFive,C₀,hC₀,N,k,hCodes,hN,hBands,hCounts,hCap,stationReserved_eventually hN k hd hb hη⟩

end QG.Scalar.Measurements.Stations
