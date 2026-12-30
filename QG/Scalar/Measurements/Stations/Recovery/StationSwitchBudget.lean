import QG.Scalar.Measurements.Stations.Writing.StationWeylSwitch
import QG.Scalar.Measurements.Stations.Recovery.StationBandCount

/-! A shared polynomial budget for the writer and reader pulse families. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Stations
open QG.Canonical QG.Canonical.StationFlags
open scoped BigOperators

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The two installed width bounds control the actual peak of every pulse,
with one polynomial budget for the full sums of writer and reader commands. -/
theorem stationSwitchBudget {b C R M H : ℝ}
    (hb : 0 < b) (hC : 0 < C) (hR : 0 < R) (hM : 0 < M) (hH : 0 < H) :
    ∃ K > (0:ℝ), ∀ {N : ℕ}, 0 < N → ∀ (k : Scale N) (A : StationRows.Layout k),
      (A.rows:ℝ) ≤ R*N → (k.cols:ℝ)*k.s ≤ R*(N:ℝ)^2 →
      (∀ σ : ℝ, 0 < σ → (k.s*b/((N:ℝ)*k.m))/C ≤ 2*σ →
        (∑ i : Fin k.s, (H/σ*2 + H/σ*stationSwitchCost (groupAt k i none) M ⌊C*k.m/k.s⌋₊))
          ≤ K*(N:ℝ)^16) ∧
      ∀ σ : ℝ, 0 < σ → b*k.s/(C*(N:ℝ)^3) ≤ 2*σ →
        (∑ i : StationRows.Group k A.rows,
          (H/σ*2 + H/σ*stationSwitchCost (A.group i) M ⌊C*k.cols⌋₊)) ≤ K*(N:ℝ)^16 := by
  obtain ⟨B, hB, hAxis⟩ := stationBandCount R R C hR hR hC
  let S := R + 5*R^2
  let P := (2*H*C/b)*(1+S)
  let W := 8*B*M*(C*S+1)^2
  have hS : 0 < S := by dsimp only [S]; positivity
  have hP : 0 < P := by dsimp only [P]; positivity
  have hW : 0 < W := by dsimp only [W]; positivity
  have hSmall : R ≤ S := by dsimp only [S]; linarith [sq_nonneg R]
  have hLarge : 5*R^2 ≤ S := by dsimp only [S]; linarith
  refine ⟨S*(P*(2+W)), by positivity, ?_⟩
  intro N hN k A hRows hCols
  let n : ℝ := N
  have hn₁ : 1 ≤ n := Nat.one_le_cast.mpr hN
  have hn : 0 < n := zero_lt_one.trans_le hn₁
  have hs₁ : (1:ℝ) ≤ k.s := Nat.one_le_cast.mpr k.usable.1
  have hcol₁ : (1:ℝ) ≤ k.cols := Nat.one_le_cast.mpr k.usable.2.2.2
  have hn₂₃ : n^2 ≤ n^3 := pow_le_pow_right₀ hn₁ (by decide)
  have hn₃₄ : n^3 ≤ n^4 := pow_le_pow_right₀ hn₁ (by decide)
  have hColsOnly : (k.cols:ℝ) ≤ R*n^2 :=
    (le_mul_of_one_le_right (Nat.cast_nonneg k.cols) hs₁).trans hCols
  have hsOnly : (k.s:ℝ) ≤ R*n^2 :=
    (le_mul_of_one_le_left (Nat.cast_nonneg k.s) hcol₁).trans hCols
  have hCubic {u : ℝ} (hu : u ≤ R*n^2) : u ≤ S*n^3 :=
    (hu.trans (mul_le_mul_of_nonneg_left hn₂₃ hR.le)).trans
      (mul_le_mul_of_nonneg_right hSmall (by positivity))
  have hRowsOnly : (k.rows:ℝ) ≤ R*n :=
    (Nat.cast_le.mpr A.larger.le).trans hRows
  have hm : (k.m:ℝ) ≤ S*n^3 := by
    simp only [Scale.m, Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ = 5*(k.rows:ℝ)*((k.cols:ℝ)*k.s) := by ring
      _ ≤ 5*(R*n)*(R*n^2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hRowsOnly (by norm_num)) hCols
          (by positivity) (by positivity)
      _ = (5*R^2)*n^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hLarge (by positivity)
  have hm₀ : 0 < (k.m:ℝ) := by
    exact_mod_cast (show 0 < k.m from Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 5) k.usable.1) k.usable.2.2.1) k.usable.2.2.2)
  have hWriterCount : (Fintype.card (Fin k.s):ℝ) ≤ S*n^3 := by
    simpa only [Fintype.card_fin] using hCubic hsOnly
  have hReaderCount : (Fintype.card (StationRows.Group k A.rows):ℝ) ≤ S*n^3 := by
    simp only [StationRows.Group, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ = 5*(k.s:ℝ)*(A.rows:ℝ) := by ring
      _ ≤ 5*(R*n^2)*(R*n) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsOnly (by norm_num)) hRows
          (Nat.cast_nonneg _) (by positivity)
      _ = (5*R^2)*n^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hLarge (by positivity)
  have hWriterCap : (⌊C*k.m/k.s⌋₊ : ℝ) ≤ C*S*n^3 := by
    calc
      _ ≤ C*k.m/k.s := Nat.floor_le (by positivity)
      _ ≤ C*k.m := div_le_self (by positivity) hs₁
      _ ≤ C*(S*n^3) := mul_le_mul_of_nonneg_left hm hC.le
      _ = _ := by ring
  have hReaderCap : (⌊C*k.cols⌋₊ : ℝ) ≤ C*S*n^3 := by
    calc
      _ ≤ C*k.cols := Nat.floor_le (by positivity)
      _ ≤ C*(S*n^3) := mul_le_mul_of_nonneg_left (hCubic hColsOnly) hC.le
      _ = _ := by ring
  have hPeak {σ Q : ℝ} (hσ : 0 < σ) (hQ : 0 < Q)
      (hWidth : b/(C*Q) ≤ 2*σ) (hPower : Q ≤ (1+S)*n^4) : H/σ ≤ P*n^4 := by
    have hWidth' := (div_le_iff₀ (mul_pos hC hQ)).mp hWidth
    calc
      _ ≤ (2*H*C/b)*Q := by
        apply (div_le_iff₀ hσ).2
        calc
          H = (H/b)*b := (div_mul_cancel₀ H hb.ne').symm
          _ ≤ (H/b)*(2*σ*(C*Q)) := mul_le_mul_of_nonneg_left hWidth' (by positivity)
          _ = (2*H*C/b)*Q*σ := by ring
      _ ≤ (2*H*C/b)*((1+S)*n^4) := mul_le_mul_of_nonneg_left hPower (by positivity)
      _ = _ := by dsimp only [P]; ring
  have hSum {α ι : Type} [Fintype α] (I : α → Finset ι) (cap : ℕ)
      (hCount : (Fintype.card α:ℝ) ≤ S*n^3)
      (hAxes : ∀ i, (Fintype.card (AxisIndex ↥(I i)):ℝ) ≤ B*n^3)
      (hCap : (cap:ℝ) ≤ C*S*n^3) {σ : ℝ} (hσ : 0 < σ) (hPeakσ : H/σ ≤ P*n^4) :
      (∑ i, (H/σ*2 + H/σ*stationSwitchCost (I i) M cap)) ≤ (S*(P*(2+W)))*n^16 := by
    have hCapOne : (cap:ℝ)+1 ≤ (C*S+1)*n^3 :=
      (add_le_add hCap (show 1 ≤ n^3 from one_le_pow₀ hn₁)).trans_eq (by ring)
    have hCost (i : α) : stationSwitchCost (I i) M cap ≤ W*n^9 := by
      unfold stationSwitchCost
      calc
        _ ≤ 2*(B*n^3)*M*(4*(((C*S+1)*n^3)^2)) := by
          gcongr
          exact hAxes i
        _ = _ := by dsimp only [W]; ring
    have hTerm (i : α) : H/σ*2 + H/σ*stationSwitchCost (I i) M cap ≤ (P*(2+W))*n^13 := by
      have hCost₀ : 0 ≤ stationSwitchCost (I i) M cap := by unfold stationSwitchCost; positivity
      have hOffset : (2:ℝ) ≤ 2*n^9 := le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hn₁)
      have hTotal : 2 + stationSwitchCost (I i) M cap ≤ (2+W)*n^9 :=
        (add_le_add hOffset (hCost i)).trans_eq (by ring)
      calc
        _ = (H/σ)*(2+stationSwitchCost (I i) M cap) := by ring
        _ ≤ (P*n^4)*((2+W)*n^9) :=
          mul_le_mul hPeakσ hTotal (by positivity) (by positivity)
        _ = _ := by ring
    calc
      _ ≤ ∑ _ : α, (P*(2+W))*n^13 := Finset.sum_le_sum fun i _ => hTerm i
      _ = (Fintype.card α:ℝ)*((P*(2+W))*n^13) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (S*n^3)*((P*(2+W))*n^13) := mul_le_mul_of_nonneg_right hCount (by positivity)
      _ = _ := by ring
  obtain ⟨hWriterAxes, hReaderAxes⟩ := (hAxis hN).1 k hRowsOnly hCols
  constructor
  · intro σ hσ hWidth
    have hWidth' : b/(C*(n*k.m)) ≤ 2*σ := by
      calc
        _ ≤ (k.s*b)/(C*(n*k.m)) :=
          div_le_div_of_nonneg_right (le_mul_of_one_le_left hb.le hs₁) (by positivity)
        _ = (k.s*b/(n*k.m))/C := by rw [div_div, mul_comm C (n*k.m)]
        _ ≤ _ := hWidth
    have hPower : n*k.m ≤ (1+S)*n^4 := by
      calc
        _ ≤ n*(S*n^3) := mul_le_mul_of_nonneg_left hm hn.le
        _ = S*n^4 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
    exact hSum (fun i => groupAt k i none) _ hWriterCount hWriterAxes hWriterCap hσ
      (hPeak hσ (mul_pos hn hm₀) hWidth' hPower)
  · intro σ hσ hWidth
    have hWidth' : b/(C*n^3) ≤ 2*σ :=
      (div_le_div_of_nonneg_right (le_mul_of_one_le_right hb.le hs₁) (by positivity)).trans hWidth
    have hPower : n^3 ≤ (1+S)*n^4 :=
      hn₃₄.trans (le_mul_of_one_le_left (by positivity) (by linarith))
    exact hSum A.group _ hReaderCount (hReaderAxes A) hReaderCap hσ
      (hPeak hσ (by positivity) hWidth' hPower)

end QG.Scalar.Measurements.Stations
