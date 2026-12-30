import QG.Scalar.Measurements.Stations.Writing.StationAppliedUniform
import QG.Scalar.Measurements.Stations.Recovery.StationRecoveryRate

/-! A uniform rapid envelope for the writer endpoint and integrated work errors. -/

noncomputable section

open QG.ScalarModel Filter

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 2000000

open private station_rapid_add from QG.Scalar.Measurements.Stations.Recovery.StationRecoveryRate

theorem stationAppliedWriterRapid {M ρ K : ℝ} (hM : 1 ≤ M) (hρ : 0 < ρ) (hK : 0 < K)
    {δ ζ : ℕ → ℝ} (hp : ∀ N, 0 < δ N ∧ 0 < ζ N)
    (hd : rapid atTop (fun N : ℕ => (N:ℝ)) δ)
    (hz : rapid atTop (fun N : ℕ => (N:ℝ)) ζ) :
    ∃ ξ : ℕ → ℝ, (∀ N, 0 < ξ N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) ξ ∧
    ∀ᶠ N : ℕ in atTop, ∀ s : ℕ, (s:ℝ) ≤ ρ*(N:ℝ)^2 →
      let R := K*(N:ℝ)^16
      let ε := 4*ζ N*(2+R)
      δ N + s*ε*(1+s*R) ≤ ξ N ∧ 2*M*stationWorkError s R R (δ N) ε ≤ ξ N := by
  let B := 2+ρ+K
  let C := 12*M*B^4
  let e (n : ℕ) := δ n + ζ n
  let ξ (n : ℕ) := C * e n * max 1 ((n:ℝ)^64)
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hB : 1 ≤ B := by dsimp only [B]; linarith
  have hC : 0 < C := by
    have hB₀ := zero_lt_one.trans_le hB
    dsimp only [C]
    positivity
  have he (n : ℕ) : 0 < e n := add_pos (hp n).1 (hp n).2
  have hξ (n : ℕ) : 0 < ξ n :=
    mul_pos (mul_pos hC (he n)) (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨ξ, hξ, ?_, ?_⟩
  · have heRapid : rapid atTop (fun n : ℕ => (n:ℝ)) e := station_rapid_add (N := id) hd hz
    intro p hP
    obtain ⟨A, hA, hDecay⟩ := heRapid (p+64) (by positivity)
    refine ⟨C*A, mul_pos hC hA, ?_⟩
    filter_upwards [hDecay, eventually_ge_atTop (1:ℕ)] with n hn hN
    have hOne : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hN
    have hPos := zero_lt_one.trans_le hOne
    have hExponent : (n:ℝ)^(-(p+64)) * (n:ℝ)^64 = (n:ℝ)^(-p) := by
      rw [← Real.rpow_natCast (n:ℝ) 64, ← Real.rpow_add hPos]
      congr 1
      push_cast
      ring
    rw [abs_of_pos (he n), abs_of_nonneg (Real.rpow_nonneg hPos.le _)] at hn
    rw [abs_of_pos (hξ n), abs_of_nonneg (Real.rpow_nonneg hPos.le _)]
    change C * e n * max 1 ((n:ℝ)^64) ≤ _
    rw [max_eq_right (one_le_pow₀ hOne)]
    calc
      _ ≤ C * (A * (n:ℝ)^(-(p+64))) * (n:ℝ)^64 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hC.le) (pow_nonneg hPos.le _)
      _ = (C*A) * ((n:ℝ)^(-(p+64)) * (n:ℝ)^64) := by ring
      _ = _ := by rw [hExponent]
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    intro s hs R ε
    let P := B*(n:ℝ)^16
    have hN : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hN₁ : (1:ℝ) ≤ (n:ℝ)^16 := one_le_pow₀ hN
    have hN₂ : (n:ℝ)^2 ≤ (n:ℝ)^16 := pow_le_pow_right₀ hN (by decide)
    have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le hB hN₁
    have hP₀ := zero_le_one.trans hP
    have hδ₀ := (hp n).1.le
    have hζ₀ := (hp n).2.le
    have he₀ := (he n).le
    have hS₀ : 0 ≤ (s:ℝ) := Nat.cast_nonneg _
    have hδ : δ n ≤ e n := le_add_of_nonneg_right (hp n).2.le
    have hζ : ζ n ≤ e n := le_add_of_nonneg_left (hp n).1.le
    have hSOne : 1+(s:ℝ) ≤ P := by
      calc
        _ ≤ 1+ρ*(n:ℝ)^2 := add_le_add le_rfl hs
        _ ≤ (1+ρ)*(n:ℝ)^16 := by
          rw [add_mul, one_mul]
          exact add_le_add hN₁ (mul_le_mul_of_nonneg_left hN₂ hρ.le)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith) (by positivity)
    have hS : (s:ℝ) ≤ P := (le_add_of_nonneg_left zero_le_one).trans hSOne
    have hR₀ : 0 ≤ R := by dsimp only [R]; positivity
    have hR₂ : 2+R ≤ P := by
      calc
        _ ≤ 2*(n:ℝ)^16 + R := add_le_add (le_mul_of_one_le_right zero_le_two hN₁) le_rfl
        _ = (2+K)*(n:ℝ)^16 := by dsimp only [R]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith) (by positivity)
    have hR : 1+R ≤ P := by linarith only [hR₂]
    have hε₀ : 0 ≤ ε := by
      dsimp only [ε]
      positivity
    have hε : ε ≤ 4*e n*P := by
      change 4*ζ n*(2+R) ≤ _
      exact mul_le_mul (mul_le_mul_of_nonneg_left hζ (by norm_num)) hR₂ (by positivity) (by positivity)
    have hSR : 1+(s:ℝ)*R ≤ P^2 := by
      calc
        _ ≤ (1+(s:ℝ)*R) + ((s:ℝ)+R) := le_add_of_nonneg_right (add_nonneg hS₀ hR₀)
        _ = (1+(s:ℝ))*(1+R) := by ring
        _ ≤ P*P := mul_le_mul hSOne hR (by positivity) hP₀
        _ = _ := by ring
    have hPow₁ : P ≤ P^4 := by
      simpa only [pow_one] using (pow_le_pow_right₀ hP (by decide : 1 ≤ (4:ℕ)))
    have hPow₃ : P^3 ≤ P^4 := pow_le_pow_right₀ hP (by decide)
    have hEnd : (s:ℝ)*ε*(1+s*R) ≤ 4*e n*P^4 := by
      calc
        _ ≤ (P*(4*e n*P))*P^2 :=
          mul_le_mul (mul_le_mul hS hε hε₀ hP₀) hSR (by positivity) (by positivity)
        _ = _ := by ring
    have hWork₁ : (s:ℝ)*δ n ≤ e n*P^4 := by
      calc
        _ ≤ P*e n := mul_le_mul hS hδ (hp n).1.le hP₀
        _ = e n*P := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hPow₁ (he n).le
    have hWork₂ : (s:ℝ)*ε*(1+R) ≤ 4*e n*P^4 := by
      calc
        _ ≤ (P*(4*e n*P))*P :=
          mul_le_mul (mul_le_mul hS hε hε₀ hP₀) hR (by positivity) (by positivity)
        _ = 4*e n*P^3 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hPow₃ (by positivity)
    have hWork₃ : δ n*(1+R)*(((s:ℝ)+s*R)*(1+R)) ≤ e n*P^4 := by
      have hSR' : (s:ℝ)+s*R ≤ P*P := by
        calc
          _ = (s:ℝ)*(1+R) := by ring
          _ ≤ _ := mul_le_mul hS hR (by positivity) hP₀
      calc
        _ ≤ (e n*P)*((P*P)*P) :=
          mul_le_mul (mul_le_mul hδ hR (by positivity) (he n).le)
            (mul_le_mul hSR' hR (by positivity) (by positivity)) (by positivity) (by positivity)
        _ = _ := by ring
    have hWork : stationWorkError s R R (δ n) ε ≤ 6*e n*P^4 := by
      unfold stationWorkError
      exact (add_le_add (add_le_add hWork₁ hWork₂) hWork₃).trans_eq (by ring)
    have hξForm : ξ n = 12*M*e n*P^4 := by
      dsimp only [ξ, C, P]
      rw [max_eq_right (one_le_pow₀ hN)]
      ring
    rw [hξForm]
    constructor
    · have hδ₄ : δ n ≤ e n*P^4 := hδ.trans (le_mul_of_one_le_right (he n).le (one_le_pow₀ hP))
      calc
        _ ≤ e n*P^4 + 4*e n*P^4 := add_le_add hδ₄ hEnd
        _ = 5*e n*P^4 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith only [hM]) (he n).le) (by positivity)
    · exact (mul_le_mul_of_nonneg_left hWork (by positivity)).trans_eq (by ring)

end QG.Scalar.Measurements.Stations
