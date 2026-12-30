import QG.Scalar.BlackHoles.Records.Memory.Conditional
import QG.ScalarModel.Processes
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The entropy error at the driven clock scale. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Records

open QG.ScalarModel

/-- The conditional-entropy modulus tends to zero through positive error budgets. -/
theorem conditionalModulus_tendsto_right (k : ℕ) :
    Tendsto (conditionalModulus k) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  (conditionalModulus_tendsto k).mono_left nhdsWithin_le_nhds

/-- The binary entropy and the dimension-weighted error obey the driven clock rate,
uniformly over all finite record dimensions satisfying the logarithmic bound. -/
theorem binaryEntropy_clock_rate {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    ∀ᶠ R : ℝ in atTop,
      let η := R ^ (-17 / 4 + ε / 4)
      0 < η ∧ η ≤ 1 / 2 ∧
        ∀ N : ℕ, log2 N ≤ R ^ (2 + ε / 4) →
          binaryEntropy η + η * Real.log (3 * N : ℕ) ≤ R ^ (-15 / 8 + ε) := by
  have hgrowth : ∀ᶠ R : ℝ in atTop, 9 ≤ R ^ (3 / 8 + ε / 2) :=
    (tendsto_rpow_atTop (show 0 < 3 / 8 + ε / 2 by linarith)).eventually
      (eventually_ge_atTop 9)
  filter_upwards [eventually_ge_atTop (2 : ℝ), hgrowth] with R hR hlarge
  let a := -17 / 4 + ε / 4
  let b := 2 + ε / 4
  let η := R ^ a
  let B := R ^ b
  have hR₁ : 1 ≤ R := by linarith
  have hRpos : 0 < R := by linarith
  have hη : 0 < η := Real.rpow_pos_of_pos hRpos _
  have hηbound : η ≤ 1 / 2 := by
    calc
      η ≤ R ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR₁ (by dsimp [a]; linarith)
      _ = R⁻¹ := Real.rpow_neg_one R
      _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hR
      _ = 1 / 2 := by norm_num
  have hRB : R ≤ B := by
    rw [← Real.rpow_one R]
    exact Real.rpow_le_rpow_of_exponent_le hR₁ (by dsimp [b]; linarith)
  have hB : 1 ≤ B := hR₁.trans hRB
  have hfirst : - Real.log η ≤ 5 * B := by
    have ha : -a ≤ 5 := by dsimp [a]; linarith
    have hlog : 0 ≤ Real.log R := Real.log_nonneg hR₁
    calc
      -Real.log η = (-a) * Real.log R := by rw [Real.log_rpow hRpos, neg_mul]
      _ ≤ 5 * Real.log R := mul_le_mul_of_nonneg_right ha hlog
      _ ≤ 5 * B := by
        have hrlog := Real.log_le_sub_one_of_pos hRpos
        linarith
  have hbin : binaryEntropy η ≤ 6 * (η * B) := by
    have htail := Real.negMulLog_le_one_sub_self (show 0 ≤ 1 - η by linarith)
    change -η * Real.log η + Real.negMulLog (1 - η) ≤ 6 * (η * B)
    have h₁ := mul_le_mul_of_nonneg_left hfirst hη.le
    have h₂ := mul_le_mul_of_nonneg_left hB hη.le
    linarith
  refine ⟨hη, hηbound, ?_⟩
  intro N hN
  have hlogN : Real.log (3 * N : ℕ) ≤ 3 * B := by
    by_cases hzero : N = 0
    · subst N
      simp only [Nat.mul_zero, Nat.cast_zero, Real.log_zero]
      linarith
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hzero
    have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog₂_le : Real.log 2 ≤ 1 := by
      simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
        Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    have hlog₃_le : Real.log 3 ≤ 2 := by
      simpa only [show (3 : ℝ) - 1 = 2 by norm_num] using
        Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    have hN' : Real.log (N : ℝ) ≤ B * Real.log 2 := (div_le_iff₀ hlog₂).mp hN
    have hN'' : Real.log (N : ℝ) ≤ B :=
      hN'.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog₂_le (by linarith))
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hNpos.ne']
    linarith
  have hηB : η * B = R ^ (-9 / 4 + ε / 2) := by
    dsimp [η, B, a, b]
    rw [← Real.rpow_add hRpos]
    congr 1
    ring
  calc
    binaryEntropy η + η * Real.log (3 * N : ℕ) ≤
        6 * (η * B) + η * (3 * B) :=
      add_le_add hbin (mul_le_mul_of_nonneg_left hlogN hη.le)
    _ = 9 * R ^ (-9 / 4 + ε / 2) := by
      rw [show η * (3 * B) = 3 * (η * B) by ring, hηB]
      ring
    _ ≤ R ^ (3 / 8 + ε / 2) * R ^ (-9 / 4 + ε / 2) :=
      mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hRpos.le _)
    _ = R ^ (-15 / 8 + ε) := by
      rw [← Real.rpow_add hRpos]
      congr 1
      ring


/-- Separate rejection of the returned line from spread within the successful
clock band. The large occupied-record dimension multiplies only the former. -/
theorem binaryEntropy_returnedClock_rate {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    ∀ᶠ R : ℝ in atTop,
      let p := R ^ (-17 / 4 + ε / 8)
      let q := R ^ (-15 / 8 + ε / 4)
      0 < p ∧ p ≤ 1 / 2 ∧ 0 < q ∧ q ≤ 1 / 2 ∧
        ∀ N K : ℕ, log2 N ≤ R ^ (2 + ε / 8) →
          Real.log (K : ℝ) ≤ R ^ (ε / 4) →
          binaryEntropy p + p * Real.log (3 * N : ℕ) +
            (binaryEntropy q + q * Real.log (K : ℝ)) ≤ R ^ (-15 / 8 + ε) := by
  have hlog := (isLittleO_log_rpow_atTop (show 0 < ε / 4 by positivity)).bound
    (show (0 : ℝ) < 1 by norm_num)
  have hgrowth := (tendsto_rpow_atTop (show 0 < ε / 4 by positivity)).eventually
    (eventually_ge_atTop (5 : ℝ))
  filter_upwards [binaryEntropy_clock_rate (ε := ε / 2) (by positivity) (by linarith),
    eventually_ge_atTop (2 : ℝ), hlog, hgrowth] with R hp hR hlog hbig
  have hR₁ : 1 ≤ R := by linarith
  have hR₀ : 0 < R := by linarith
  let B := R ^ (ε / 4)
  let a := -15 / 8 + ε / 4
  let q := R ^ a
  have hBp : 0 < B := Real.rpow_pos_of_pos hR₀ _
  have hB : 1 ≤ B := by dsimp only [B]; linarith
  have hlogR : Real.log R ≤ B := by
    change ‖Real.log R‖ ≤ 1 * ‖B‖ at hlog
    simpa only [Real.norm_of_nonneg (Real.log_nonneg hR₁), one_mul,
      Real.norm_of_nonneg hBp.le] using hlog
  have hq : 0 < q := Real.rpow_pos_of_pos hR₀ _
  have hqhalf : q ≤ 1 / 2 := calc
    q ≤ R ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR₁ (by dsimp [a]; linarith)
    _ = R⁻¹ := Real.rpow_neg_one _
    _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hR
    _ = 1 / 2 := by norm_num
  have hre : ε / 2 / 4 = ε / 8 := by ring
  rw [hre] at hp
  refine ⟨hp.1, hp.2.1, hq, hqhalf, fun N K hN hK => ?_⟩
  have htail := Real.negMulLog_le_one_sub_self (show 0 ≤ 1 - q by linarith)
  have hf : - Real.log q ≤ 2 * B := by
    dsimp only [q]
    rw [Real.log_rpow hR₀, ← neg_mul]
    exact (mul_le_mul_of_nonneg_right (show -a ≤ 2 by dsimp [a]; linarith)
      (Real.log_nonneg hR₁)).trans (mul_le_mul_of_nonneg_left hlogR (by norm_num))
  have hbin : binaryEntropy q ≤ 3 * (q * B) := by
    change -q * Real.log q + Real.negMulLog (1 - q) ≤ _
    have h₁ := mul_le_mul_of_nonneg_left hf hq.le
    have h₂ := mul_le_mul_of_nonneg_left hB hq.le
    linarith
  have hqB : q * B = R ^ (-15 / 8 + ε / 2) := by
    dsimp only [q, a, B]
    rw [← Real.rpow_add hR₀]
    congr 1
    ring
  have hclock : binaryEntropy q + q * Real.log (K : ℝ) ≤
      4 * R ^ (-15 / 8 + ε / 2) := by
    calc
      _ ≤ 3 * (q * B) + q * B := add_le_add hbin (mul_le_mul_of_nonneg_left hK hq.le)
      _ = _ := by rw [hqB]; ring
  calc
    _ ≤ R ^ (-15 / 8 + ε / 2) + 4 * R ^ (-15 / 8 + ε / 2) :=
      add_le_add (hp.2.2 N hN) hclock
    _ = 5 * R ^ (-15 / 8 + ε / 2) := by ring
    _ ≤ B * R ^ (-15 / 8 + ε / 2) :=
      mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hR₀.le _)
    _ ≤ R ^ (-15 / 8 + ε) := by
      dsimp only [B]
      rw [← Real.rpow_add hR₀]
      exact Real.rpow_le_rpow_of_exponent_le hR₁ (by linarith)

end QG.Scalar.Records
