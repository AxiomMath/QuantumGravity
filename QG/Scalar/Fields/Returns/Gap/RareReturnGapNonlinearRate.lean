import QG.Scalar.Fields.Returns.Closing.RareReturnWickCenteredEstimate
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialOpening

/-! Subpower prices for the signed free closing word. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel
open private radial_shear_ceiling_subpower from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialOpening
open private radialSubpower_mono radialSubpower_const radialSubpower_mul radialSubpower_rpow
  radialSubpower_one_add_of_one_le from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate

private theorem freeClosingSmall_price {L b P : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hs : Tendsto (countScale L b) atTop (𝓝 0))
    (hP : subpower atTop L P 0) :
    ∀ᶠ n in atTop, |b n| * |P n| ≤ 1 := by
  filter_upwards [hL.eventually (eventually_ge_atTop (1 : ℝ)), hs.eventually (ge_mem_nhds zero_lt_one),
    hP (1/2) (by norm_num)] with n hLn hS hPn
  have hLp : 0 ≤ L n := zero_le_one.trans hLn
  have hRoot : L n ^ (1/2 : ℝ) = Real.sqrt (L n) := (Real.sqrt_eq_rpow _).symm
  have hPrice : |P n| ≤ Real.sqrt (L n) := by simpa only [zero_add, hRoot] using hPn
  have hSq : (|b n| * Real.sqrt (L n)) ^ 2 ≤ (1 : ℝ)^2 := by
    rw [mul_pow, sq_abs, Real.sq_sqrt hLp, one_pow]
    simpa only [countScale, mul_comm (b n ^ 2)] using hS
  exact (mul_le_mul_of_nonneg_left hPrice (abs_nonneg _)).trans
    ((sq_le_sq₀ (by positivity) zero_le_one).mp hSq)

/-- The explicit exponentials of the centered free-word Taylor estimate
are uniformly bounded in the small-count regime. Its two remaining prices
have one common subpower coefficient multiplying `b² + |b| s`. -/
theorem rareReturn_gapNonlinear_free_rate {L b D K : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hs : Tendsto (countScale L b) atTop (𝓝 0))
    (hD : subpower atTop L D 0) (hK : subpower atTop L K 0)
    (hK₀ : ∀ᶠ n in atTop, 0 ≤ K n) :
    ∃ E : ℕ → ℝ, subpower atTop L E 0 ∧
      ∀ᶠ n in atTop,
        let s := countScale L b n
        2 * D n ^ 2 * Real.exp (2 * D n * |b n|) * b n ^ 2 +
            (|b n| * s * K n) * Real.exp (|b n| * s * K n) * Real.exp (2 * D n * |b n|) ≤
          E n * (b n ^ 2 + |b n| * s) := by
  let E (n : ℕ) := Real.exp 3 * (2 * D n ^ 2 + |K n|)
  have hE : subpower atTop L E 0 := by
    intro ε hε
    let δ := ε/3
    have hδ : 0 < δ := by dsimp [δ]; positivity
    filter_upwards [hL.eventually (eventually_ge_atTop (1 : ℝ)), hD δ hδ, hK δ hδ,
      ((tendsto_rpow_atTop hδ).comp hL).eventually (eventually_ge_atTop (3 * Real.exp 3))]
      with n hLn hDn hKn hC
    have hLpos : 0 < L n := zero_lt_one.trans_le hLn
    have hδpow : 1 ≤ L n ^ δ := Real.one_le_rpow hLn hδ.le
    simp only [zero_add] at hDn hKn
    have hDs : D n ^ 2 ≤ (L n ^ δ)^2 := by
      rw [← sq_abs (D n)]
      exact pow_le_pow_left₀ (abs_nonneg _) hDn 2
    have hKs : |K n| ≤ (L n ^ δ)^2 := hKn.trans (by nlinarith [sq_nonneg (L n ^ δ - 1)])
    rw [zero_add, abs_of_nonneg (show 0 ≤ E n by dsimp [E]; positivity)]
    calc
      E n ≤ (3 * Real.exp 3) * (L n ^ δ)^2 := by
        calc
          E n ≤ Real.exp 3 * (3 * (L n ^ δ)^2) := by
            dsimp [E]
            exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
          _ = _ := by ring
      _ ≤ (L n ^ δ) * (L n ^ δ)^2 :=
        mul_le_mul_of_nonneg_right hC (sq_nonneg _)
      _ = L n ^ ε := by
        rw [_root_.sq, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
        congr 1
        dsimp [δ]
        ring
  refine ⟨E, hE, ?_⟩
  filter_upwards [hL.eventually (eventually_ge_atTop (1 : ℝ)),
    hs.eventually (ge_mem_nhds zero_lt_one),
    freeClosingSmall_price hL hs hD, freeClosingSmall_price hL hs hK, hK₀]
    with n hLn hS hDn hKn hKpos
  set s := countScale L b n
  change s ≤ 1 at hS
  have hs₀ : 0 ≤ s := mul_nonneg (zero_le_one.trans hLn) (sq_nonneg _)
  have hDexp : 2 * D n * |b n| ≤ 2 := by
    calc
      _ ≤ 2 * |D n| * |b n| := by gcongr; exact le_abs_self _
      _ ≤ 2 := by nlinarith only [hDn]
  have hKexp : |b n| * s * K n ≤ 1 := by
    calc
      _ ≤ |b n| * 1 * K n := by gcongr
      _ ≤ 1 := by simpa only [mul_one, abs_of_nonneg hKpos] using hKn
  have hE₁ : Real.exp (2 * D n * |b n|) ≤ Real.exp 3 :=
    Real.exp_le_exp.mpr (hDexp.trans (by norm_num))
  have hE₂ : Real.exp (|b n| * s * K n) * Real.exp (2 * D n * |b n|) ≤ Real.exp 3 := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  change _ ≤ E n * _
  calc
    _ ≤ 2 * D n ^ 2 * Real.exp 3 * b n ^ 2 + (|b n| * s * K n) * Real.exp 3 := by
      rw [mul_assoc (|b n| * s * K n)]
      gcongr
    _ = Real.exp 3 * ((2 * D n ^ 2) * b n ^ 2 + K n * (|b n| * s)) := by ring
    _ ≤ E n * (b n ^ 2 + |b n| * s) := by
      dsimp only [E]
      rw [abs_of_nonneg hKpos, mul_assoc (Real.exp 3) (2 * D n ^ 2 + K n)]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      nlinarith only [mul_nonneg hKpos (sq_nonneg (b n)),
        mul_nonneg (sq_nonneg (D n)) (mul_nonneg (abs_nonneg (b n)) hs₀)]

end QG.Scalar.Fields
