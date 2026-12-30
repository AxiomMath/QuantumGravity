import QG.Scalar.Measurements.Area.Synthesis.SlotClipping

/-! Uniform scalar prices for the projected target and the physical
synthesis when the finite dimensions and clipping caps are polynomial. -/

noncomputable section

open MeasureTheory Set Finset QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open QG.Boson QG.Recognition QG.Scalar.Measurements.Area.Physical
open QG.Scalar.Measurements.Area.Cone QG.Scalar.Geometry.NativeCoherentAnalytic

namespace QG.Scalar.Measurements.Area.Synthesis

theorem slot_aggregate_choice_bound {k n : ℕ} {L U R C : ℝ}
    (hL : 0 ≤ L) (hR : 0 ≤ R) (hC : 0 ≤ C) (hk : (k : ℝ) ≤ U)
    (w : Fin k → ℂ) (c : Fin k → Fin n → ℂ)
    (hCap : ∀ i, ‖w i‖ + L * ∑ j, ‖c i j‖ ≤ Real.exp (C*U^8*R)) :
    (∏ i, (‖w i‖ + L * ∑ j, ‖c i j‖)) ≤ Real.exp (C*U^9*R) := by
  calc
    _ ≤ ∏ _ : Fin k, Real.exp (C*U^8*R) :=
      prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hCap i)
    _ = Real.exp ((k : ℝ) * (C*U^8*R)) := by
      rw [prod_const, card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ U * (C*U^8*R) := mul_le_mul_of_nonneg_right hk (by positivity)
        _ = _ := by ring

/-- An exponential budget for the fourth norm, uniform across all
normalized projected targets with the same degree (k). -/
theorem whiteMonomialCoordinate_fourth_exp {K : Hilbert} (S : Sectors K)
    (b : WhiteBasis) {f : Amp} (hf : Amplitude f) {r : ℝ} (hr : 0 < r)
    (hR : ‖whiteReal f hf‖ ≤ r) (hI : ‖whiteImag f hf‖ ≤ r) (k : ℕ) :
    lpNorm (fun y => whiteMonomialCoordinate b f hf r y ^ k) 4 Gaussian.law ≤
      Real.exp ((4*k : ℝ)^2 + (4*k : ℝ) + 5) := by
  let n := 4*k
  let p := (n : ℝ)^2 + n + 5
  have hp : (0 : ℝ) ≤ p := by dsimp [p]; positivity
  have hTwo : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    norm_num at h
    exact h
  have hFour : (4 : ℝ) ≤ Real.exp 3 := by
    have h := Real.add_one_le_exp (3 : ℝ)
    norm_num at h
    exact h
  have hNF : (n.factorial : ℝ) ≤ Real.exp ((n : ℝ)^2) := by
    calc
      _ ≤ (n : ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
      _ ≤ (Real.exp (n : ℝ))^n := pow_le_pow_left₀ (by positivity)
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) _
      _ = _ := by rw [← Real.exp_nat_mul, pow_two]
  have hMain : lpNorm (fun y => whiteMonomialCoordinate b f hf r y ^ k) 4 Gaussian.law ^ 4 ≤
      Real.exp p := by
    refine (whiteMonomialCoordinate_pow_bound S b hf hr hR hI k).trans ?_
    change (2 : ℝ)^n * ((n.factorial : ℝ) * (4 * Real.exp (1/2))) ≤ Real.exp p
    have hN : (2 : ℝ)^n ≤ Real.exp (n : ℝ) := by
      calc
        _ ≤ (Real.exp 1)^n := pow_le_pow_left₀ (by norm_num) hTwo _
        _ = _ := by rw [← Real.exp_nat_mul, mul_one]
    calc
      _ ≤ Real.exp (n : ℝ) * (Real.exp ((n : ℝ)^2) * (Real.exp 3 * Real.exp (1/2))) := by gcongr
      _ = Real.exp ((n : ℝ) + ((n : ℝ)^2 + (3 + 1/2))) := by simp only [Real.exp_add]
      _ ≤ Real.exp p := Real.exp_le_exp.mpr (by dsimp [p]; linarith)
  have h := (pow_le_pow_iff_left₀ lpNorm_nonneg (Real.exp_pos p).le (by norm_num : (4 : ℕ) ≠ 0)).mp
    (hMain.trans (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by push_cast; linarith)))
  simpa [p, n, Nat.cast_mul] using h

theorem projected_white_monomial_fourth_exp {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band}
    (B : FlatInverse e H I) (hB : B.inverse = (markedModeInverse c I).inverse)
    (b : WhiteBasis) {Y : Profile} (hY : B.Admitted Y) (T : ℝ) (k : ℕ) :
    let f := projectedAmplitude c hY.1 T
    let hf := projectedAmplitude_valid c hY.1 T
    let r := max 1 (normAmp (B.test Y))
    lpNorm (fun y => whiteMonomialCoordinate b f hf r y ^ k) 4 Gaussian.law ≤
      Real.exp ((4*k : ℝ)^2 + (4*k : ℝ) + 5) := by
  intro f hf r
  have hr : 0 < r := (by norm_num : (0 : ℝ) < 1).trans_le (le_max_left _ _)
  have hAmp : normAmp f ≤ normAmp (B.test Y) := by
    rw [QG.Canonical.Null.FlatInverse.test, hB]
    exact projectedAmplitude_norm_le c hY.1 T
  have hSq : normAmp f ^ 2 ≤ r^2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (hAmp.trans (le_max_right _ _)) _
  rw [whiteCoordinates_norm_sq hf] at hSq
  have hR : ‖whiteReal f hf‖ ≤ r := by
    apply (sq_le_sq₀ (norm_nonneg _) hr.le).mp
    linarith only [hSq, sq_nonneg ‖whiteImag f hf‖]
  have hI : ‖whiteImag f hf‖ ≤ r := by
    apply (sq_le_sq₀ (norm_nonneg _) hr.le).mp
    linarith only [hSq, sq_nonneg ‖whiteReal f hf‖]
  exact whiteMonomialCoordinate_fourth_exp (sectors x.F) b hf hr hR hI k

/-- Any fixed polynomial bound for the physical scales and cardinalities
implies a fixed polynomial bound for the logarithmic operator price. -/
theorem slot_operator_polynomial_price {d k n : ℕ} {U R P C M : ℝ} (q : ℕ)
    (hU : 16 ≤ U) (hR : 0 ≤ R) (hP : 0 ≤ P) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hk : (k : ℝ) ≤ U) (hd : (d : ℝ) ≤ U^q) (hn : (n : ℝ) ≤ U^q)
    (hRP : R ≤ U^q) (hPP : P ≤ U^q) (hCP : C ≤ U^q) (hMP : M ≤ U^q) :
    let price := (d : ℝ) * (2*P+3+U^16*R/4) + (k : ℝ)*(n+1) +
      (2*k : ℝ) * (Real.log 2 + U^16*R/8) + C*U^9*R
    0 ≤ price + M ∧ Real.log 2 + (price + M) ≤ U^(2*q+18 : ℕ) := by
  intro price
  let X := U^q
  have hU₀ : 0 ≤ U := by linarith only [hU]
  have hU₁ : 1 ≤ U := by linarith only [hU]
  have hX : 1 ≤ X := one_le_pow₀ hU₁
  have hU16 : 1 ≤ U^16 := one_le_pow₀ hU₁
  have hU17 : 1 ≤ U^17 := one_le_pow₀ hU₁
  have hLog₀ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hLog : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith only [h]
  have hRight : 1 ≤ U^17 * X^2 := one_le_mul_of_one_le_of_one_le hU17 (one_le_pow₀ hX)
  have hS : X ≤ X^2 := by nlinarith only [mul_le_mul_of_nonneg_right hX (by positivity : 0 ≤ X)]
  have hYX : X ≤ U^16*X := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hU16 (by positivity : 0 ≤ X)
  have hYX₁ : 1 ≤ U^16*X := hX.trans hYX
  have hGrid : (d : ℝ) * (2*P+3+U^16*R/4) ≤ 6*(U^17*X^2) := by
    have hR' : U^16*R ≤ U^16*X := mul_le_mul_of_nonneg_left hRP (by positivity)
    have hP' : P ≤ U^16*X := hPP.trans hYX
    have hInner : 2*P+3+U^16*R/4 ≤ 6*(U^16*X) := by
      linarith only [hR', hP', hYX₁]
    calc
      _ ≤ X * (6*(U^16*X)) := mul_le_mul hd hInner (by positivity) (by positivity)
      _ = 6*(U^16*X^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hU₁ (show 16 ≤ 17 by norm_num)) (sq_nonneg X))
        (by norm_num)
  have hChoice : (k : ℝ)*(n+1) ≤ 2*(U^17*X^2) := by
    calc
      _ ≤ U * (X+1) := by gcongr
      _ ≤ U * (2*X) := mul_le_mul_of_nonneg_left (by linarith only [hX]) hU₀
      _ = 2*(U*X) := by ring
      _ ≤ _ := by
        gcongr
        exact (pow_one U).symm.le.trans (pow_le_pow_right₀ hU₁ (by norm_num))
  have hDiff : (2*k : ℝ)*(Real.log 2 + U^16*R/8) ≤ 4*(U^17*X^2) := by
    have hR' : U^16*R ≤ U^16*X := mul_le_mul_of_nonneg_left hRP (by positivity)
    have hInner : Real.log 2 + U^16*R/8 ≤ 2*(U^16*X) := by
      linarith only [hYX₁, hLog, hR']
    calc
      _ ≤ (2*U) * (2*(U^16*X)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hk (by norm_num)) hInner (by positivity) (by positivity)
      _ = 4*(U^17*X) := by ring
      _ ≤ _ := by gcongr
  have hCoeff : C*U^9*R ≤ U^17*X^2 := by
    calc
      _ ≤ X*U^9*X := by gcongr
      _ = U^9*X^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hU₁ (show 9 ≤ 17 by norm_num)) (sq_nonneg X)
  have hMX : M ≤ U^17*X^2 := hMP.trans (hS.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hU17 (by positivity : 0 ≤ X^2)))
  have hSum : Real.log 2 + (price + M) ≤ 16*(U^17*X^2) := by
    dsimp only [price]
    linarith only [hGrid, hChoice, hDiff, hCoeff, hMX, hRight, hLog]
  refine ⟨by dsimp [price]; positivity, hSum.trans ?_⟩
  calc
    _ ≤ U*(U^17*X^2) := mul_le_mul_of_nonneg_right hU (by positivity)
    _ = _ := by
      dsimp [X]
      rw [← pow_mul, ← pow_add]
      conv_lhs => lhs; rw [← pow_one U]
      rw [← pow_add]
      congr 1
      omega

end QG.Scalar.Measurements.Area.Synthesis
