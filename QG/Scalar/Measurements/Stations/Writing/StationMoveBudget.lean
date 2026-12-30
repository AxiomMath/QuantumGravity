import QG.ScalarModel.Processes

/-! A rapid budget for frame transport and the subsequent number interpolation. -/

noncomputable section

open Filter QG.ScalarModel

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationMoveBudget {F M B : ℝ} (hF : 0 ≤ F) (hM : 0 ≤ M) (hB : 0 < B)
    {η : ℕ → ℝ} (hη : ∀ N, 0 < η N)
    (hr : rapid atTop (fun N : ℕ => (N:ℝ)) η) :
    ∃ ε : ℕ → ℝ, (∀ N, 0 < ε N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) ε ∧
      ∀ᶠ N : ℕ in atTop, ε N ≤ 1 ∧
      ∀ n : ℝ, 0 ≤ n → n ≤ B*(N:ℝ)^3 →
        let T := 1 + 4*n*M
        let d := 4*n*η N
        let b := F*T^5*d
        3*T*d ≤ 1/2 ∧ b ≤ Real.log (3/2) ∧ (56*n+2112*n^2)*b ≤ (ε N)^3 := by
  let D := max B (1+4*B*M)
  have hD : 1 ≤ D := (le_add_of_nonneg_right (by positivity : 0 ≤ 4*B*M)).trans (le_max_right _ _)
  let x (N : ℕ) := D * (max 1 (N:ℝ))^3
  have hx (N : ℕ) : 1 ≤ x N :=
    le_trans (one_le_pow₀ (le_max_left 1 (N:ℝ)))
      (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans (le_max_left 1 (N:ℝ))) _) hD)
  let δ (N : ℕ) := 10000*(1+F)*(x N)^8*η N
  have hδ (N : ℕ) : 0 < δ N := by
    dsimp only [δ]
    have hx₀ := zero_lt_one.trans_le (hx N)
    positivity [hη N]
  have hRapidδ : rapid atTop (fun N : ℕ => (N:ℝ)) δ := by
    intro p hp
    let A := 10000*(1+F)*D^8
    have hA : 0 < A := by
      dsimp only [A]
      have hD₀ := zero_lt_one.trans_le hD
      positivity
    obtain ⟨L, hL, hRate⟩ := hr (p+24) (by positivity)
    refine ⟨A*L, mul_pos hA hL, ?_⟩
    filter_upwards [hRate, eventually_ge_atTop (1 : ℕ)] with N hRateN hN
    have hOne : (1:ℝ) ≤ N := Nat.one_le_cast.mpr hN
    have hPos := zero_lt_one.trans_le hOne
    rw [abs_of_pos (hη N), abs_of_nonneg (Real.rpow_nonneg hPos.le _)] at hRateN
    have hPow : (N:ℝ)^24 * (N:ℝ)^(-(p+24)) = (N:ℝ)^(-p) := by
      rw [← Real.rpow_natCast (N:ℝ) 24, ← Real.rpow_add hPos]
      congr 1
      push_cast
      ring
    have hExpand : δ N = A*(N:ℝ)^24*η N := by
      dsimp only [δ, A, x]
      rw [max_eq_right hOne, mul_pow, ← pow_mul]
      ring
    rw [abs_of_pos (hδ N), hExpand, abs_of_nonneg (Real.rpow_nonneg hPos.le _)]
    calc
      _ ≤ A*(N:ℝ)^24*(L*(N:ℝ)^(-(p+24))) :=
        mul_le_mul_of_nonneg_left hRateN (mul_nonneg hA.le (pow_nonneg hPos.le _))
      _ = (A*L)*((N:ℝ)^24*(N:ℝ)^(-(p+24))) := by ring
      _ = _ := by rw [hPow]
  let ε (N : ℕ) := (δ N)^(1/3:ℝ)
  have hε (N : ℕ) : 0 < ε N := Real.rpow_pos_of_pos (hδ N) _
  have hCube (N : ℕ) : (ε N)^3 = δ N := by
    dsimp only [ε]
    rw [← Real.rpow_mul_natCast (hδ N).le, show (1/3:ℝ)*(3:ℕ) = 1 by norm_num, Real.rpow_one]
  have hRapidε : rapid atTop (fun N : ℕ => (N:ℝ)) ε := by
    intro p hp
    obtain ⟨L, hL, hRate⟩ := hRapidδ (3*p) (by positivity)
    refine ⟨L^(1/3:ℝ), Real.rpow_pos_of_pos hL _, ?_⟩
    filter_upwards [hRate] with N hRateN
    have hN₀ : (0:ℝ) ≤ N := Nat.cast_nonneg N
    rw [abs_of_pos (hδ N), abs_of_nonneg (Real.rpow_nonneg hN₀ _)] at hRateN
    have hRoot := Real.rpow_le_rpow (hδ N).le hRateN (by norm_num : 0 ≤ (1/3:ℝ))
    have hPow : ((N:ℝ)^(-(3*p)))^(1/3:ℝ) = (N:ℝ)^(-p) := by
      rw [← Real.rpow_mul hN₀]
      congr 1
      ring
    rw [Real.mul_rpow hL.le (Real.rpow_nonneg hN₀ _), hPow] at hRoot
    simpa only [abs_of_pos (hε N), abs_of_nonneg (Real.rpow_nonneg hN₀ _), ε] using hRoot
  refine ⟨ε, hε, hRapidε, ?_⟩
  let R := min (1/2:ℝ) (Real.log (3/2))
  have hR : 0 < R := lt_min (by norm_num) (Real.log_pos (by norm_num))
  obtain ⟨L, _, hRate⟩ := hRapidδ 1 zero_lt_one
  have hLarge : ∀ᶠ N : ℕ in atTop, max 1 (L/R) ≤ (N:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hRate, hLarge] with N hRateN hLargeN
  have hOne : (1:ℝ) ≤ N := (le_max_left _ _).trans hLargeN
  have hPos := zero_lt_one.trans_le hOne
  have hSmall : δ N ≤ R := by
    rw [abs_of_pos (hδ N), Real.rpow_neg_one, abs_of_nonneg (inv_nonneg.mpr hPos.le)] at hRateN
    have hLargeR := (div_le_iff₀ hR).mp ((le_max_right 1 (L/R)).trans hLargeN)
    have hDiv : L / (N:ℝ) ≤ R := (div_le_iff₀ hPos).mpr (by simpa only [mul_comm] using hLargeR)
    exact hRateN.trans (by simpa only [div_eq_mul_inv] using hDiv)
  have hδOne : δ N ≤ 1 :=
    (hSmall.trans (min_le_left _ _)).trans (by norm_num)
  refine ⟨by simpa only [ε, Real.one_rpow] using
      Real.rpow_le_rpow (hδ N).le hδOne (by norm_num : 0 ≤ (1/3:ℝ)), ?_⟩
  intro n hn hnB T d b
  let X := x N
  have hX : 1 ≤ X := hx N
  have hX₀ := zero_le_one.trans hX
  have hXN : X = D*(N:ℝ)^3 := by simp only [X, x, max_eq_right hOne]
  have hNpow : 1 ≤ (N:ℝ)^3 := one_le_pow₀ hOne
  have hnX : n ≤ X := by
    rw [hXN]
    exact hnB.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hPos.le _))
  have hTX : T ≤ X := by
    dsimp only [T]
    calc
      _ ≤ (N:ℝ)^3 + 4*(B*(N:ℝ)^3)*M :=
        add_le_add hNpow
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnB (by norm_num)) hM)
      _ = (1+4*B*M)*(N:ℝ)^3 := by ring
      _ ≤ X := by
        rw [hXN]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hPos.le _)
  have hT₀ : 0 ≤ T := by dsimp only [T]; positivity
  have hd₀ : 0 ≤ d := by dsimp only [d]; positivity [hη N]
  have hb₀ : 0 ≤ b := by dsimp only [b]; positivity
  have hdX : d ≤ 4*X*η N :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnX (by norm_num)) (hη N).le
  have hbX : b ≤ 4*F*X^6*η N := by
    calc
      _ ≤ F*X^5*(4*X*η N) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT₀ hTX 5) hF)
          hdX hd₀ (mul_nonneg hF (pow_nonneg hX₀ _))
      _ = _ := by ring
  have hMajor (r : ℕ) (hOrder : r ≤ 8) {a : ℝ} (ha : a ≤ 10000*(1+F)) :
      a*X^r*η N ≤ δ N :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul ha (pow_le_pow_right₀ hX hOrder) (pow_nonneg hX₀ _) (by positivity)) (hη N).le
  have hTd : 3*T*d ≤ δ N := by
    calc
      _ ≤ 3*X*(4*X*η N) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hTX (by norm_num)) hdX hd₀ (by positivity)
      _ = 12*X^2*η N := by ring
      _ ≤ δ N := hMajor 2 (by decide) (by linarith only [hF])
  have hCoef : 56*n+2112*n^2 ≤ 2168*X^2 := by
    have hSq : X ≤ X^2 := by
      simpa only [pow_one] using (pow_le_pow_right₀ hX (by decide : 1 ≤ (2:ℕ)))
    calc
      _ ≤ 56*X^2 + 2112*X^2 :=
        add_le_add (mul_le_mul_of_nonneg_left (hnX.trans hSq) (by norm_num))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hnX 2) (by norm_num))
      _ = _ := by ring
  refine ⟨hTd.trans (hSmall.trans (min_le_left _ _)),
    hbX.trans ((hMajor 6 (by decide) (by linarith only [hF])).trans
      (hSmall.trans (min_le_right _ _))), ?_⟩
  rw [hCube]
  calc
    _ ≤ (2168*X^2)*(4*F*X^6*η N) :=
      mul_le_mul hCoef hbX hb₀ (by positivity)
    _ = (8672*F)*X^8*η N := by ring
    _ ≤ δ N := hMajor 8 (by decide) (by linarith only [hF])

end QG.Scalar.Measurements.Stations
