import QG.Scalar.Dynamics.Radiation.Counting.LargeChargeJoin

/-! Small-clock charge prices on the two retained ranges. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Recognition

private theorem rpow_add_rat {L : ℝ} (hL : 0 < L) (p q : ℝ) :
    L^p * L^q = L^(p+q) := (Real.rpow_add hL p q).symm

private theorem smallClock_low_price {L s R G K : ℝ}
    (hL : 1 ≤ L) (hs : 1 ≤ s) (hR : 1 ≤ R) (hR' : R ≤ L^(1/100 : ℝ))
    (hG : 0 ≤ G) (hG' : G ≤ L^(1/1000 : ℝ)) (hK : 0 ≤ K) :
    (if s ≤ L^(1/4 : ℝ) then 1 else G) *
      (K*((s * R + R)/L) + G*L^(-(3 : ℝ))*R^3) ≤
      (s^2/L) * (2*K*(s⁻¹+L^(-(1/1000 : ℝ))) + L^(-(1/1000 : ℝ))) * R^(3/2 : ℝ) := by
  let A : ℝ := if s ≤ L^(1/4 : ℝ) then 1 else G
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hsp : 0 < s := zero_lt_one.trans_le hs
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hA : 0 ≤ A := by dsimp only [A]; split_ifs <;> positivity
  have hA' : A ≤ L^(1/1000 : ℝ) := by
    dsimp only [A]
    split_ifs
    · exact Real.one_le_rpow hL (by norm_num)
    · exact hG'
  have hAs : A/s ≤ s⁻¹+L^(-(1/1000 : ℝ)) := by
    dsimp only [A]
    split_ifs with hh
    · rw [one_div]
      exact le_add_of_nonneg_right (by positivity)
    · calc
        _ ≤ L^(1/1000 : ℝ) / L^(1/4 : ℝ) :=
          div_le_div_of_nonneg_right hG' hsp.le |>.trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) (le_of_not_ge hh))
        _ = L^(1/1000-1/4 : ℝ) := (Real.rpow_sub hLp _ _).symm
        _ ≤ L^(-(1/1000 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  have hshape : s * R + R ≤ 2*s*R^(3/2 : ℝ) := by
    have h₂ : R ≤ R^(3/2 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one R]
      exact Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
    calc
      _ ≤ s * R^(3/2 : ℝ) + s * R^(3/2 : ℝ) := add_le_add
        (mul_le_mul_of_nonneg_left h₂ hsp.le)
        (h₂.trans (le_mul_of_one_le_left (by positivity) hs))
      _ = _ := by ring
  have hterm1 :
      A * (K*((s * R + R)/L)) ≤
        (s^2/L) * (2*K*(s⁻¹+L^(-(1/1000 : ℝ)))) * R^(3/2 : ℝ) := by
    calc
      _ ≤ A * (K*((2*s*R^(3/2 : ℝ))/L)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hshape hLp.le) hK) hA
      _ = (s^2/L) * (2*K*(A/s)) * R^(3/2 : ℝ) := by field_simp
      _ ≤ _ := by gcongr
  have hterm2 :
      A * (G*L^(-(3 : ℝ))*R^3) ≤
        (s^2/L) * L^(-(1/1000 : ℝ)) * R^(3/2 : ℝ) := by
    have hR3 : R^3 ≤ L^(3/100 : ℝ) := by
      calc
        _ ≤ (L^(1/100 : ℝ))^3 := pow_le_pow_left₀ hRp.le hR' _
        _ = _ := by rw [← Real.rpow_mul_natCast hLp.le]; norm_num
    calc
      _ ≤ L^(1/1000 : ℝ) * (L^(1/1000 : ℝ)*L^(-(3 : ℝ))*L^(3/100 : ℝ)) := by gcongr
      _ = L^(1/1000 + (1/1000 + -3 + 3/100) : ℝ) := by rw [← Real.rpow_add hLp, ← Real.rpow_add hLp, ← Real.rpow_add hLp]
      _ ≤ L^(-1 - 1/1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ = L⁻¹ * L^(-(1/1000 : ℝ)) := by
        rw [← Real.rpow_neg_one, rpow_add_rat hLp]
        congr 1
      _ ≤ _ := by
        rw [div_eq_mul_inv]
        have h₁ : 1 ≤ s^2 := one_le_pow₀ hs
        have h₂ : 1 ≤ R^(3/2 : ℝ) := Real.one_le_rpow hR (by norm_num)
        calc
          _ = (1*L⁻¹)*L^(-(1/1000 : ℝ))*1 := by ring
          _ ≤ _ := mul_le_mul
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (by positivity)) (by positivity))
            h₂ zero_le_one (by positivity)
  change A * _ ≤ _
  rw [mul_add]
  exact (add_le_add hterm1 hterm2).trans_eq (by ring)

private theorem smallClock_band_price {L R G : ℝ}
    (hL : 1 ≤ L) (hR : 1 ≤ R) (hR' : L^(1/100 : ℝ) ≤ R)
    (hG : 0 ≤ G) (hG' : G ≤ L^(1/1000 : ℝ)) :
    G*(1+R) ≤ 2 * L^(-(1/1000 : ℝ))*R^(3/2 : ℝ) := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hRs : L^(1/200 : ℝ) ≤ R^(1/2 : ℝ) := by
    rw [show (1/200 : ℝ) = 1/100 * (1/2) by norm_num, Real.rpow_mul hLp.le]
    exact Real.rpow_le_rpow (by positivity) hR' (by norm_num)
  have hshape : R ≤ L^(-(1/200 : ℝ))*R^(3/2 : ℝ) := by
    rw [Real.rpow_neg hLp.le, ← div_eq_inv_mul, le_div_iff₀ (by positivity : 0 < L^(1/200 : ℝ))]
    calc
      _ ≤ R * R^(1/2 : ℝ) := mul_le_mul_of_nonneg_left hRs hRp.le
      _ = _ := by
        conv_lhs => arg 1; rw [← Real.rpow_one R]
        rw [← Real.rpow_add hRp]
        congr 1
        ring
  calc
    _ ≤ G*(2*R) := by gcongr; linarith
    _ ≤ L^(1/1000 : ℝ)*(2*(L^(-(1/200 : ℝ))*R^(3/2 : ℝ))) := by gcongr
    _ = 2 * L^(1/1000 + -(1/200) : ℝ) * R^(3/2 : ℝ) := by
      rw [← rpow_add_rat hLp]
      ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL (show (1/1000 + -(1/200) : ℝ) ≤ -(1/1000) by norm_num))
        (by norm_num)) (by positivity)

variable {c : Constants} {x : Realized c}

/-- The scaled charge estimate at low energies and the restored charge
price at intermediate energies both fit a strictly summable dyadic price. -/
theorem largeCharge_small_clock_prices (w : Field x) (d : History)
    {L b G F : ℕ → ℝ} {C : ℕ → Four} {small : ℕ → Prop} [DecidablePred small]
    {K : ℝ} (hK : 0 ≤ K) (hL : Tendsto L atTop atTop)
    (hs : Tendsto (countScale L b) atTop atTop) (hG : subpower atTop L G 0)
    (hF : subpower atTop L F 0)
    (hLow : ∀ᶠ n in atTop, small n → ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(1/100 : ℝ) →
      ∀ v : x.H.E, (∀ᵐ e ∂x.F.energy.law v, (2 : ℝ)^j ≤ 1+e ∧
        1+e ≤ 2*(2 : ℝ)^j ∧ 1+e ≤ (L n)^(9/10 : ℝ)) →
      let R := (2 : ℝ)^j
      let s := countScale L b n
      let A := if s ≤ (L n)^(1/4 : ℝ) then 1 else |G n|
      CenteredChargeBound x (C n) (exitRun w d (L n) (b n) (x.F.scaling (L n) v))
        (A * (K*((s*R+R)/L n) + |G n| *(L n)^(-(3 : ℝ))*R^3) * ‖v‖))
    (hMid : ∀ᶠ n in atTop, small n → ∀ j : ℕ,
      (L n)^(1/100 : ℝ) < (2 : ℝ)^j → (2 : ℝ)^j ≤ (L n)^(9/10 : ℝ) →
      ∀ v : x.H.E, (∀ᵐ e ∂x.F.energy.law v, (2 : ℝ)^j ≤ 1+e ∧
        1+e ≤ 2*(2 : ℝ)^j ∧ 1+e ≤ (L n)^(9/10 : ℝ)) →
      let R := (2 : ℝ)^j
      CenteredChargeBound x (C n) (exitRun w d (L n) (b n) (x.F.scaling (L n) v))
        ((L n*b n^4) * |F n| *(1+R)*‖v‖)) :
    ∃ price : ℕ → ℝ, Tendsto price atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, 0 ≤ price n ∧ (small n → ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(9/10 : ℝ) →
        ∀ v : x.H.E, (∀ᵐ e ∂x.F.energy.law v, (2 : ℝ)^j ≤ 1+e ∧
          1+e ≤ 2*(2 : ℝ)^j ∧ 1+e ≤ (L n)^(9/10 : ℝ)) →
        CenteredChargeBound x (C n) (exitRun w d (L n) (b n) (x.F.scaling (L n) v))
          ((L n*b n^4)*price n*((2 : ℝ)^j)^(3/2 : ℝ)*‖v‖)) := by
  let t (n : ℕ) := (L n)^(-(1/1000 : ℝ))
  let s := countScale L b
  let P (n : ℕ) := 2*K*((s n)⁻¹+t n)+3*t n
  have ht : Tendsto t atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/1000)).comp hL
  have htInv : Tendsto (fun n => (s n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hs
  refine ⟨P, ?_, ?_⟩
  · simpa only [mul_zero,add_zero] using ((htInv.add ht).const_mul (2*K)).add (ht.const_mul 3)
  filter_upwards [hL.eventually (eventually_ge_atTop 1), hs.eventually (eventually_ge_atTop 1),
    hG (1/1000) (by norm_num),hF (1/1000) (by norm_num),hLow,hMid] with n hLn hsn hGn hFn hLow hMid
  have hLp : 0 < L n := zero_lt_one.trans_le hLn
  have hsa : (s n)^2/L n = L n*b n^4 := by dsimp [s,countScale]; field_simp
  have hG' : |G n| ≤ (L n)^(1/1000 : ℝ) := by simpa only [zero_add] using hGn
  have hF' : |F n| ≤ (L n)^(1/1000 : ℝ) := by simpa only [zero_add] using hFn
  have hP : 0 ≤ P n := by dsimp [P,t]; positivity
  refine ⟨hP, fun hsmall j hj v hv => ?_⟩
  let R := (2 : ℝ)^j
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  by_cases h : R ≤ (L n)^(1/100 : ℝ)
  · apply (hLow hsmall j h v hv).mono
    have hp := smallClock_low_price hLn hsn hR h (abs_nonneg (G n)) hG' hK
    rw [hsa] at hp
    refine mul_le_mul_of_nonneg_right (hp.trans ?_) (norm_nonneg _)
    dsimp only [P,t]
    gcongr
    have ht' : 0 ≤ (L n)^(-(1/1000 : ℝ)) := by positivity
    linarith only [ht']
  · apply (hMid hsmall j (lt_of_not_ge h) hj v hv).mono
    have hp := smallClock_band_price hLn hR (lt_of_not_ge h).le (abs_nonneg (F n)) hF'
    rw [mul_assoc (L n*b n^4)]
    refine mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hp (by positivity)).trans ?_) (norm_nonneg _)
    rw [← mul_assoc]
    change (L n*b n^4) * (2*t n) * R^(3/2 : ℝ) ≤ (L n*b n^4)*P n*R^(3/2 : ℝ)
    gcongr
    have ht' : 0 ≤ t n := by dsimp [t]; positivity
    have hk' : 0 ≤ 2*K*((s n)⁻¹+t n) := by positivity
    dsimp only [P]
    linarith only [ht',hk']

end QG.Scalar.Dynamics.Radiation
