import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadHalfDecay

/-! A common scalar price for the three terms in a shell form bound. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false

theorem broad_shell_price (p : ℕ) {kq kv ks km kp h : ℝ}
    (hq : 0 ≤ kq) (hv : 0 ≤ kv) (hc : 0 ≤ ks) (hm : 1 ≤ km) (hp : 0 ≤ kp) (hh : 0 < h) :
    ∃ K ≥ (0:ℝ), ∀ {L s u d A : ℝ},
      0 < L → 0 < s → 1 ≤ u → u ≤ A → 0 ≤ d → 1 ≤ A →
      (1+6*L/s)^(p+p+1+3)*d ≤ L*A → d ≤ L*Real.sqrt (L/s)*A →
      let V := kq * (u^122 * s⁻¹ * d) * (1+L/s)^(p+p+1) * (1+s/L)
      let Y := kp*A*(((1+6*L/s)^(p+1)*(2+24*u*(s/L)))*(kv*u^122/s*d^2))
      let M := km*A^2
      let X := kp*A^2
      let α := (ks*u^122/s*d^3)/L^2
      V + 2*M*|-h/L| * Y + α*(8*M^2*X) ≤ K*A^131*Real.sqrt (min (L/s) (s/L)) := by
  let q := p+p+1
  let Cq := kq*(2:ℝ)^(q+1)
  let Cv := (2*km*h*kp*kv)*(26*(7:ℝ)^(p+1))
  let Cs := 8*ks*km^2*kp
  have hkm : 0 ≤ km := zero_le_one.trans hm
  have hCq : 0 ≤ Cq := by dsimp only [Cq]; positivity
  have hCv : 0 ≤ Cv := by dsimp only [Cv]; positivity
  have hCs : 0 ≤ Cs := by dsimp only [Cs]; positivity
  refine ⟨Cq+Cv+Cs, by positivity, ?_⟩
  intro L s u d A hL hs hu huA hd hA hCut hLow V Y M X α
  let σ := min (L/s) (s/L)
  let B := ((1+6*L/s)^(p+1)*(2+24*u*(s/L)))*(1/s*d^2)/L
  let D := (1/s*d^3)/L^2
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hσ : 0 ≤ σ := le_min (by positivity) (by positivity)
  have hσ₁ : σ ≤ 1 := by
    rcases le_total L s with hLs | hsL
    · exact (min_le_left _ _).trans ((div_le_one hs).2 hLs)
    · exact (min_le_right _ _).trans ((div_le_one hL).2 hsL)
  have hRoot : σ ≤ Real.sqrt σ := by
    apply Real.le_sqrt_of_sq_le
    rw [pow_two]
    exact mul_le_of_le_one_right hσ hσ₁
  have huPow : u^122 ≤ A^122 := pow_le_pow_left₀ hu₀ huA _
  have hBase : 1 ≤ 1+6*L/s := le_add_of_nonneg_right (by positivity)
  have hCutP : (1+6*L/s)^(p+3)*d ≤ L*A :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hBase (by omega : p+3 ≤ p+p+1+3)) hd).trans hCut
  have hHalf := broad_half_decay q hL hs hd hA hCut hLow
  obtain ⟨_, hBand, hCube⟩ := broad_band_decay p hL hs hu hd hA hCutP hLow
  have hBandA : B ≤ 26*7^(p+1)*A*A^2*σ := by
    refine hBand.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left huA (by positivity)) (sq_nonneg _)) hσ
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hV : V ≤ Cq*A^123*Real.sqrt σ := by
    calc
      _ = (kq*u^122)*(s⁻¹*d*(1+L/s)^q*(1+s/L)) := by dsimp only [V, q]; ring
      _ ≤ (kq*A^122)*(2^(q+1)*A*Real.sqrt σ) := mul_le_mul
        (mul_le_mul_of_nonneg_left huPow hq) hHalf (by positivity) (by positivity)
      _ = _ := by dsimp only [Cq]; ring
  have hAbs : |-h/L| = h/L := by rw [abs_div, abs_neg, abs_of_pos hh, abs_of_pos hL]
  have hMixed : 2*M*|-h/L| * Y ≤ Cv*A^128*σ := by
    calc
      _ = (2*km*h*kp*kv)*(A^3*u^122)*B := by rw [hAbs]; dsimp only [M, Y, B]; ring
      _ ≤ (2*km*h*kp*kv)*(A^3*A^122)*(26*7^(p+1)*A*A^2*σ) := mul_le_mul
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left huPow (by positivity)) (by positivity))
        hBandA hB (by positivity)
      _ = _ := by dsimp only [Cv]; ring
  have hCubic : α*(8*M^2*X) ≤ Cs*A^131*σ := by
    calc
      _ = Cs*(u^122*A^6)*D := by dsimp only [α, M, X, Cs, D]; ring
      _ ≤ Cs*(A^122*A^6)*(A^3*σ) := mul_le_mul
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right huPow (by positivity)) hCs)
        hCube hD (by positivity)
      _ = _ := by ring
  have hPow (n : ℕ) (hn : n ≤ 131) : A^n ≤ A^131 := pow_le_pow_right₀ hA hn
  calc
    _ ≤ Cq*A^123*Real.sqrt σ + Cv*A^128*σ + Cs*A^131*σ :=
      add_le_add (add_le_add hV hMixed) hCubic
    _ ≤ Cq*A^131*Real.sqrt σ + Cv*A^131*Real.sqrt σ + Cs*A^131*Real.sqrt σ :=
      add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hPow 123 (by decide)) hCq)
          (Real.sqrt_nonneg _))
        (mul_le_mul (mul_le_mul_of_nonneg_left (hPow 128 (by decide)) hCv) hRoot hσ (by positivity)))
        (mul_le_mul_of_nonneg_left hRoot (by positivity))
    _ = _ := by change _ = (Cq+Cv+Cs)*A^131*Real.sqrt σ; ring

end QG.Scalar.Dynamics.Radiation
