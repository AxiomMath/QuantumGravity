import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralNeighbourhood

/-! The polynomial cost of the singlet and momentum filters at the physical body scale. -/

noncomputable section

open QG.ScalarModel Set MeasureTheory Filter
open scoped Convolution FourierTransform

namespace QG.Scalar.Binding.PressureFillingNeutralScale

open PressureFillingMomentumBump PressureFillingMomentumTrace
open PressureFillingNeutralNeighbourhood PressureFillingNeutralSpectral
open private margin from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingMomentumBump

private theorem momentumBump_dilate {r A : ℝ} (hA : 0 < A) (z : Space3) :
    momentumBump (A * r) z = momentumBump r (A⁻¹ • z) := by
  unfold momentumBump margin
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hA.le), mul_inv]
  congr 1
  ring

private theorem momentumBump_integral_scale {r A : ℝ} (hA : 0 < A) :
    (∫ z, momentumBump (A * r) z) = A ^ 3 * (∫ z, momentumBump r z) := by
  have hdim : Module.finrank ℝ Space3 = 3 := by simp [Space3]
  simp_rw [momentumBump_dilate hA]
  rw [Measure.integral_comp_inv_smul, hdim, abs_of_nonneg (pow_nonneg hA.le _), smul_eq_mul]

open scoped InnerProductSpace in
/-- The translated-coordinate dilation gives the Fourier bump at the
comoving momentum, with exactly the Lebesgue Jacobian. -/
theorem fourier_momentumBump_scale {r A : ℝ} (hA : 0 < A) (k : Space3) :
    𝓕 (fun z => (momentumBump (A * r) z : ℂ)) k =
      A ^ 3 • 𝓕 (fun z => (momentumBump r z : ℂ)) (A • k) := by
  have hdim : Module.finrank ℝ Space3 = 3 := by simp [Space3]
  let f : Space3 → ℂ := fun z => Real.fourierChar (-⟪z, A • k⟫_ℝ) • (momentumBump r z : ℂ)
  calc
    _ = ∫ z, f (A⁻¹ • z) := by
      rw [Real.fourier_eq]
      apply integral_congr_ae
      filter_upwards with z
      dsimp only [f]
      rw [momentumBump_dilate hA, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
        inv_mul_cancel₀ hA.ne', one_mul]
    _ = A ^ 3 • ∫ z, f z := by
      simpa only [hdim, abs_of_nonneg (pow_nonneg hA.le 3)] using
        Measure.integral_comp_inv_smul (volume : Measure Space3) f A
    _ = _ := by rw [Real.fourier_eq]

/-- In the original Lebesgue translation measure in dimension three, the
integral of a self-convolution scales as the sixth power of the dilation. -/
theorem momentumWeight_integral_scale {r A : ℝ} (hr : 0 < r) (hA : 0 < A) :
    (∫ z, momentumWeight (A * r) z) = A ^ 6 * (∫ z, momentumWeight r z) := by
  unfold momentumWeight
  rw [integral_convolution _ (momentumBump_integrable (mul_pos hA hr))
    (momentumBump_integrable (mul_pos hA hr)),
    integral_convolution _ (momentumBump_integrable hr) (momentumBump_integrable hr)]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, momentumBump_integral_scale hA]
  ring

/-- Scaling the physical translation radius and the translation neighbourhood
by the same body scale preserves their sixth-power factor. -/
theorem neighbourhoodWeight_scale (r a b A : ℝ) :
    neighbourhoodWeight (A * r) a (A * b) = A ^ 6 * neighbourhoodWeight r a b := by
  unfold neighbourhoodWeight
  ring

/-- A rapid negative trace error can be paid against the polynomial weight
of the smaller neighbourhood, uniformly over all positive body scales.
The normalized second moment is bounded in the body momentum variable. -/
theorem rotationTrace_spectral_polynomial {c : Constants} (x : Realized c)
    {ι : ℝ → Type} [∀ K, Fintype (ι K)] (v : ∀ K, ι K → x.H.E)
    (hv : ∀ᶠ K in atTop, ∀ i, ‖v K i‖ = 1) (A : ℝ → ℝ) (hA : ∀ᶠ K in atTop, 0 < A K)
    {r a b : ℝ} (hr : 0 < r) (ha : 0 < a) (ha₁ : a ≤ 1) (hb : 0 < b) (hb₁ : b ≤ r / 4)
    (m n : ℕ)
    (hlarge : ∀ᶠ K in atTop, ∀ q ∈ motionNeighbourhood (a / K ^ m) (A K * (b / K ^ n)),
      1 / 2 ≤ rotationTrace x (v K) q)
    (hneg : ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ K in atTop,
      ∀ q, ‖q.2‖ < 2 * (A K * r) → -(C / K ^ p) ≤ rotationTrace x (v K) q) :
    ∀ᶠ K in atTop,
      let w := fun k => ‖𝓕 (fun z => (momentumBump (A K * r) z : ℂ)) k‖ ^ 2
      let law := singletMomentumLaw x (v K)
      let D := ∫ k, w k ∂law
      let N := ∫ k, (2 * Real.pi) ^ 2 * ‖k‖ ^ 2 * w k ∂law
      (A K) ^ 6 * (neighbourhoodWeight r a b / 4 / K ^ (9 * m + 3 * n)) ≤ D ∧
        (A K) ^ 2 * (N / D) ≤ 648 * r⁻¹ ^ 2 := by
  let p := 9 * m + 3 * n
  let W := neighbourhoodWeight r a b / 4
  let I := ∫ z, momentumWeight r z
  have hW : 0 < W := div_pos (neighbourhoodWeight_pos hr ha hb) (by norm_num)
  obtain ⟨C, hC, hcross⟩ := hneg (p + 1)
  filter_upwards [hv, hA, hlarge, hcross, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (C * I / W)] with K hunit hscale hnear hcross hK hlong
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hm : 1 ≤ K ^ m := one_le_pow₀ hK
  have hn : 1 ≤ K ^ n := one_le_pow₀ hK
  have hrot := div_pos ha (pow_pos hKpos m)
  have hrot₁ : a / K ^ m ≤ 1 := (div_le_iff₀ (pow_pos hKpos m)).2 (by simpa only [one_mul] using ha₁.trans hm)
  have htrans := mul_pos hscale (div_pos hb (pow_pos hKpos n))
  have htrans₁ : A K * (b / K ^ n) ≤ (A K * r) / 4 := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      ((div_le_self hb.le hn).trans hb₁) hscale.le
  have hwindow :
      neighbourhoodWeight (A K * r) (a / K ^ m) (A K * (b / K ^ n)) / 4 =
        (A K) ^ 6 * (W / K ^ p) := by
    rw [neighbourhoodWeight_scale, neighbourhoodWeight_inversePowers]
    simp only [W, p]
    ring
  have herror : (C / K ^ (p + 1)) * I ≤ W / K ^ p := by
    rw [show (C / K ^ (p + 1)) * I = (C * I / K) / K ^ p by
      rw [pow_succ]
      ring]
    apply div_le_div_of_nonneg_right _ (pow_nonneg hKpos.le p)
    exact (div_le_iff₀ hKpos).2 ((div_le_iff₀ hW).1 hlong |>.trans_eq (mul_comm K W))
  have hpaid : (C / K ^ (p + 1)) * (∫ z, momentumWeight (A K * r) z) ≤
      neighbourhoodWeight (A K * r) (a / K ^ m) (A K * (b / K ^ n)) / 4 := by
    rw [momentumWeight_integral_scale hr hscale, hwindow]
    change _ * ((A K) ^ 6 * I) ≤ (A K) ^ 6 * (W / K ^ p)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left herror (pow_nonneg hscale.le _)
  have h := rotationTrace_spectral_of_neighbourhood x (v K) hunit
    (mul_pos hscale hr) hrot hrot₁ htrans htrans₁
    (div_nonneg hC (pow_nonneg hKpos.le _)) hcross hnear hpaid
  refine ⟨?_, ?_⟩
  · simpa only [hwindow, W, p] using h.1
  · refine (mul_le_mul_of_nonneg_left h.2 (sq_nonneg (A K))).trans_eq ?_
    rw [mul_inv, mul_pow]
    calc
      (A K) ^ 2 * (2 * (324 * ((A K)⁻¹ ^ 2 * r⁻¹ ^ 2))) =
          ((A K) ^ 2 * (A K)⁻¹ ^ 2) * (648 * r⁻¹ ^ 2) := by ring
      _ = _ := by rw [← mul_pow, mul_inv_cancel₀ hscale.ne', one_pow, one_mul]

open scoped Matrix.Norms.Elementwise in
/-- A price growing as the degree ceiling times the one-particle rotation
and translation offsets gives explicit inverse-power neighbourhood radii.
The constants are independent of the physical body scale and menu size. -/
theorem rotationTrace_spectral_of_polynomial_offsets {c : Constants} (x : Realized c)
    {ι : ℝ → Type} [∀ K, Fintype (ι K)] (v : ∀ K, ι K → x.H.E)
    (hv : ∀ᶠ K in atTop, ∀ i, ‖v K i‖ = 1) (A : ℝ → ℝ) (hA : ∀ᶠ K in atTop, 0 < A K)
    {r R B : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (hB : 0 ≤ B) (d : ℕ)
    (hhalf : ∀ᶠ K in atTop, ∀ q : VacancySO3 × Space3,
      K ^ d * (R * K ^ 4 * ‖q.1.val - (1 : Matrix (Fin 3) (Fin 3) ℝ)‖ +
        B * K / A K * ‖q.2‖) ≤ 1 / 2 → 1 / 2 ≤ rotationTrace x (v K) q)
    (hneg : ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ K in atTop,
      ∀ q, ‖q.2‖ < 2 * (A K * r) → -(C / K ^ p) ≤ rotationTrace x (v K) q) :
    ∃ L > 0, ∀ᶠ K in atTop,
      let w := fun k => ‖𝓕 (fun z => (momentumBump r z : ℂ)) (A K • k)‖ ^ 2
      let law := singletMomentumLaw x (v K)
      let D := ∫ k, w k ∂law
      let N := ∫ k, (2 * Real.pi) ^ 2 * ‖A K • k‖ ^ 2 * w k ∂law
      L / K ^ (9 * (d + 4) + 3 * (d + 1)) ≤ D ∧
        N / D ≤ 648 * r⁻¹ ^ 2 := by
  let a : ℝ := 1 / (4 * (R + 1))
  let b : ℝ := min (r / 4) (1 / (4 * (B + 1)))
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₁ : a ≤ 1 := by
    dsimp [a]
    exact (div_le_one (by positivity)).2 (by linarith)
  have hb : 0 < b := by dsimp [b]; positivity
  have hb₁ : b ≤ r / 4 := min_le_left _ _
  have hRa : R * a ≤ 1 / 4 := by
    dsimp [a]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hBb : B * b ≤ 1 / 4 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hB).trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hlarge : ∀ᶠ K in atTop,
      ∀ q ∈ motionNeighbourhood (a / K ^ (d + 4)) (A K * (b / K ^ (d + 1))),
        1 / 2 ≤ rotationTrace x (v K) q := by
    filter_upwards [hA, hhalf, eventually_ge_atTop (1 : ℝ)] with K hscale hKhalf hK
    intro q hq
    have hKpos : 0 < K := zero_lt_one.trans_le hK
    have hg : ‖q.1.val - (1 : Matrix (Fin 3) (Fin 3) ℝ)‖ ≤ a / K ^ (d + 4) :=
      (show ‖q.1.val - (1 : Matrix (Fin 3) (Fin 3) ℝ)‖ < a / K ^ (d + 4) from hq.1).le
    have hz : ‖q.2‖ ≤ A K * (b / K ^ (d + 1)) := (mem_ball_zero_iff.mp hq.2).le
    apply hKhalf q
    calc
      _ ≤ K ^ d * (R * K ^ 4 * (a / K ^ (d + 4)) +
          B * K / A K * (A K * (b / K ^ (d + 1)))) := by
        exact mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hg (by positivity))
            (mul_le_mul_of_nonneg_left hz (by positivity))) (pow_nonneg hKpos.le _)
      _ = R * a + B * b := by
        rw [pow_add K d 4, pow_succ K d]
        field_simp [hscale.ne', hKpos.ne']
      _ ≤ 1 / 2 := by linarith
  refine ⟨neighbourhoodWeight r a b / 4,
    div_pos (neighbourhoodWeight_pos hr ha hb) (by norm_num), ?_⟩
  have hraw := rotationTrace_spectral_polynomial x v hv A hA hr ha ha₁ hb hb₁
    (d + 4) (d + 1) hlarge hneg
  filter_upwards [hraw, hA] with K h hscale
  let w := fun k => ‖𝓕 (fun z => (momentumBump r z : ℂ)) (A K • k)‖ ^ 2
  let wRaw := fun k => ‖𝓕 (fun z => (momentumBump (A K * r) z : ℂ)) k‖ ^ 2
  let ρ := singletMomentumLaw x (v K)
  let D := ∫ k, w k ∂ρ
  let N := ∫ k, (2 * Real.pi) ^ 2 * ‖k‖ ^ 2 * w k ∂ρ
  have hW (k : Space3) : wRaw k = (A K) ^ 6 * w k := by
    dsimp only [wRaw, w]
    rw [fourier_momentumBump_scale hscale, norm_smul, Real.norm_of_nonneg (pow_nonneg hscale.le _),
      mul_pow, ← pow_mul]
  have hD : (∫ k, wRaw k ∂ρ) = (A K) ^ 6 * D := by
    simp_rw [hW, integral_const_mul, D]
  have hN : (∫ k, (2 * Real.pi) ^ 2 * ‖k‖ ^ 2 * wRaw k ∂ρ) = (A K) ^ 6 * N := by
    simp_rw [hW]
    have hfactor (k : Space3) : (2 * Real.pi) ^ 2 * ‖k‖ ^ 2 * ((A K) ^ 6 * w k) =
        (A K) ^ 6 * ((2 * Real.pi) ^ 2 * ‖k‖ ^ 2 * w k) := by ring
    simp_rw [hfactor, integral_const_mul, N]
  have hbody : (∫ k, (2 * Real.pi) ^ 2 * ‖A K • k‖ ^ 2 * w k ∂ρ) = (A K) ^ 2 * N := by
    have hfactor (k : Space3) : (2 * Real.pi) ^ 2 * ‖A K • k‖ ^ 2 * w k =
        (A K) ^ 2 * ((2 * Real.pi) ^ 2 * ‖k‖ ^ 2 * w k) := by
      rw [norm_smul, Real.norm_of_nonneg hscale.le, mul_pow]
      ring
    simp_rw [hfactor, integral_const_mul, N]
  obtain ⟨hMass, hMoment⟩ := h
  change _ ≤ ∫ k, wRaw k ∂ρ at hMass
  change (A K) ^ 2 * ((∫ k, (2 * Real.pi) ^ 2 * ‖k‖ ^ 2 * wRaw k ∂ρ) /
    (∫ k, wRaw k ∂ρ)) ≤ _ at hMoment
  rw [hD] at hMass
  rw [hN, hD, mul_div_mul_left _ _ (pow_ne_zero _ hscale.ne')] at hMoment
  exact ⟨le_of_mul_le_mul_left hMass (pow_pos hscale _), by
    change (∫ k, (2 * Real.pi) ^ 2 * ‖A K • k‖ ^ 2 * w k ∂ρ) / D ≤ _
    rw [hbody, mul_div_assoc]
    exact hMoment⟩

end QG.Scalar.Binding.PressureFillingNeutralScale
