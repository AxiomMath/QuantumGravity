import QG.Scalar.Fields.Newton.Cubic.NewtonCubicLocal
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicShell

/-! Scalar estimates on the original active shell of the translated cubic. -/

noncomputable section

open Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering QG.Scalar.Dynamics.Radiation
open QG.Scalar.Integration.RegisteredSplitting (ramp profile profile_spec profile_edges)
open private newton_cubic_stage_price from QG.Scalar.Fields.Newton.Cubic.NewtonCubicLocal
open private idealColourPower_one_add idealColourPower_smul from
  QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourTranslatePolynomial
open private idealColourPower_norm_one idealColourPower_norm_two idealColourPolar_two from
  QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityPolar

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 4096

variable {N : ℕ} {c : Constants} {H : Hilbert}

private theorem colourPower_one_sub (S : Sectors H) {a b : Amp}
    (ha : Amplitude a) (hb : Amplitude b) :
    datedGapPower S 1 a - datedGapPower S 1 b = datedGapPower S 1 (a-b) := by
  have h := idealColourPower_one_add S (amplitude_sub ha hb) hb
  rw [sub_add_cancel] at h
  exact sub_eq_iff_eq_add.mpr h

private theorem colourPower_two_sub_norm (S : Sectors H) {a b : Amp}
    (ha : Amplitude a) (hb : Amplitude b) :
    ‖datedGapPower S 2 a - datedGapPower S 2 b‖ ≤
      (normAmp a + normAmp b) * normAmp (a-b) := by
  have hPlus : (a+b)+(a-b) = (2:ℂ) • a := by rw [two_smul]; abel
  have hMinus : (a+b)-(a-b) = (2:ℂ) • b := by rw [two_smul]; abel
  have hPolar := idealColourPolar_two S (amplitude_add ha hb) (amplitude_sub ha hb)
  rw [hPlus, hMinus, idealColourPower_smul S _ _ ha, idealColourPower_smul S _ _ hb,
    ← smul_sub] at hPolar
  have he := congrArg norm hPolar
  rw [norm_smul, norm_smul, norm_pow, show ‖(2:ℂ)‖ = 2 by norm_num] at he
  have hSum : normAmp (a+b) ≤ normAmp a + normAmp b := by
    rw [← ampLp_norm (amplitude_add ha hb), ampLp_add ha hb, ← ampLp_norm ha, ← ampLp_norm hb]
    exact norm_add_le _ _
  have hNorm := (idealColourPolar_norm S (amplitude_add ha hb) (amplitude_sub ha hb)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSum (by norm_num)) (Real.sqrt_nonneg _))
  norm_num at he
  linarith only [he, hNorm]

private theorem colourSymbol_sub_norm (S : Sectors H) {A : Op H} (hA : IsSelfAdjoint A)
    {a b : Amp} (ha : Amplitude a) (hb : Amplitude b) :
    |(idealColourSymbol S A a a).re - (idealColourSymbol S A b b).re| ≤
      2*‖A‖*(normAmp a + normAmp b)^2*normAmp (a-b) := by
  let p := datedGapPower S 2
  let q := datedGapPower S 1
  have hSwap (u v : H.E) : ⟪u, A v⟫_ℂ = conj ⟪v, A u⟫_ℂ := by
    rw [inner_conj_symm]
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA u v).symm
  have hReal (u : Amp) : (idealColourSymbol S A u u).re = 2 * (⟪p u, A (q u)⟫_ℂ).re := by
    change (⟪p u, A (q u)⟫_ℂ + ⟪q u, A (p u)⟫_ℂ).re = _
    rw [hSwap (q u), Complex.add_re, Complex.conj_re, two_mul]
  have hDifference : ⟪p a, A (q a)⟫_ℂ - ⟪p b, A (q b)⟫_ℂ =
      ⟪p a - p b, A (q a)⟫_ℂ + ⟪p b, A (q a - q b)⟫_ℂ := by
    rw [map_sub, inner_sub_left, inner_sub_right]
    abel
  have hInner (u v : H.E) : ‖⟪u,A v⟫_ℂ‖ ≤ ‖A‖*‖u‖*‖v‖ := by
    calc
      _ ≤ ‖u‖ * ‖A v‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖A‖*‖v‖) := mul_le_mul_of_nonneg_left (A.le_opNorm v) (norm_nonneg _)
      _ = _ := by ring
  have hOne : ‖q a - q b‖ = normAmp (a-b) := by
    change ‖datedGapPower S 1 a - datedGapPower S 1 b‖ = _
    rw [colourPower_one_sub S ha hb, idealColourPower_norm_one S (amplitude_sub ha hb)]
  have hTwo : ‖p a - p b‖ ≤ (normAmp a + normAmp b)*normAmp (a-b) :=
    colourPower_two_sub_norm S ha hb
  have hBn : ‖p b‖ ≤ (normAmp b)^2 := idealColourPower_norm_two S hb
  have hAn : ‖q a‖ = normAmp a := idealColourPower_norm_one S ha
  have ha₀ : 0 ≤ normAmp a := Real.sqrt_nonneg _
  have hb₀ : 0 ≤ normAmp b := Real.sqrt_nonneg _
  have hd₀ : 0 ≤ normAmp (a-b) := Real.sqrt_nonneg _
  rw [hReal a, hReal b, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    ← Complex.sub_re, hDifference]
  rw [show 2*‖A‖*(normAmp a + normAmp b)^2*normAmp (a-b) =
    2*(‖A‖*(normAmp a + normAmp b)^2*normAmp (a-b)) by ring]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ‖⟪p a - p b, A (q a)⟫_ℂ + ⟪p b, A (q a - q b)⟫_ℂ‖ :=
      Complex.abs_re_le_norm _
    _ ≤ ‖⟪p a - p b, A (q a)⟫_ℂ‖ + ‖⟪p b, A (q a - q b)⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖A‖ * ((normAmp a + normAmp b)*normAmp (a-b)) * normAmp a +
        ‖A‖ * (normAmp b)^2 * normAmp (a-b) := by
      refine add_le_add ((hInner _ _).trans ?_) ((hInner _ _).trans ?_)
      · rw [hAn]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTwo (norm_nonneg _)) ha₀
      · rw [hOne]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBn (norm_nonneg _)) hd₀
    _ = ‖A‖ * ((normAmp a + normAmp b)*normAmp a + (normAmp b)^2) * normAmp (a-b) := by ring
    _ ≤ ‖A‖ * (normAmp a + normAmp b)^2 * normAmp (a-b) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by nlinarith only [mul_nonneg ha₀ hb₀]) (norm_nonneg _)) hd₀

private theorem cubic_scalar_radius_price (w : SplittingWindows N c) {L : ℝ} (hL : 0 < L)
    {i : ℕ} {z : Bool} (hi : newtonProfileRegion w z L i) :
    let r := idealColourCutRadius w i
    let ℓ := wickVertexDyadicStageLength (w.J i)
    let P := L*(6*L/r)^(3/4:ℝ)
    ℓ^122/r * P^3 ≤ ((18:ℝ)^122*((6:ℝ)^(3/4:ℝ))^3) * (L/r)*L^2 := by
  intro r ℓ P
  let T := (6*L/r)^(3/4:ℝ)
  let U := (6:ℝ)^(3/4:ℝ)
  have hJ : 1 ≤ w.J i := (by norm_num : (1:ℝ) ≤ 3).trans (w.stage i).1
  have hRadius : L ≤ r := (le_mul_of_one_le_right hL.le (one_le_pow₀ hJ)).trans hi.2.1
  have hr := hL.trans_le hRadius
  have hx := div_pos hL hr
  have hx₁ := (div_le_one hr).mpr hRadius
  have hStage : (w.J i)^8 ≤ (r/L)^(1/4:ℝ) := by
    have h := Real.rpow_le_rpow (pow_nonneg (zero_le_one.trans hJ) 32)
      ((le_div_iff₀ hL).mpr (mul_comm L _ ▸ hi.2.1)) (by norm_num : (0:ℝ) ≤ 1/4)
    rwa [← Real.rpow_natCast_mul (zero_le_one.trans hJ),
      show (↑(32 : ℕ) : ℝ)*(1/4) = ↑(8 : ℕ) by norm_num, Real.rpow_natCast] at h
  have hPower : (r/L)^(1/4:ℝ)*T = U*(L/r)^(1/2:ℝ) := by
    dsimp only [T, U]
    rw [show r/L = (L/r)⁻¹ by rw [inv_div], Real.inv_rpow hx.le, ← Real.rpow_neg hx.le,
      show 6*L/r = 6*(L/r) by ring, Real.mul_rpow (by norm_num) hx.le,
      mul_left_comm, ← Real.rpow_add hx]
    norm_num
  have hT : T ≤ U := Real.rpow_le_rpow (by positivity)
    (by rw [show 6*L/r = 6*(L/r) by ring]; linarith only [hx₁]) (by norm_num)
  have hT₀ : 0 ≤ T := by dsimp only [T]; positivity
  have hHead : ℓ^122*T ≤ (18:ℝ)^122*U := calc
    _ ≤ ((18:ℝ)^122*(r/L)^(1/4:ℝ))*T := mul_le_mul_of_nonneg_right
      ((newton_cubic_stage_price hJ).trans (mul_le_mul_of_nonneg_left hStage (by positivity))) hT₀
    _ = ((18:ℝ)^122*U)*(L/r)^(1/2:ℝ) := by rw [mul_assoc, hPower, ← mul_assoc]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (Real.rpow_le_one hx.le hx₁ (by norm_num))
      (by dsimp only [U]; positivity)).trans_eq (mul_one _)
  have hTotal : (ℓ^122*T)*T^2 ≤ ((18:ℝ)^122*U)*U^2 :=
    mul_le_mul hHead (pow_le_pow_left₀ hT₀ hT 2) (sq_nonneg _) (by dsimp only [U]; positivity)
  calc
    _ = ((ℓ^122*T)*T^2)*(L/r)*L^2 := by
      change ℓ^122/r*(L*T)^3 = _
      ring
    _ ≤ (((18:ℝ)^122*U)*U^2)*(L/r)*L^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTotal hx.le) (sq_nonneg _)
    _ = _ := by change ((18:ℝ)^122*U*U^2)*(L/r)*L^2 = ((18:ℝ)^122*U^3)*(L/r)*L^2; ring

/-- Difference bound for the real scalar carried by the exact translated cubic. -/
theorem newton_cubic_scalar_sub (C : WickVertexCubeFamily N) (w : SplittingWindows N c) :
    ∃ K ≥ (0:ℝ), ∀ {L : ℝ} (_hL : 1 ≤ L) {i : ℕ} {z : Bool}, newtonProfileRegion w z L i →
      ∀ {f g : Amp}, Amplitude f → Amplitude g →
        Amplitude (weightAmp (labelWeight 0) f) → Amplitude (weightAmp (labelWeight 0) g) →
        let value (a : Amp) :=
          let X := dilate L (L • a)
          (idealColourSymbol completedSectors (newtonCubicBlock C w i) X X).re
        let price (a : Amp) := normAmp (weightAmp (labelWeight 0) a)
        |value f - value g| ≤
          K*(L/idealColourCutRadius w i)*L^2*(price f + price g)^2*price (f-g) := by
  obtain ⟨B, hB, hPrice⟩ := idealColourContact_physical_norm C (ramp c)
    (profile_spec c).1 (profile_edges c).1 (profile_edges c).2 w completedSectors
  obtain ⟨_, _, bands⟩ := newton_cubic_bands C w
  let M := (18:ℝ)^122*((6:ℝ)^(3/4:ℝ))^3
  refine ⟨2*B*M, by dsimp only [M]; positivity, ?_⟩
  intro L hL i z hi f g hf hg hfW hgW value price
  have hL₀ := zero_lt_one.trans_le hL
  let r := idealColourCutRadius w i
  let ℓ := wickVertexDyadicStageLength (w.J i)
  let P := L*(6*L/r)^(3/4:ℝ)
  let A := newtonCubicBlock C w i
  let X (a : Amp) := dilate L (L • a)
  let Z (a : Amp) := idealColourLocalCenter w i (X a)
  have hZ {a : Amp} (ha : Amplitude a) : Amplitude (Z a) :=
    (idealColourLocalCenter_amplitude w i (dilate_valid hL₀ (line_valid ha L))).1
  have hLocal {a : Amp} (ha : Amplitude a) : value a = (idealColourSymbol completedSectors A (Z a) (Z a)).re :=
    congrArg Complex.re (idealColourLocal_symbols C (ramp c) (profile c) (profile_edges c).1
      (profile_edges c).2 w completedSectors i (newtonCubicContact C w i)
      (newton_cubic_contacts C w i) (dilate_valid hL₀ (line_valid ha L)) zero_amplitude zero_amplitude).1.symm
  have hSub : Z (f-g) = Z f - Z g := by
    have hX : X (f-g) = X f - X g := by
      show dilate L (L • (f-g)) = _
      rw [smul_sub]
      funext k j
      simp only [X, dilate, Pi.sub_apply, mul_sub]
    change idealColourLocalCenter w i (X (f-g)) = _
    rw [hX]
    funext k
    by_cases hk : k ∈ idealColourLocalRegion w i <;> simp [Z, idealColourLocalCenter, hk]
  have hW : Amplitude (weightAmp (labelWeight 0) (f-g)) := by
    rw [weightAmp_sub]
    exact amplitude_sub hfW hgW
  have hF : normAmp (Z f) ≤ P*price f := newton_cubic_local_center w i hL₀ hf hfW
  have hG : normAmp (Z g) ≤ P*price g := newton_cubic_local_center w i hL₀ hg hgW
  have hD : normAmp (Z f-Z g) ≤ P*price (f-g) := hSub ▸ newton_cubic_local_center w i hL₀
    (amplitude_sub hf hg) hW
  have hSum := (add_le_add hF hG).trans_eq (mul_add P (price f) (price g)).symm
  have hDn : 0 ≤ price (f-g) := Real.sqrt_nonneg _
  have hOp : ‖A‖ ≤ B*ℓ^122/r :=
    hPrice i (newtonCubicContact C w i) (newton_cubic_contacts C w i)
  have hOp₀ : 0 ≤ B*ℓ^122/r := (norm_nonneg _).trans hOp
  have hRadius : ℓ^122/r*P^3 ≤ M*(L/r)*L^2 := cubic_scalar_radius_price w hL₀ hi
  have hSquare := pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hSum 2
  rw [hLocal hf, hLocal hg]
  calc
    _ ≤ 2*‖A‖*(normAmp (Z f) + normAmp (Z g))^2*normAmp (Z f-Z g) :=
      colourSymbol_sub_norm completedSectors (bands i).2.1 (hZ hf) (hZ hg)
    _ ≤ (2*(B*ℓ^122/r))*(P*(price f + price g))^2*(P*price (f-g)) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hOp (by norm_num)) hSquare
        (sq_nonneg _) (mul_nonneg (by norm_num) hOp₀)) hD (Real.sqrt_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) hOp₀) (sq_nonneg _))
    _ = (2*B)*(ℓ^122/r*P^3)*(price f + price g)^2*price (f-g) := by ring
    _ ≤ (2*B)*(M*(L/r)*L^2)*(price f + price g)^2*price (f-g) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hRadius (by positivity)) (sq_nonneg _)) hDn
    _ = _ := by change _ = (2*B*M)*(L/r)*L^2*(price f + price g)^2*price (f-g); ring

/-- Absolute bound for the real scalar before dividing the translated generator by the scale squared. -/
theorem newton_cubic_scalar (C : WickVertexCubeFamily N) (w : SplittingWindows N c) :
    ∃ K ≥ (0:ℝ), ∀ {L : ℝ} (_hL : 1 ≤ L) {i : ℕ} {z : Bool}, newtonProfileRegion w z L i →
      ∀ {f : Amp}, Amplitude f → Amplitude (weightAmp (labelWeight 0) f) →
        let X := dilate L (L • f)
        let value := (idealColourSymbol completedSectors (newtonCubicBlock C w i) X X).re
        |value| ≤ K*(L/idealColourCutRadius w i)*L^2*(normAmp (weightAmp (labelWeight 0) f))^3 := by
  obtain ⟨K, hK, hSub⟩ := newton_cubic_scalar_sub C w
  refine ⟨K, hK, ?_⟩
  intro L hL i z hi f hf hfW X value
  have h0 : weightAmp (labelWeight 0) (0:Amp) = 0 := by ext k j; simp [weightAmp]
  have hd : dilate L (L • (0:Amp)) = 0 := by ext k j; simp [dilate]
  have hp : datedGapPower completedSectors 1 (0:Amp) = 0 :=
    norm_eq_zero.mp ((idealColourPower_norm_one completedSectors zero_amplitude).trans normAmp_zero)
  have hZero : (idealColourSymbol completedSectors (newtonCubicBlock C w i) 0 0).re = 0 := by
    rw [idealColourSymbol, hp, map_zero, inner_zero_right, inner_zero_left, add_zero, Complex.zero_re]
  have h := hSub hL hi hf (g := 0) zero_amplitude hfW (by rw [h0]; exact zero_amplitude)
  dsimp only at h
  rw [hd, hZero, sub_zero, h0, normAmp_zero, add_zero, sub_zero] at h
  simpa only [pow_succ, mul_assoc] using h

end QG.Scalar.Fields
