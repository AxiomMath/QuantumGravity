import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadLineControl

/-! Normalized scalar and Stone coefficients of the extreme shells. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral
open private stone_graph_unique from QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadUnique

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ (movingEnergyCore Jc)

private theorem broad_extreme_coefficient_bounds (C : WickVertexCubeFamily N) (w : SplittingWindows N c) :
    ∃ Kₛ Kᵥ : ℝ, ∀ {l : ℝ} (hl : 1 ≤ l) (i : ℕ), l^32 ≤ idealColourCutRadius w i →
      ∀ {f : Amp} (hf : Amplitude f),
      let s := idealColourCutRadius w i
      let u := wickVertexDyadicStageLength (w.J i)
      let d := normAmp (idealColourLocalCenter w i (dilate l (l • f)))
      d ≤ l^2/Real.sqrt s →
      let g := newtonCubicVelocity C w i hl hf
      l*|newtonCubicScalar C w i l f| ≤ Kₛ*u^122 ∧
        ∀ m, l*normAmp (weightAmp (labelWeight m) g) ≤ (Kᵥ*(26*7^m))*u^123 := by
  obtain ⟨Kₛ,hKₛ,hScalar⟩ := broad_scalar_local C w
  obtain ⟨Kᵥ,hKᵥ,hVelocity⟩ := broad_velocity_weight C w
  refine ⟨Kₛ,Kᵥ,?_⟩
  intro l hl i hi f hf s u d hd g
  have hl₀ := zero_lt_one.trans_le hl
  have hs := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hu : 1 ≤ u := (idealColourCut_stage w i).1
  have hu₀ := zero_le_one.trans hu
  have hd₀ : 0 ≤ d := Real.sqrt_nonneg _
  have hSelf : l ≤ l^32 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hl (by decide : 1 ≤ 32))
  have hls : l ≤ s := hSelf.trans hi
  have hRatio : l/s ≤ 1 := (div_le_one hs).mpr hls
  have hRoot : l^3 ≤ Real.sqrt s := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hl (by decide : 3*2 ≤ 32)).trans hi
  have hSmall : d ≤ l⁻¹ := hd.trans <| (div_le_iff₀ (Real.sqrt_pos.mpr hs)).mpr <| calc
    l^2 = l⁻¹*l^3 := by rw [show (3:ℕ) = 1+2 by decide, pow_add, pow_one,
      ← mul_assoc, inv_mul_cancel₀ hl₀.ne', one_mul]
    _ ≤ l⁻¹*Real.sqrt s := mul_le_mul_of_nonneg_left hRoot (inv_nonneg.mpr hl₀.le)
  have hd₁ : d ≤ 1 := hSmall.trans (inv_le_one_of_one_le₀ hl)
  have hCut : 1+6*l/s ≤ 7 := by rw [mul_div_assoc]; linarith only [hRatio]
  have hFactor : 2+24*u*(s/l) ≤ 26*u*(s/l) := by
    have hProduct := one_le_mul_of_one_le_of_one_le hu ((one_le_div hl₀).mpr hls)
    calc
      _ = 2+24*(u*(s/l)) := by ring
      _ ≤ 26*(u*(s/l)) := by linarith only [hProduct]
      _ = _ := by ring
  constructor
  · have hPower : (l/s)*d^3 ≤ 1 := by
      simpa only [one_mul] using
        mul_le_mul hRatio (pow_le_one₀ hd₀ hd₁ : d^3 ≤ 1) (pow_nonneg hd₀ _) zero_le_one
    calc
      _ ≤ l*(Kₛ*u^122/s*d^3) := mul_le_mul_of_nonneg_left (hScalar hl i hf) hl₀.le
      _ = (Kₛ*u^122)*((l/s)*d^3) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hPower
  · intro m
    calc
      _ ≤ l*(((1+6*l/s)^m*(2+24*u*(s/l)))*(Kᵥ*u^122/s*d^2)) :=
        mul_le_mul_of_nonneg_left (hVelocity hl i m hf).2.2 hl₀.le
      _ ≤ l*(((7:ℝ)^m*(26*u*(s/l)))*(Kᵥ*u^122/s*d^2)) := by
        apply mul_le_mul_of_nonneg_left _ hl₀.le
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hCut _) hFactor
          (by positivity) (by positivity)
      _ = (Kᵥ*(26*7^m))*(u^122*u)*d^2*((l*(s/l))/s) := by ring
      _ = (Kᵥ*(26*7^m))*u^123*d^2 := by
        rw [mul_div_cancel₀ _ hl₀.ne', div_self hs.ne', mul_one, ← pow_succ u 122]
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ hd₀ hd₁)

/-- The extreme-shell scalar and Stone line retain subpower prices after rescaling. -/
theorem broad_extreme_line (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    {L : ℕ → ℝ} {y : ℕ → Amp} {i : ℕ → ℕ} (hL : Tendsto L atTop atTop)
    (hi : ∀ᶠ n in atTop, L n^32 ≤ idealColourCutRadius w (i n))
    (hℓ : subpower atTop L (fun n => wickVertexDyadicStageLength (w.J (i n))) 0)
    (hd : ∀ᶠ n in atTop, normAmp (idealColourLocalCenter w (i n) (dilate (L n) (L n • toAmp c (y n)))) ≤
      (L n)^2/Real.sqrt (idealColourCutRadius w (i n))) {R : ℕ → EndJ}
    (h : ∀ᶠ n in atTop, ∃ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))),
      BroadLine c (newtonCubicVelocity C w (i n) hl hf) (R n)) :
    subpower atTop L (fun n => L n * newtonCubicScalar C w (i n) (L n) (toAmp c (y n))) 0 ∧
      BroadControlled Jc L (fun n => ((L n:ℂ)^2) • newtonCubicLine c (L n) (R n)) := by
  obtain ⟨Kₛ,Kᵥ,hPrice⟩ := broad_extreme_coefficient_bounds C w
  constructor
  · intro ε hε
    filter_upwards [h, hi, hd, broad_subpower_price hL hℓ Kₛ 122 ε hε] with n hn hIn hDn hB
    obtain ⟨hl,hf,_⟩ := hn
    have hl₀ := zero_lt_one.trans_le hl
    rw [abs_mul, abs_of_pos hl₀]
    exact (hPrice hl (i n) hIn hf hDn).1.trans ((le_abs_self _).trans hB)
  · obtain ⟨K,hK,hLift⟩ := newton_joint_stone completedSectors c
    apply BroadControlled.of_bounds hL
    intro m
    let B := (c.hbar*K m)*(Kᵥ*(26*7^(m+1)))
    refine ⟨m+1,fun n => B*(wickVertexDyadicStageLength (w.J (i n)))^123,
      broad_subpower_price hL hℓ B 123,?_⟩
    filter_upwards [h, hi, hd] with n hn hIn hDn
    obtain ⟨hl,hf,hLine⟩ := hn
    let g := newtonCubicVelocity C w (i n) hl hf
    have hl₀ := zero_lt_one.trans_le hl
    obtain ⟨X,T,hX,hGraph,hBound⟩ := hLift hLine.amplitude hLine.weighted
    obtain ⟨Y,hY,hR⟩ := hLine.action
    have hEq : R n = T := LinearMap.ext fun v => Subtype.ext (stone_graph_unique hY hX (hR v) (hGraph v))
    rw [hEq,newtonCubicLine]
    apply movingCoreBound_mono _ (movingCoreBound_smul _ (movingCoreBound_smul _ (hBound m)))
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hl₀.le,
      Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos c.quantum, abs_of_pos hl₀]
    calc
      _ = (L n*(c.hbar/L n))*K m*(L n*normAmp (weightAmp (labelWeight (m+1)) g)) := by ring
      _ = (c.hbar*K m)*(L n*normAmp (weightAmp (labelWeight (m+1)) g)) := by
        rw [mul_div_cancel₀ _ hl₀.ne']
      _ ≤ _ := (mul_le_mul_of_nonneg_left ((hPrice hl (i n) hIn hf hDn).2 (m+1))
        (mul_nonneg c.quantum.le (hK m))).trans_eq (mul_assoc _ _ _).symm

end QG.Scalar.Dynamics.Radiation
