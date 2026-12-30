import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadPrices
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadRestriction
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadBandDecay
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadScalar
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadVelocity

/-! Scalar and Stone coefficients of a retained cubic shell. -/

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

private theorem broad_line_coefficient_bounds (C : WickVertexCubeFamily N) (w : SplittingWindows N c) :
    ∃ Kₛ Kᵥ : ℝ, ∀ (p : ℕ) {l A : ℝ} {y : Amp} (hl : 1 ≤ l), BroadShellBounds w l y p A →
      ∀ (i : ℕ), idealColourCutRadius w i ≤ l^32 → ∀ hf : Amplitude (toAmp c y),
      let f := toAmp c y
      let g := newtonCubicVelocity C w i hl hf
      |newtonCubicScalar C w i l f/l^2| ≤ Kₛ*A^125 ∧
        normAmp (weightAmp (labelWeight (p+1)) g)/l ≤ (Kᵥ*(26*7^(p+1)))*A^125 := by
  obtain ⟨Kₛ,hKₛ,hScalar⟩ := broad_scalar_local C w
  obtain ⟨Kᵥ,hKᵥ,hVelocity⟩ := broad_velocity_weight C w
  refine ⟨Kₛ,Kᵥ,?_⟩
  intro p l A y hl hA i hi hf f g
  let s := idealColourCutRadius w i
  let u := wickVertexDyadicStageLength (w.J i)
  let d := normAmp (idealColourLocalCenter w i (dilate l (l • f)))
  let σ := min (l/s) (s/l)
  let B := ((1+6*l/s)^(p+1)*(2+24*u*(s/l)))*(1/s*d^2)/l
  let D := (1/s*d^3)/l^2
  have hl₀ := zero_lt_one.trans_le hl
  have hs := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hu : 1 ≤ u := (idealColourCut_stage w i).1
  have hOne := hA.one
  have hA₀ := zero_le_one.trans hOne
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  obtain ⟨_,huA,hCut,hLow⟩ := hA.shell i hi
  have hBase : 1 ≤ 1+6*l/s := le_add_of_nonneg_right (by positivity)
  have hCutP : (1+6*l/s)^(p+3)*d ≤ l*A :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hBase (by omega : p+3 ≤ p+p+1+3)) hd).trans hCut
  obtain ⟨_,hBand,hCube⟩ := broad_band_decay p hl₀ hs hu hd hOne hCutP hLow
  have hσ : 0 ≤ σ := le_min (by positivity) (by positivity)
  have hσ₁ : σ ≤ 1 := by
    rcases le_total l s with hls | hsl
    · exact (min_le_left _ _).trans ((div_le_one hs).mpr hls)
    · exact (min_le_right _ _).trans ((div_le_one hl₀).mpr hsl)
  have hPow : u^122 ≤ A^122 := pow_le_pow_left₀ (zero_le_one.trans hu) huA _
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hPriceB : B ≤ (26*7^(p+1))*A^3 := calc
    _ ≤ 26*7^(p+1)*u*A^2*σ := hBand
    _ ≤ 26*7^(p+1)*A*A^2*σ := by gcongr
    _ ≤ 26*7^(p+1)*A*A^2 := mul_le_of_le_one_right (by positivity) hσ₁
    _ = _ := by ring
  have hPriceD : D ≤ A^3 := hCube.trans (mul_le_of_le_one_right (by positivity) hσ₁)
  constructor
  · rw [abs_div,abs_of_nonneg (sq_nonneg l)]
    calc
      _ ≤ (Kₛ*u^122/s*d^3)/l^2 := div_le_div_of_nonneg_right (hScalar hl i hf) (sq_nonneg _)
      _ = (Kₛ*u^122)*D := by dsimp only [D]; ring
      _ ≤ (Kₛ*A^122)*A^3 := mul_le_mul (mul_le_mul_of_nonneg_left hPow hKₛ) hPriceD hD (by positivity)
      _ = _ := by rw [show (125:ℕ) = 122+3 by decide, pow_add, mul_assoc]
  · calc
      _ ≤ ((1+6*l/s)^(p+1)*(2+24*u*(s/l)))*(Kᵥ*u^122/s*d^2)/l :=
        div_le_div_of_nonneg_right (hVelocity hl i (p+1) hf).2.2 hl₀.le
      _ = (Kᵥ*u^122)*B := by dsimp only [B]; ring
      _ ≤ (Kᵥ*A^122)*((26*7^(p+1))*A^3) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hPow hKᵥ) hPriceB hB (by positivity)
      _ = _ := by rw [show (125:ℕ) = 122+3 by decide, pow_add]; ring

/-- The scalar normalized by the square of the dilation is subpower. -/
theorem broad_scalar_control (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    {L : ℕ → ℝ} {y : ℕ → Amp} {i : ℕ → ℕ} (hL : Tendsto L atTop atTop)
    (hp : BroadPrices w L y) (hi : ∀ᶠ n in atTop, idealColourCutRadius w (i n) ≤ L n^32)
    (hf : ∀ᶠ n in atTop, Amplitude (toAmp c (y n))) :
    subpower atTop L (fun n => newtonCubicScalar C w (i n) (L n) (toAmp c (y n))/(L n)^2) 0 := by
  obtain ⟨Kₛ,_,hPrice⟩ := broad_line_coefficient_bounds C w
  obtain ⟨A,hA,hBounds⟩ := hp 0
  intro ε hε
  filter_upwards [hBounds, hi, hf, hL.eventually_ge_atTop (1:ℝ), broad_subpower_price hL hA Kₛ 125 ε hε]
    with n hn hIn hFn hl hB
  exact (hPrice 0 hl hn (i n) hIn hFn).1.trans ((le_abs_self _).trans hB)

/-- The normalized Stone line preserves joint columns under the same shell prices. -/
theorem broad_line_control (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    {L : ℕ → ℝ} {y : ℕ → Amp} {i : ℕ → ℕ} (hL : Tendsto L atTop atTop)
    (hp : BroadPrices w L y) (hi : ∀ᶠ n in atTop, idealColourCutRadius w (i n) ≤ L n^32)
    {R : ℕ → EndJ}
    (h : ∀ᶠ n in atTop, ∃ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))),
      BroadLine c (newtonCubicVelocity C w (i n) hl hf) (R n)) :
    subpower atTop L (fun n => newtonCubicScalar C w (i n) (L n) (toAmp c (y n))/(L n)^2) 0 ∧
      BroadControlled Jc L (fun n => newtonCubicLine c (L n) (R n)) := by
  refine ⟨broad_scalar_control C w hL hp hi (h.mono fun _ hn => hn.choose_spec.choose), ?_⟩
  obtain ⟨_,Kᵥ,hPrice⟩ := broad_line_coefficient_bounds C w
  obtain ⟨K,hK,hLift⟩ := newton_joint_stone completedSectors c
  apply BroadControlled.of_bounds hL
  intro m
  obtain ⟨A,hA,hBounds⟩ := hp m
  let B := (c.hbar*K m)*(Kᵥ*(26*7^(m+1)))
  refine ⟨m+1,fun n => B*(A n)^125,broad_subpower_price hL hA B 125,?_⟩
  filter_upwards [h, hBounds, hi] with n hn hAn hIn
  obtain ⟨hl,hf,hLine⟩ := hn
  let g := newtonCubicVelocity C w (i n) hl hf
  have hl₀ := zero_lt_one.trans_le hl
  obtain ⟨X,T,hX,hGraph,hBound⟩ := hLift hLine.amplitude hLine.weighted
  obtain ⟨Y,hY,hR⟩ := hLine.action
  have hEq : R n = T := LinearMap.ext fun v => Subtype.ext (stone_graph_unique hY hX (hR v) (hGraph v))
  rw [hEq,newtonCubicLine]
  apply movingCoreBound_mono _ (movingCoreBound_smul _ (hBound m))
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos c.quantum, abs_of_pos hl₀]
  calc
    _ = (c.hbar*K m)*(normAmp (weightAmp (labelWeight (m+1)) g)/L n) := by ring
    _ ≤ B*(A n)^125 := by
      exact (mul_le_mul_of_nonneg_left (hPrice m hl hAn (i n) hIn hf).2
        (mul_nonneg c.quantum.le (hK m))).trans_eq (mul_assoc _ _ _).symm

end QG.Scalar.Dynamics.Radiation
