import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadShellFamily
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadPrices
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadPower
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadPairCap

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

variable {N : ℕ} {c : Constants}

/-- The quadratic kernel has a three-order joint graph bound with the
geometric cap factors and the unmodified shell cost. -/
theorem broad_pair_cost (C : WickVertexCubeFamily N) (w : SplittingWindows N c) (p : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {L : ℝ} (hL : 1 ≤ L) {y : Amp} (_hy : SmoothEnergy y)
      (hf : Amplitude (toAmp c y)) (i : ℕ),
      let r := idealColourCutRadius w i
      let J := completedSectors.jointEnergy c.hbar 1
      ∀ Q : Module.End ℂ (movingEnergyCore J), BroadKernel C w i hL hf Q →
        movingCoreBound Q p (p + 3)
          (K * (1 + L / r) ^ p * (pulseShellCost w i (dilate L (L • toAmp c y)) * (1 + r / L))) := by
  obtain ⟨K₀, hK₀, hPairCap⟩ := broad_pair_cap C w
  obtain ⟨M, hM, hComoving⟩ := broad_comoving c 1
  have hK₀₀ := zero_le_one.trans hK₀
  let K := M p * K₀ ^ (p + 1)
  have hK : 0 ≤ K := mul_nonneg (hM p) (pow_nonneg hK₀₀ _)
  refine ⟨K, hK, ?_⟩
  intro L hL y hy hf i r J Q hQ
  let S := completedSectors
  let E := S.jointEnergy (L * c.hbar) 1
  let D := (idealColourEnergyPower S c).domain
  let T := newtonCubicQuadratic C w i hL hf
  let d := K₀ * (1 + L / r)
  let cost := pulseShellCost w i (dilate L (L • toAmp c y))
  let price := K₀ * cost * (1 + r / L)
  have hL₀ := zero_lt_one.trans_le hL
  have hr := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hScale : 1 ≤ 1 + L / r := le_add_of_nonneg_right (div_nonneg hL₀.le hr.le)
  have hd : 1 ≤ d := hK₀.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hScale hK₀₀)
  have hCost : 0 ≤ cost := pulseShellCost_nonnegative w i (dilate L (L • toAmp c y))
  have hPrice : 0 ≤ price := by dsimp only [price]; positivity
  obtain ⟨hSym, hCap⟩ := hPairCap hL i hf (broad_cubic_soft c hL hy hf)
  have hCap' (t : ℝ) (ht : 0 ≤ t) (v : D) (hv : E.P (Iic t) v.val = v.val) :
      E.P (Iic (d * (1 + t))) (T v) = T v ∧ ‖T v‖ ≤ price * (1 + t) ^ 1 * ‖v.val‖ := by
    obtain ⟨hSupport, hNorm⟩ := hCap t ht v hv
    have hWidth : t + d ≤ d * (1 + t) := by
      have h := mul_le_mul_of_nonneg_right hd ht
      linarith only [h]
    refine ⟨?_, hNorm⟩
    calc
      _ = E.P (Iic (d * (1 + t))) (E.P (Iic (t + d)) (T v)) := congrArg _ hSupport.symm
      _ = T v := (DFunLike.congr_fun (wickVertexDyadic_windowAbsorb E hWidth).1 _).trans hSupport
  obtain ⟨Q', hQ', hBound⟩ := hComoving d hd hL T hPrice hSym hCap'
  have hSame : Q = Q' := LinearMap.ext fun v => Subtype.ext ((hQ v).trans (hQ' v).symm)
  rw [hSame]
  refine movingCoreBound_mono ?_ (hBound p)
  exact le_of_eq (by
    dsimp only [d, price, K]
    rw [mul_pow, pow_succ K₀]
    ring)

/-- The retained quadratic kernel has a three-order joint graph bound,
with the same square-root shell decay as its cap cost. -/
theorem broad_pair_bounds (C : WickVertexCubeFamily N) (w : SplittingWindows N c) (p : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {L : ℝ} (hL : 1 ≤ L) {y : Amp} (_hy : SmoothEnergy y)
      (hf : Amplitude (toAmp c y)) {B : ℝ}, BroadShellBounds w L y p B →
      ∀ i : ℕ, idealColourCutRadius w i ≤ L ^ 32 →
      let r := idealColourCutRadius w i
      let J := completedSectors.jointEnergy c.hbar 1
      ∀ Q : Module.End ℂ (movingEnergyCore J), BroadKernel C w i hL hf Q →
        movingCoreBound Q p (p + 3) (K * B ^ 123 * Real.sqrt (min (L / r) (r / L))) := by
  obtain ⟨K, hK, hCost⟩ := broad_pair_cost C w p
  refine ⟨K * 2 ^ (p + 1), by positivity, ?_⟩
  intro L hL y hy hf B hBounds i hi r J Q hQ
  apply movingCoreBound_mono _ (hCost hL hy hf i Q hQ)
  have hCover := broad_pair_cover w hL p hBounds i hi
  calc
    _ = K * ((1 + L / r) ^ p * (pulseShellCost w i (dilate L (L • toAmp c y)) * (1 + r / L))) := by
      ring
    _ ≤ K * (2 ^ (p + 1) * B ^ 123 * Real.sqrt (min (L / r) (r / L))) :=
      mul_le_mul_of_nonneg_left hCover hK
    _ = _ := by ring

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ (movingEnergyCore Jc)

/-- The dilation times the quadratic kernel on an extreme-radius shell
preserves joint columns when the local centre decays with the radius. -/
theorem broad_extreme_pair (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    {L : ℕ → ℝ} {y : ℕ → Amp} {i : ℕ → ℕ} (hL : Tendsto L atTop atTop)
    (hi : ∀ᶠ n in atTop, L n ^ 32 ≤ idealColourCutRadius w (i n))
    (hℓ : subpower atTop L (fun n => wickVertexDyadicStageLength (w.J (i n))) 0)
    (hd : ∀ᶠ n in atTop,
      normAmp (idealColourLocalCenter w (i n) (dilate (L n) (L n • toAmp c (y n)))) ≤
        L n ^ 2 / Real.sqrt (idealColourCutRadius w (i n)))
    {Q : ℕ → EndJ}
    (h : ∀ᶠ n in atTop, SmoothEnergy (y n) ∧
      ∃ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))), BroadKernel C w (i n) hl hf (Q n)) :
    BroadControlled Jc L (fun n => (L n : ℂ) • Q n) := by
  apply BroadControlled.of_bounds hL
  intro p
  obtain ⟨K, hK, hPair⟩ := broad_pair_cost C w p
  let D := 2 * (K * 2 ^ p)
  refine ⟨p + 3, fun n => D * wickVertexDyadicStageLength (w.J (i n)) ^ 122,
    broad_subpower_price hL hℓ D 122, ?_⟩
  filter_upwards [h, hi, hd] with n hn hin hdn
  obtain ⟨hy, hl, hf, hQ⟩ := hn
  let l := L n
  let r := idealColourCutRadius w (i n)
  let ℓ := wickVertexDyadicStageLength (w.J (i n))
  let d := normAmp (idealColourLocalCenter w (i n) (dilate l (l • toAmp c (y n))))
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hr : 0 < r := zero_lt_one.trans_le (idealColourCut_radius_one w (i n))
  have hℓ₀ : 0 ≤ ℓ := zero_le_one.trans (idealColourCut_stage w (i n)).1
  have hd₀ : 0 ≤ d := Real.sqrt_nonneg _
  have hlr : l ≤ r := calc
    l = l ^ (1 : ℕ) := (pow_one _).symm
    _ ≤ l ^ 32 := pow_le_pow_right₀ hl (by decide)
    _ ≤ r := hin
  have hd₁ : d ≤ 1 := by
    refine hdn.trans ((div_le_one (Real.sqrt_pos.2 hr)).2 ?_)
    calc
      l ^ 2 = Real.sqrt (l ^ 4) := by
        rw [show l ^ 4 = (l ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      _ ≤ Real.sqrt r := Real.sqrt_le_sqrt ((pow_le_pow_right₀ hl (by decide : 4 ≤ 32)).trans hin)
  have hTransfer : (1 + l / r) ^ p ≤ 2 ^ p := pow_le_pow_left₀ (by positivity)
    (by linarith [(div_le_one hr).2 hlr]) _
  have hScale : l * (1 + r / l) ≤ 2 * r := by
    rw [mul_add, mul_one, ← mul_div_assoc, mul_div_cancel_left₀ _ hl₀.ne']
    linarith
  have hScale₀ : 0 ≤ l * (1 + r / l) :=
    mul_nonneg hl₀.le (add_nonneg zero_le_one (div_nonneg hr.le hl₀.le))
  have hCost₀ : 0 ≤ ℓ ^ 122 * r⁻¹ := mul_nonneg (pow_nonneg hℓ₀ _) (inv_nonneg.mpr hr.le)
  have hCost : ℓ ^ 122 * r⁻¹ * d ≤ ℓ ^ 122 * r⁻¹ := mul_le_of_le_one_right hCost₀ hd₁
  have hTwo : 0 ≤ (2 : ℝ) ^ p := by positivity
  apply movingCoreBound_mono _ (movingCoreBound_smul _ (hPair hl hy hf (i n) (Q n) hQ))
  rw [Complex.norm_real, Real.norm_of_nonneg hl₀.le]
  change l * (K * (1 + l / r) ^ p * ((ℓ ^ 122 * r⁻¹ * d) * (1 + r / l))) ≤ D * ℓ ^ 122
  calc
    _ = K * ((1 + l / r) ^ p * (ℓ ^ 122 * r⁻¹ * d) * (l * (1 + r / l))) := by ring
    _ ≤ K * (2 ^ p * (ℓ ^ 122 * r⁻¹) * (2 * r)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul hTransfer hCost (mul_nonneg hCost₀ hd₀) hTwo)
        hScale hScale₀ (mul_nonneg hTwo hCost₀)) hK
    _ = D * ℓ ^ 122 * (r⁻¹ * r) := by dsimp only [D]; ring
    _ = D * ℓ ^ 122 := by rw [inv_mul_cancel₀ hr.ne', mul_one]

end QG.Scalar.Dynamics.Radiation
