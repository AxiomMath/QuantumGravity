import QG.Scalar.Scattering.Clustering.FastShiftTaylor

/-! Second-order Taylor expansion of the physical gated shift. -/

noncomputable section
open Set QG.Scalar.Fields

namespace QG.Scalar.Scattering
open ScalarModel

open private lowerClock_free_boundedEnergy from QG.Scalar.Scattering.LowerClock.LowerClockTotalEnds
open private skewExponential_deriv_zero from QG.Scalar.Scattering.Shifts.HardShiftGatedFlow
open private rareReturn_flow_derivative_at from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpliceFlow

/-- The quadratic expansion of the free-conjugated unit shift has a
cubic remainder on the energy sublevel `b^5`, uniformly in the free date. -/
theorem datedShift_second {c : Constants} (x : Realized c) {B : ℝ} (hB : 0 < B)
    (hb : B ≤ c.mass/2) :
    ∃ C ≥ (0:ℝ), ∀ {b : ℝ}, 0 < b → 8*b^5 ≤ c.mass →
      ∀ {u : x.H.E}, boundedEnergy x (b^5) u → ∀ t : ℝ,
      let J := delayFreeConjugate x (hardShiftGatedSkew hB hb) t
      let W := delayFreeConjugate x (unitaryOp ((hardShiftGatedFlow hB hb).run 1)) t
      ‖W u - u - J u - (1/2 : ℂ) • J (J u)‖ ≤ C * b^12 * ‖u‖ := by
  obtain ⟨K, hK, hGen⟩ :=
    rareReturn_hardShift_gated_uniform c (ρ := 1/5) (by norm_num) (by norm_num)
  obtain ⟨L, hL, hFlow⟩ := rareReturn_hardShift_flow_uniform (x := x) hB hb le_rfl
    (ρ := 1/5) (by norm_num) (by norm_num)
  let e : ℝ := 1 - 1/5
  let K₁ := 2 * K
  let C := L * (4 : ℝ)^e * (2 : ℝ)^e * K₁^2
  let J₀ := hardShiftGatedSkew (x := x) hB hb
  let F := hardShiftGatedFlow (x := x) hB hb
  have hJ {D : ℝ} (hD : 0 < D) (hMass : 2*D ≤ c.mass)
      {v : x.H.E} (hv : boundedEnergy x D v) :
      boundedEnergy x (2*D) (J₀ v) ∧ ‖J₀ v‖ ≤ K₁ * D^e * ‖v‖ := by
    obtain ⟨hRaise, hLower⟩ := rareReturn_hardShift_gated_boundedEnergy hB hb hv
    obtain ⟨⟨hPriceRaise, hPriceLower⟩, _⟩ := hGen hB hb hD hMass (show (0 : ℝ) ≤ 0 by rfl) hv
    constructor
    · unfold boundedEnergy at hRaise hLower ⊢
      simp only [J₀, hardShiftGatedSkew, sub_apply, map_sub, hRaise, hLower]
    · simp only [J₀, hardShiftGatedSkew, sub_apply]
      refine (norm_sub_le _ _).trans ((add_le_add hPriceRaise hPriceLower).trans_eq ?_)
      change K * D^e * ‖v‖ + K * D^e * ‖v‖ = K₁ * D^e * ‖v‖
      dsimp only [K₁]
      ring
  have hK₁ : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro b hpos hMass u hu t J W
  let D := b^5
  let V := x.F.free t u
  have hD : 0 < D := pow_pos hpos _
  have hMass' : 8*D ≤ c.mass := hMass
  have hV : boundedEnergy x D V := lowerClock_free_boundedEnergy t hu
  obtain ⟨hSupport₁, hPrice₁⟩ := hJ hD (by linarith) hV
  obtain ⟨hSupport₂, hPrice₂⟩ := hJ (D := 2*D) (by positivity) (by linarith) hSupport₁
  have hSupport₂' : boundedEnergy x (4*D) (J₀ (J₀ V)) := by
    rw [show 4*D = 2*(2*D) by ring]
    exact hSupport₂
  have hPower : D^e = b^4 := by
    dsimp only [D, e]
    rw [← Real.rpow_natCast_mul hpos.le]
    norm_num
  have hThird (r : ℝ) (hr : r ∈ Ico 0 1) :
      ‖F.run r (J₀ (J₀ V)) - J₀ (J₀ V)‖ ≤ C*b^12*‖u‖ := by
    have hr₁ : |r| ≤ 1 := (abs_of_nonneg hr.1).trans_le hr.2.le
    have hBound := (hFlow (D := 4*D) (by positivity) (by linarith) hr₁ hSupport₂').1
    calc
      _ ≤ L * (4*D)^e * ‖J₀ (J₀ V)‖ := hBound
      _ ≤ L * (4*D)^e * (K₁ * (2*D)^e * (K₁ * D^e * ‖V‖)) :=
        mul_le_mul_of_nonneg_left
          (hPrice₂.trans (mul_le_mul_of_nonneg_left hPrice₁ (by positivity))) (by positivity)
      _ = C*b^12*‖u‖ := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hD.le,
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hD.le, hPower,
          show ‖V‖ = ‖u‖ from free_norm t u]
        dsimp only [C]
        ring
  have hOrbit (v : x.H.E) (r : ℝ) :
      HasDerivAt (fun q => F.run q v) (F.run r (J₀ v)) r := by
    apply rareReturn_flow_derivative_at F
    simpa only [F, hardShiftGatedFlow_apply] using skewExponential_deriv_zero J₀ v
  let remainder₁ (r : ℝ) := F.run r (J₀ V) - J₀ V - r • J₀ (J₀ V)
  have hDeriv₁ (r : ℝ) : HasDerivAt remainder₁ (F.run r (J₀ (J₀ V)) - J₀ (J₀ V)) r := by
    change HasDerivAt ((fun q : ℝ => F.run q (J₀ V) - J₀ V) - fun q : ℝ => q • J₀ (J₀ V)) _ r
    simpa only [id_eq, one_smul] using
      ((hOrbit (J₀ V) r).sub_const (J₀ V)).sub ((hasDerivAt_id r).smul_const (J₀ (J₀ V)))
  have hZero₁ : remainder₁ 0 = 0 := by
    simp only [remainder₁, F.zero, sub_self, zero_smul]
  have hBound₁ (r : ℝ) (hr : r ∈ Ico 0 1) : ‖remainder₁ r‖ ≤ C*b^12*‖u‖ := by
    have hMean := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 1)
      (fun q _ => (hDeriv₁ q).hasDerivWithinAt) hThird r (Ico_subset_Icc_self hr)
    simp only [hZero₁, sub_zero] at hMean
    exact hMean.trans (mul_le_of_le_one_right (by positivity) hr.2.le)
  let remainder₂ (r : ℝ) := F.run r V - V - r • J₀ V - (r^2 / 2) • J₀ (J₀ V)
  have hDeriv₂ (r : ℝ) : HasDerivAt remainder₂ (remainder₁ r) r := by
    have hQuad : HasDerivAt (fun q : ℝ => (q^2 / 2) • J₀ (J₀ V)) (r • J₀ (J₀ V)) r := by
      convert ((hasDerivAt_pow 2 r).div_const 2).smul_const (J₀ (J₀ V)) using 1
      congr 1
      ring
    simpa only [remainder₂, remainder₁, id_eq, one_smul, Pi.sub_def] using
      (((hOrbit V r).sub_const V).sub ((hasDerivAt_id r).smul_const (J₀ V))).sub hQuad
  have hZero₂ : remainder₂ 0 = 0 := by
    simp only [remainder₂, F.zero, sub_self, zero_smul, zero_pow (by decide : 2 ≠ (0 : ℕ)), zero_div]
  have hMean := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun r _ => (hDeriv₂ r).hasDerivWithinAt) hBound₁
  rw [hZero₂, sub_zero] at hMean
  have hCancel : x.F.free (-t) V = u := by
    simpa only [V, neg_neg] using delay_free_cancel x (-t) u
  have hQuadratic : J (J u) = x.F.free (-t) (J₀ (J₀ V)) := by
    simp only [J, J₀, delayFreeConjugate_apply, delay_free_cancel, V]
  have hHalf (v : x.H.E) : (1/2 : ℝ) • v = (1/2 : ℂ) • v := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    norm_num
  have hRestore : x.F.free (-t) (remainder₂ 1) =
      W u - u - J u - (1/2 : ℂ) • J (J u) := by
    rw [hQuadratic]
    change x.F.free (-t) (remainder₂ 1) =
      x.F.free (-t) (F.run 1 V) - u - x.F.free (-t) (J₀ V) -
        (1/2 : ℂ) • x.F.free (-t) (J₀ (J₀ V))
    simp only [remainder₂, one_pow, one_smul, hHalf, map_sub, map_smul, hCancel]
  rw [← hRestore, free_norm]
  exact hMean

end QG.Scalar.Scattering
