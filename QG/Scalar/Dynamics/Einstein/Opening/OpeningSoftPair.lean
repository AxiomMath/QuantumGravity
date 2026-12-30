import QG.Scalar.Fields.Newton.Cubic.NewtonKicks

/-! The divided mean from a soft comparison column and the true second graph. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Recognition QG.Spectral
open private newton_second_graph from QG.Scalar.Fields.Newton.Cubic.NewtonKicks

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The second graph controls the centered true action when paired
against the difference of the columns. -/
theorem opening_soft_pair {H : Hilbert} {D : Spectrum H} (hD : D.nonnegative)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ {A t : ℝ} {u v y : H.E},
      L⁻¹ ≤ A → A/2 ≤ t → t ≤ 2*A → ‖u‖ = 1 →
      D.graphBound 2 u (L^(1/10:ℝ) * (1+A)^2) → ‖u-v‖ ≤ L^(-4/5:ℝ) →
      Graph D.operator v y → ‖y - t • v‖ ≤ ε*A/16 → |rawMean D u / t - 1| < ε := by
  have hDecay : Tendsto (fun L : ℝ => 10 * L^(-3/20:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : 0 < (3/20:ℝ))).const_mul 10
  filter_upwards [eventually_ge_atTop (1:ℝ), hDecay.eventually_le_const (by positivity : 0 < ε/4)]
    with L hL₁ hLate
  intro A t u v y hFloor htLower htUpper hu hGraph hErr hy hyNorm
  have hL := zero_lt_one.trans_le hL₁
  have hA := (inv_pos.mpr hL).trans_le hFloor
  have ht := (half_pos hA).trans_le htLower
  let Q := L^(1/10:ℝ) * (1+A)^2
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  obtain ⟨g, k, hg, hk, _, hkNorm⟩ := newton_second_graph hD hGraph
  have hs := symmetricOfSelfAdjoint (D.real id measurable_id)
  have hgSq : ‖g‖^2 ≤ ‖k‖ := calc
    _ = (⟪g,g⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
    _ = (⟪u,k⟫_ℂ).re := by rw [symmetricPair hs hg hk]
    _ ≤ ‖⟪u,k⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ _ := by simpa only [hu, one_mul] using norm_inner_le_norm (𝕜 := ℂ) u k
  have htSq : t^2 ≤ 4*Q := calc
    _ ≤ (2*A)^2 := pow_le_pow_left₀ ht.le htUpper 2
    _ ≤ 4 * (1+A)^2 := by nlinarith only [hA]
    _ ≤ _ := by
      dsimp only [Q]
      calc
        _ = 4 * (1 * (1+A)^2) := by rw [one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Real.one_le_rpow hL₁ (by norm_num : (0:ℝ) ≤ 1/10)) (sq_nonneg _)) (by norm_num)
  have hCoeff : ‖k‖ + t * ‖g‖ ≤ 8*Q := by
    change ‖k‖ ≤ 4*Q at hkNorm
    nlinarith only [hkNorm, hgSq, htSq, sq_nonneg (t - ‖g‖)]
  let z := g-t • u
  let r := y-t • v
  let J := 3 * L^(-7/20:ℝ) * (1+A)
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hz : Graph D.operator z (k-t • g) :=
    graphSub hk (graphMem.mpr (D.operator.graph.smul_of_tower_mem t (graphMem.mp hg)))
  have hSwap := symmetricPair hs hz (graphSub hg hy)
  have hPair : ⟪z,z⟫_ℂ = ⟪k-t • g,u-v⟫_ℂ + ⟪z,r⟫_ℂ - ⟪z,t • (u-v)⟫_ℂ := by
    have he : z = (g-y) + r - t • (u-v) := by
      dsimp only [z, r]
      rw [smul_sub]
      abel
    rw [hSwap, ← inner_add_right, ← inner_sub_right, ← he]
  have hSecond : (‖k‖ + t * ‖g‖) * ‖u-v‖ ≤ J^2 := calc
    _ ≤ (8*Q) * L^(-4/5:ℝ) :=
      mul_le_mul hCoeff hErr (norm_nonneg _) (mul_nonneg (by norm_num) hQ)
    _ = 8 * L^(-7/10:ℝ) * (1+A)^2 := by
      dsimp only [Q]
      calc
        _ = 8 * (L^(1/10:ℝ) * L^(-4/5:ℝ)) * (1+A)^2 := by ring
        _ = _ := by rw [← Real.rpow_add hL]; norm_num
    _ ≤ 9 * L^(-7/10:ℝ) * (1+A)^2 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
        (Real.rpow_nonneg hL.le _)) (sq_nonneg _)
    _ = J^2 := by
      dsimp only [J]
      rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hL.le]
      norm_num
  have hShiftNorm : ‖k-t • g‖ ≤ ‖k‖ + t * ‖g‖ := by
    simpa only [norm_smul, Real.norm_of_nonneg ht.le] using norm_sub_le k (t • g)
  have hNorm : ‖z‖^2 ≤ J^2 + ‖z‖ * (‖r‖ + t * ‖u-v‖) := calc
    _ = (⟪z,z⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) z).symm
    _ ≤ ‖⟪z,z⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ (‖⟪k-t • g,u-v⟫_ℂ‖ + ‖⟪z,r⟫_ℂ‖) + ‖⟪z,t • (u-v)⟫_ℂ‖ := by
      rw [hPair]
      exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ (‖k-t • g‖ * ‖u-v‖ + ‖z‖ * ‖r‖) + ‖z‖ * ‖t • (u-v)‖ :=
      add_le_add (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
        (norm_inner_le_norm _ _)
    _ ≤ _ := by
      rw [norm_smul, Real.norm_of_nonneg ht.le, mul_add, ← add_assoc]
      exact add_le_add (add_le_add ((mul_le_mul_of_nonneg_right hShiftNorm (norm_nonneg _)).trans
        hSecond) le_rfl) le_rfl
  have hRadius : ‖z‖ ≤ ‖r‖ + t * ‖u-v‖ + J := by
    by_contra! h
    have hFirst : 0 ≤ ‖r‖ + t * ‖u-v‖ := add_nonneg (norm_nonneg _) (mul_nonneg ht.le (norm_nonneg _))
    have hPos : 0 < ‖z‖ := (add_nonneg hFirst hJ).trans_lt h
    have hMul := mul_lt_mul_of_pos_left h hPos
    have hJMul := mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left hFirst).trans h.le) hJ
    nlinarith only [hNorm, hMul, hJMul]
  have hShift : t * ‖u-v‖ ≤ 2 * L^(-7/20:ℝ) * (1+A) := calc
    _ ≤ 2*A * L^(-4/5:ℝ) := mul_le_mul htUpper hErr (norm_nonneg _) (by positivity)
    _ ≤ (2*(1+A)) * L^(-7/20:ℝ) := mul_le_mul (by linarith only)
      (Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)) (Real.rpow_nonneg hL.le _) (by positivity)
    _ = _ := by ring
  have hCentered : ‖z‖ ≤ ε*A/16 + 5 * L^(-7/20:ℝ) * (1+A) := by
    have h := add_le_add (add_le_add hyNorm hShift) (le_refl J)
    change ‖r‖ + t * ‖u-v‖ + J ≤ _ at h
    exact hRadius.trans (h.trans_eq (by dsimp only [J]; ring))
  have hSwapMean := symmetricPair hs hg (graphSub hg hy)
  have hPairMean : ⟪u,z⟫_ℂ = ⟪z,u-v⟫_ℂ + ⟪u,r⟫_ℂ := by
    have hSmul : ⟪t • u,u-v⟫_ℂ = ⟪u,t • (u-v)⟫_ℂ := by
      simp only [← Complex.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    dsimp only [z, r]
    rw [inner_sub_left, hSwapMean, hSmul, ← inner_sub_right, ← inner_add_right]
    congr 1
    rw [smul_sub]
    abel
  have hMean : (⟪u,z⟫_ℂ).re = rawMean D u - t := by
    dsimp only [z]
    rw [inner_sub_right, ← Complex.coe_smul, inner_smul_right, Complex.sub_re,
      operatorPair hg, inner_self_eq_norm_sq_to_K, hu]
    simp [rawMean, ScalarModel.firstMoment]
  have hPairPrice : |rawMean D u - t| ≤ ‖z‖ * ‖u-v‖ + ‖r‖ := calc
    _ ≤ ‖⟪u,z⟫_ℂ‖ := by rw [← hMean]; exact Complex.abs_re_le_norm _
    _ ≤ ‖⟪z,u-v⟫_ℂ‖ + ‖⟪u,r⟫_ℂ‖ := by rw [hPairMean]; exact norm_add_le _ _
    _ ≤ _ := by
      simpa only [hu, one_mul] using add_le_add (norm_inner_le_norm (𝕜 := ℂ) z (u-v))
        (norm_inner_le_norm (𝕜 := ℂ) u r)
  have hLA : 1 ≤ L*A := (mul_inv_cancel₀ hL.ne').symm.le.trans
    (mul_le_mul_of_nonneg_left hFloor hL.le)
  have hSize : 1+A ≤ 2*(L*A) := by
    linarith only [hLA, le_mul_of_one_le_left hA.le hL₁]
  have hDecayTerm : (5 * L^(-7/20:ℝ) * (1+A)) * L^(-4/5:ℝ) ≤ (ε/4)*A := calc
    _ ≤ (5 * L^(-7/20:ℝ) * (2*(L*A))) * L^(-4/5:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSize (by positivity))
        (Real.rpow_nonneg hL.le _)
    _ = (10 * L^(-3/20:ℝ)) * A := by
      calc
        _ = 10 * ((L^(1:ℝ) * L^(-7/20:ℝ)) * L^(-4/5:ℝ)) * A := by rw [Real.rpow_one]; ring
        _ = _ := by rw [← Real.rpow_add hL, ← Real.rpow_add hL]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right hLate hA.le
  have hErrOne : L^(-4/5:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL₁ (by norm_num)
  have hCost := mul_le_mul hCentered hErr (norm_nonneg _) (by positivity : 0 ≤ ε*A/16 +
    5 * L^(-7/20:ℝ) * (1+A))
  rw [add_mul] at hCost
  have hSmallResidual := mul_le_of_le_one_right (by positivity : 0 ≤ ε*A/16) hErrOne
  have hMeanPrice : |rawMean D u - t| < ε*t := by
    change ‖r‖ ≤ ε*A/16 at hyNorm
    linarith only [hPairPrice, hCost, hSmallResidual, hDecayTerm, hyNorm,
      mul_le_mul_of_nonneg_left htLower hε.le, mul_pos hε hA]
  rw [show rawMean D u / t - 1 = (rawMean D u - t) / t by rw [sub_div, div_self ht.ne'],
    abs_div, abs_of_pos ht, div_lt_iff₀ ht]
  exact hMeanPrice

end QG.Scalar.Dynamics.Einstein
