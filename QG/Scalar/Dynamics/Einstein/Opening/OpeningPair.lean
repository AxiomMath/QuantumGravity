import QG.Scalar.Fields.Newton.Cubic.NewtonKicksPair
import QG.Scalar.Fields.Energy.Contact.RelativeEntryEnergy

/-! The relative energy mean from the first graph of the true kick. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Recognition QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A comparison column controls the relative mean down to the stated
energy floor. The true column needs only its first graph. -/
theorem opening_relative_pair {H : Hilbert} {D : Spectrum H} (hD : D.nonnegative)
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ {E d : ℝ} {u v y : H.E},
      |E| ≤ M → L^(-1/16 : ℝ) ≤ E → |d-E| ≤ ε*E/4 → ‖u‖ = 1 →
      D.graphBound 1 u (L^(1+1/8 : ℝ)) → ‖u-v‖ ≤ L^(-1/2 : ℝ) →
      Graph D.operator v y → ‖y - (L*d) • v‖ ≤ L^(1/2 : ℝ) →
      |rawMean D u / (L * E) - 1| < ε := by
  have hDecay : Tendsto (fun L : ℝ => (2+M) * L^(-5/16 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : 0 < (5/16 : ℝ))).const_mul (2+M)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hDecay.eventually_lt_const (half_pos hε)]
    with L hL₁ hSmall
  intro E d u v y hE hFloor hd hu hGraph hErr hy hyNorm
  have hL := zero_lt_one.trans_le hL₁
  have hEpos := (Real.rpow_pos_of_pos hL _).trans_le hFloor
  have hLE := mul_pos hL hEpos
  obtain ⟨a, ha, haNorm⟩ := hGraph
  obtain ⟨g, hg, hgNorm⟩ := graphOfDomination freqMeas (powerMeas 1) ha zero_le_one
    ((positiveAE hD u).mono fun e he => by
      simp only [freq, powerSymbol, Real.rpow_one, Complex.norm_real, Real.norm_of_nonneg he,
        Real.norm_of_nonneg (add_nonneg zero_le_one he), one_mul]
      exact le_add_of_nonneg_left zero_le_one)
  rw [one_mul] at hgNorm
  have hvNorm : ‖v‖ ≤ 2 := calc
    _ = ‖(v-u)+u‖ := by rw [sub_add_cancel]
    _ ≤ ‖v-u‖ + ‖u‖ := norm_add_le _ _
    _ ≤ L^(-1/2 : ℝ) + 1 := by rw [hu, norm_sub_rev]; exact add_le_add hErr le_rfl
    _ ≤ 2 := by linarith only
      [Real.rpow_le_one_of_one_le_of_nonpos hL₁ (by norm_num : (-1/2 : ℝ) ≤ 0)]
  have hScalar : ‖(L*d) • v - (L*E) • v‖ ≤ ε * (L*E) / 2 := by
    rw [← sub_smul, ← mul_sub, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hL]
    calc
      _ ≤ (L * (ε*E/4)) * 2 := mul_le_mul (mul_le_mul_of_nonneg_left hd hL.le) hvNorm
        (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hResidual : ‖y - (L*E) • v‖ ≤ L^(1/2 : ℝ) + ε * (L*E) / 2 := calc
    _ = ‖(y - (L*d) • v) + ((L*d) • v - (L*E) • v)‖ := by rw [sub_add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hyNorm hScalar)
  have hSwap := symmetricPair (symmetricOfSelfAdjoint (D.real id measurable_id)) hg (graphSub hg hy)
  have hPair : ⟪u,g - (L*E) • u⟫_ℂ =
      ⟪g,u-v⟫_ℂ + ⟪u,y - (L*E) • v⟫_ℂ - ⟪u,(L*E) • (u-v)⟫_ℂ := by
    rw [hSwap, ← inner_add_right, ← inner_sub_right]
    congr 1
    rw [smul_sub]
    abel
  have hMean : (⟪u,g - (L*E) • u⟫_ℂ).re = rawMean D u - L*E := by
    rw [inner_sub_right, ← Complex.coe_smul, inner_smul_right, Complex.sub_re,
      operatorPair hg, inner_self_eq_norm_sq_to_K, hu]
    simp [rawMean, ScalarModel.firstMoment]
  have hPairBound : |rawMean D u - L*E| ≤
      ‖g‖ * ‖u-v‖ + ‖y - (L*E) • v‖ + (L*E) * ‖u-v‖ := calc
    _ ≤ ‖⟪u,g - (L*E) • u⟫_ℂ‖ := by rw [← hMean]; exact Complex.abs_re_le_norm _
    _ ≤ (‖⟪g,u-v⟫_ℂ‖ + ‖⟪u,y - (L*E) • v⟫_ℂ‖) + ‖⟪u,(L*E) • (u-v)⟫_ℂ‖ := by
      rw [hPair]
      exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by
      have h := add_le_add (add_le_add (norm_inner_le_norm (𝕜 := ℂ) g (u-v))
        (norm_inner_le_norm (𝕜 := ℂ) u (y - (L*E) • v)))
        (norm_inner_le_norm (𝕜 := ℂ) u ((L*E) • (u-v)))
      simpa only [hu, one_mul, norm_smul, Real.norm_eq_abs, abs_of_pos hLE] using h
  have hGraphPrice : ‖g‖ * ‖u-v‖ ≤ L^(5/8 : ℝ) := calc
    _ ≤ L^(1+1/8 : ℝ) * L^(-1/2 : ℝ) :=
      mul_le_mul (hgNorm.trans haNorm) hErr (norm_nonneg _) (Real.rpow_nonneg hL.le _)
    _ = _ := by rw [← Real.rpow_add hL]; norm_num
  have hEnergyPrice : (L*E) * ‖u-v‖ ≤ M * L^(1/2 : ℝ) := calc
    _ ≤ (L*M) * L^(-1/2 : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ((le_abs_self E).trans hE) hL.le) hErr
        (norm_nonneg _) (mul_nonneg hL.le hM)
    _ = M * (L^(1 : ℝ) * L^(-1/2 : ℝ)) := by rw [Real.rpow_one]; ring
    _ = _ := by rw [← Real.rpow_add hL]; norm_num
  have hCost : (2+M) * L^(5/8 : ℝ) < (ε/2) * (L*E) := calc
    _ = ((2+M) * L^(-5/16 : ℝ)) * L^(15/16 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hL]; norm_num
    _ < (ε/2) * L^(15/16 : ℝ) := mul_lt_mul_of_pos_right hSmall (Real.rpow_pos_of_pos hL _)
    _ = (ε/2) * (L * L^(-1/16 : ℝ)) := by
      congr 1
      calc
        _ = L^(1 : ℝ) * L^(-1/16 : ℝ) := by rw [← Real.rpow_add hL]; norm_num
        _ = _ := by rw [Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFloor hL.le) (half_pos hε).le
  have hPower : L^(1/2 : ℝ) ≤ L^(5/8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)
  have hMeanPrice : |rawMean D u - L*E| < ε * (L*E) := by
    have hTotal := add_le_add (add_le_add hGraphPrice hResidual) hEnergyPrice
    linarith only [hPairBound, hTotal, hCost, hPower, mul_le_mul_of_nonneg_left hPower hM]
  rw [show rawMean D u / (L*E) - 1 = (rawMean D u - L*E) / (L*E) by
      rw [sub_div, div_self hLE.ne'], abs_div, abs_of_pos hLE, div_lt_iff₀ hLE]
  exact hMeanPrice

end QG.Scalar.Dynamics.Einstein
