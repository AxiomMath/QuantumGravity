import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedForcingScale

noncomputable section
open Filter QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private tendsto_weakScale_power from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass

/-- An arbitrary positive rescaling exponent can absorb the existing
subpower estimate on the ordinary gradient, on the same carrier range. -/
theorem eventually_carrierReached_high_forcing_scale {γ G C : ℝ}
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1/2000) (hC : 0 ≤ C) :
    ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
      let ε := S ^ (-γ)
      let μ := weakScale S
      ε⁻¹ ≤ Q ∧
      ∀ {B R : ℝ}, B ≤ C*(S^(γ/2)*μ^2) → R ≤ μ^2 →
        ε*B*Q ≤ 1 ∧ G*μ+B+R ≤ 1 := by
  have hγ₂ : 0 < γ/4 := by positivity
  have hγ₀ : γ/2 < 1/2 := by linarith
  have hLog := (isLittleO_log_rpow_rpow_atTop (1/4 : ℝ) hγ₂).bound
    (show (0 : ℝ) < 1 by norm_num)
  have hSmallLim := (tendsto_rpow_neg_atTop hγ₂).const_mul C
  simp only [mul_zero] at hSmallLim
  have hSmall := hSmallLim.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)
  have hWeak := (weakScale_tendsto_zero.const_mul G).add
    (((tendsto_weakScale_power (b := γ/2) hγ₀).mul weakScale_tendsto_zero).const_mul C)
  have hSumLim := hWeak.add (weakScale_tendsto_zero.pow 2)
  simp only [mul_zero,zero_add,zero_pow (by decide : (2 : ℕ) ≠ 0)] at hSumLim
  have hSum := hSumLim.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_gt_atTop (1 : ℝ),hLog,hSmall,hSum] with S hS hLogS hSmallS hSumS
  intro Q hSQ hQmax ε μ
  have hS₀ := zero_lt_one.trans hS
  have hQ₀ := hS₀.trans_le hSQ
  have hε : 0 ≤ ε := Real.rpow_nonneg hS₀.le _
  have hInv : ε⁻¹ = S^γ := by
    dsimp only [ε]
    rw [← Real.rpow_neg hS₀.le, neg_neg]
  refine ⟨hInv.le.trans ((Real.rpow_le_self_of_one_le hS.le (by linarith)).trans hSQ),?_⟩
  intro B R hBound hTail
  have hLogQuarter : Real.log S ^ (1/4 : ℝ) ≤ S^(γ/4) := by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hS.le) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hS₀.le _),one_mul] using hLogS
  have hBnd := mul_weakScale_sq_le hS hQmax
  constructor
  · calc
      ε*B*Q ≤ ε*(C*(S^(γ/2)*μ^2))*Q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBound hε) hQ₀.le
      _ = C*((ε*S^(γ/2))*(Q*μ^2)) := by ring
      _ ≤ C*((ε*S^(γ/2))*S^(γ/4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hBnd.trans hLogQuarter) (by positivity)) hC
      _ = C*S^(-(γ/4)) := by
        dsimp only [ε]
        rw [← Real.rpow_add hS₀, ← Real.rpow_add hS₀]
        congr 1
        ring
      _ ≤ 1 := hSmallS.le
  · have hAlgebra : G*μ + C*(S^(γ/2)*μ^2) + μ^2 =
        G*μ + C*((S^(γ/2)*μ)*μ) + μ^2 := by ring
    exact (add_le_add (add_le_add le_rfl hBound) hTail).trans
      (hAlgebra.trans_le (by
        simpa only [Function.comp_def, μ] using hSumS.le))

/-- At the manuscript envelope scaling, a coefficient of the same
quadratic size as the configuration bootstrap pays the lower-order
time-commutator absorption threshold. -/
theorem eventually_carrierHighTimeComm_absorption_small {K : ℝ≥0∞} (hK : K < ∞) {C : ℝ} (hC : 0 ≤ C)
    {γ : ℝ} (hγ₁ : γ ≤ 1/2000) :
    ∀ᶠ S : ℝ in atTop,
      let ε := S ^ (-γ)
      let HT := C * (S ^ (1/100 : ℝ) * weakScale S ^ 2)
      (2 : ℝ≥0∞)^43 * (K * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) * ENNReal.ofReal HT *
        (Fintype.card (Fin 42 → Option Index) : ℝ≥0∞)) ≤ ENNReal.ofReal (1/16) := by
  let D := (2 : ℝ≥0∞)^43 * K * (Fintype.card (Fin 42 → Option Index) : ℝ≥0∞)
  have hD : D < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hK) (ENNReal.natCast_lt_top _)
  let p (S : ℝ) := (D.toReal * C) * (S ^ (3/2*γ+1/100 : ℝ) * weakScale S)
  have hLim : Tendsto p atTop (𝓝 0) := by
    simpa only [p,mul_zero] using (tendsto_weakScale_power (b := 3/2*γ+1/100) (by linarith)).const_mul (D.toReal * C)
  filter_upwards [eventually_gt_atTop (1 : ℝ), weakScale_tendsto_zero.eventually_lt_const zero_lt_one,
    hLim.eventually_lt_const (show (0 : ℝ) < 1/16 by norm_num)] with S hS hμ hP
  intro ε HT
  have hS₀ : 0 < S := zero_lt_one.trans hS
  have hμ₀ := weakScale_nonneg hS.le
  have hHT : 0 ≤ HT := mul_nonneg hC (mul_nonneg (Real.rpow_nonneg hS₀.le _) (sq_nonneg _))
  have hExp : ε ^ (-3/2 : ℝ) * S ^ (1/100 : ℝ) = S ^ (3/2*γ+1/100 : ℝ) := by
    dsimp [ε]
    rw [← Real.rpow_mul hS₀.le,← Real.rpow_add hS₀]
    congr 1
    ring
  have hLift : ε ^ (-3/2 : ℝ) * HT ≤ C * (S ^ (3/2*γ+1/100 : ℝ) * weakScale S) := by
    calc
      _ = C * ((ε ^ (-3/2 : ℝ) * S ^ (1/100 : ℝ)) * weakScale S ^ 2) := by dsimp [HT]; ring
      _ ≤ _ := by
        rw [hExp]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hμ₀ (sub_nonneg.mpr hμ.le)])
          (Real.rpow_nonneg hS₀.le _)) hC
  rw [show (2 : ℝ≥0∞)^43 * (K * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) * ENNReal.ofReal HT *
        (Fintype.card (Fin 42 → Option Index) : ℝ≥0∞)) =
        D * (ENNReal.ofReal (ε ^ (-3/2 : ℝ)) * ENNReal.ofReal HT) by dsimp [D]; ac_rfl,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.rpow_nonneg hS₀.le _) _),
    ← ENNReal.ofReal_toReal hD.ne,← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hLift ENNReal.toReal_nonneg).trans
    (by simpa only [p,mul_assoc] using hP.le))

end QG.Scalar.Geometry.AuxiliaryPrice
