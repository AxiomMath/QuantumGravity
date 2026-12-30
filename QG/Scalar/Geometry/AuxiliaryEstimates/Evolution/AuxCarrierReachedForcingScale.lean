import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUniformOrderTenScale

/-! Scalar inequalities for the physical low rates and coefficient
derivatives on the manuscript range of carrier scales. -/

noncomputable section
open Filter QG.ScalarModel QG.Canonical
open scoped Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private tendsto_weakScale_power from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass

set_option maxHeartbeats 2500000 in
/-- A fixed subpower loss in the ordinary configuration gradient is
absorbed by the spatial rescaling, uniformly in the carrier. -/
theorem eventually_carrierReached_forcing_scale {D G C : ℝ}
    (hC : 0 ≤ C) :
    ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
      let ε := S ^ (-1/2000 : ℝ)
      let μ := weakScale S
      D * (ε^10)⁻¹ * S ^ (1/100 : ℝ) ≤ Q*μ ∧ ε⁻¹ ≤ Q ∧
      ∀ {B R : ℝ}, 0 ≤ B → B ≤ C*(S^(1/4000 : ℝ)*μ^2) → R ≤ μ^2 →
        ε*B*Q ≤ 1 ∧ G*μ+B+R ≤ 1 := by
  have hGrowth := (tendsto_rpow_atTop (show (0 : ℝ) < 97/200 by norm_num)).eventually_ge_atTop D
  have hLog := (isLittleO_log_rpow_rpow_atTop (1/4 : ℝ) (show (0 : ℝ) < 1/8000 by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  have hSmallLim := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/8000 by norm_num)).const_mul C
  simp only [mul_zero] at hSmallLim
  have hSmall := hSmallLim.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)
  have hWeak := (weakScale_tendsto_zero.const_mul G).add
    (((tendsto_weakScale_power (b := 1/4000) (by norm_num)).mul weakScale_tendsto_zero).const_mul C)
  have hSumLim := hWeak.add (weakScale_tendsto_zero.pow 2)
  simp only [mul_zero,zero_add,zero_pow (by decide : (2 : ℕ) ≠ 0)] at hSumLim
  have hSum := hSumLim.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)
  have hLogOne := Real.tendsto_log_atTop.eventually_ge_atTop 1
  filter_upwards [eventually_gt_atTop (1 : ℝ),hGrowth,hLog,hSmall,hSum,hLogOne] with S hS hDG hLogS hSmallS hSumS hLogOneS
  intro Q hSQ hQmax ε μ
  have hS₀ := zero_lt_one.trans hS
  have hQ₀ := hS₀.trans_le hSQ
  have hε : 0 ≤ ε := Real.rpow_nonneg hS₀.le _
  have hInv : ε⁻¹ = S^(1/2000 : ℝ) := by
    dsimp only [ε]
    rw [← Real.rpow_neg hS₀.le]
    norm_num
  have hE : (ε^10)⁻¹ * S^(1/100 : ℝ) = S^(3/200 : ℝ) := by
    dsimp only [ε]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS₀.le, ← Real.rpow_neg hS₀.le, ← Real.rpow_add hS₀]
    norm_num
  refine ⟨?_,hInv.le.trans ((Real.rpow_le_self_of_one_le hS.le (by norm_num)).trans hSQ),?_⟩
  · rw [mul_assoc,hE]
    calc
      _ ≤ S^(97/200 : ℝ)*S^(3/200 : ℝ) :=
        mul_le_mul_of_nonneg_right hDG (Real.rpow_nonneg hS₀.le _)
      _ = S^(1/2 : ℝ) := by rw [← Real.rpow_add hS₀]; congr 1; norm_num
      _ = S*S^(-1/2 : ℝ) := by
        conv_rhs => arg 1; rw [← Real.rpow_one S]
        rw [← Real.rpow_add hS₀]
        congr 1
        norm_num
      _ ≤ Q*μ := mul_le_mul hSQ
        (le_mul_of_one_le_right (Real.rpow_nonneg hS₀.le _)
          (Real.one_le_rpow hLogOneS (by norm_num))) (Real.rpow_nonneg hS₀.le _) hQ₀.le
  intro B R _hB hBound hTail
  have hLogQuarter : Real.log S ^ (1/4 : ℝ) ≤ S^(1/8000 : ℝ) := by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hS.le) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hS₀.le _),one_mul] using hLogS
  have hBnd := mul_weakScale_sq_le hS hQmax
  constructor
  · calc
      ε*B*Q ≤ ε*(C*(S^(1/4000 : ℝ)*μ^2))*Q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBound hε) hQ₀.le
      _ = C*((ε*S^(1/4000 : ℝ))*(Q*μ^2)) := by ring
      _ ≤ C*((ε*S^(1/4000 : ℝ))*S^(1/8000 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hBnd.trans hLogQuarter) (by positivity)) hC
      _ = C*S^(-(1/8000 : ℝ)) := by
        dsimp only [ε]
        rw [← Real.rpow_add hS₀, ← Real.rpow_add hS₀]
        congr 1
        norm_num
      _ ≤ 1 := hSmallS.le
  · have hAlgebra : G*μ + C*(S^(1/4000 : ℝ)*μ^2) + μ^2 =
        G*μ + C*((S^(1/4000 : ℝ)*μ)*μ) + μ^2 := by ring
    exact (add_le_add (add_le_add le_rfl hBound) hTail).trans
      (hAlgebra.trans_le (by simpa only [Function.comp_def,μ,mul_zero,zero_mul,zero_add,zero_pow (by decide : (2 : ℕ) ≠ 0)] using hSumS.le))

end QG.Scalar.Geometry.AuxiliaryPrice
