import QG.Scalar.Laboratory.Communication.Controllers.JointPrice

/-! One stage absorbs the sublevel exponent and constant simultaneously
for every natural joint graph order. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory.JointPrice

open ScalarModel Boson Recognition Spectral
open private QG.Scalar.Integration.CutGrowth.moment QG.Scalar.Integration.CutGrowth.moment_norm from QG.Scalar.Integration.Placement.RegisteredCutGrowth

set_option autoImplicit false
set_option maxHeartbeats 850000

variable {c : Constants} {U : Unitary completedHilbert completedHilbert}

/-- A single index exceeding both sublevel parameters pays the price at
every natural order on the original joint spectrum. -/
theorem eventually_polynomial {α : ℝ} (hα : 0 < α)
    (h : QG.Scalar.Integration.CutGrowth (completedSectors.jointEnergy c.hbar 1) (unitaryOp U) α) :
    ∀ᶠ k : ℕ in atTop, (polynomial k).Controls c U := by
  let A := completedSectors.jointEnergy c.hbar 1
  have hA : A.nonnegative := completedSectors.joint_nonnegative c.quantum zero_le_one
  obtain ⟨C, hC, hGrowth⟩ := h
  obtain ⟨k₀, h₀⟩ := exists_nat_ge (max C α)
  filter_upwards [eventually_ge_atTop k₀] with k hk
  have hK := h₀.trans (Nat.cast_le.mpr hk)
  have hCk : C ≤ (k : ℝ) := (le_max_left _ _).trans hK
  have hαk : α ≤ (k : ℝ) := (le_max_right _ _).trans hK
  have hU : ‖unitaryOp U‖ ≤ 1 := U.toLinearIsometry.norm_toContinuousLinearMap_le
  intro m v w hw
  change Graph (A.power ((k * m : ℕ) : ℝ)) v w at hw
  change A.graphBound m (U v) ((k : ℝ)^m * ‖w‖)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hv : v = w := (powerZero A v w).mp (by simpa only [mul_zero, Nat.cast_zero] using hw)
    exact ⟨U v, by simpa only [Nat.cast_zero] using (powerZero A _ _).mpr rfl,
      by rw [U.norm_map, pow_zero, one_mul, hv]⟩
  have hOrder : α * (m : ℝ) ≤ ((k * m : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hαk (Nat.cast_nonneg _)
  obtain ⟨z, hz, hzw⟩ := powerMono hA hOrder hw
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hMoment := QG.Scalar.Integration.CutGrowth.moment hA hα hC hGrowth v (mul_pos (by norm_num : (0 : ℝ) < 2) hmR)
  have hCp : C ^ (2 * (m : ℝ)) = (C ^ m) ^ 2 := by
    rw [two_mul, Real.rpow_add (zero_lt_one.trans_le hC), Real.rpow_natCast, pow_two]
  rw [show α * (2 * (m : ℝ)) = 2 * (α * (m : ℝ)) by ring, QG.Scalar.Integration.CutGrowth.moment_norm hA hz,
    ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul
      (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (zero_le_one.trans hC) _)),
    hCp, ← mul_pow, ← mul_pow] at hMoment
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hMoment
  have hf : Measurable (fun e : ℝ => (1 + e) ^ (2 * (m : ℝ))) := by fun_prop
  have hi := (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable
    ((positiveAE hA (unitaryOp U v)).mono fun _ he => Real.rpow_nonneg (by positivity) _)).mp hfin
  obtain ⟨y, hy⟩ := graphExists.mp ((powerMoment hA (m : ℝ) (unitaryOp U v)).mpr hi)
  rw [QG.Scalar.Integration.CutGrowth.moment_norm hA hy] at hMoment
  have hNorm := (sq_le_sq₀ (norm_nonneg y) (by positivity :
    0 ≤ ‖unitaryOp U‖ * C ^ m * ‖z‖)).mp
    ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hMoment)
  refine ⟨y, hy, hNorm.trans ?_⟩
  have hPow := pow_le_pow_left₀ (zero_le_one.trans hC) hCk m
  exact (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (pow_nonneg (zero_le_one.trans hC) m) hU) (norm_nonneg z)).trans
    (mul_le_mul hPow hzw (norm_nonneg z) (pow_nonneg (Nat.cast_nonneg k) m))

/-- Round the required real input order upward at each output order,
keeping the original graph norm constants. -/
theorem exists_of_graphControl
    (h : ScalarModel.GraphControl (completedSectors.jointEnergy c.hbar 1) U) :
    ∃ P : JointPrice, P.Controls c U := by
  let A := completedSectors.jointEnergy c.hbar 1
  have hA : A.nonnegative := completedSectors.joint_nonnegative c.quantum zero_le_one
  choose q C _ hC hGraph using fun m : ℕ => h m (Nat.cast_nonneg m)
  choose n hn using fun m => exists_nat_ge (q m)
  refine ⟨⟨n, C, fun m => (hC m).le⟩, fun m v w hw => ?_⟩
  obtain ⟨z, hz, hzw⟩ := powerMono hA (hn m) hw
  obtain ⟨y, hy, hBound⟩ := hGraph m ⟨v, hz.choose⟩
  rw [graphValue hz hz.choose] at hBound
  exact ⟨y, hy, hBound.trans (mul_le_mul_of_nonneg_left hzw (hC m).le)⟩

end QG.Scalar.Measurements.Laboratory.JointPrice
