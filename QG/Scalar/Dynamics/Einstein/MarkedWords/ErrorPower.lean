import QG.Scalar.Dynamics.Einstein.MarkedWords.GroupPower
import QG.Scalar.Dynamics.Einstein.MarkedWords.UniformOrder
import QG.Scalar.Dynamics.Radiation.Shifts.ShiftRows
import QG.Scalar.Integration.Placement.RelativeOrders

/-! The twice-order energy graph of an error between capped columns. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

open private r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph
open private reached_wait_capped_power from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

set_option autoImplicit false

/-- The power estimate for the unitary and the two ordinary caps bound
the twice-order graph of the error at the original dyadic price. -/
theorem error_power {c : Constants} {U : ℝ → Unitary completedHilbert completedHilbert}
    {K D p : ℝ} (hK : 1 ≤ K) (hD : 1 ≤ D) (hp : 0 ≤ p)
    (hU : UniformOrder (base c).F.energy U (2*p)) :
    ∃ C ≥ (0 : ℝ), ∀ L ≥ (1:ℝ), ∀ (j : ℕ) (v z : completedHilbert.E) {P : ℝ},
      ‖v‖ ≤ P → ‖z‖ ≤ 2*P → ShiftCap c (K*r j^(5/3 : ℝ)) v →
      ShiftCap c (D*r j^(5/3 : ℝ)) z →
      (base c).F.energy.graphBound (2*p) (U L v - z) (C*r j^((5/3 : ℝ)*(2*p))*P) := by
  obtain ⟨M, hM, hMap⟩ := hU
  let E := (base c).F.energy
  let q := 2*p
  let C := M*(1 + K)^q + 2*(1 + D)^q
  have hE : E.nonnegative := (freeOrbit (base c).F c.quantum).positive
  have hq : 0 ≤ q := mul_nonneg (by norm_num) hp
  have hK₀ := zero_le_one.trans hK
  have hD₀ := zero_le_one.trans hD
  refine ⟨C, by dsimp only [C]; positivity, fun L hL j v z P hv hz hvCap hzCap => ?_⟩
  let R := r j^(5/3 : ℝ)
  let W := r j^((5/3 : ℝ)*q)
  have hj₀ := zero_le_one.trans (r_one_le j)
  have hR : 1 ≤ R := Real.one_le_rpow (r_one_le j) (by norm_num)
  have hR₀ := zero_le_one.trans hR
  have hW : 0 ≤ W := Real.rpow_nonneg hj₀ _
  have hCapped {B : ℝ} (hB : 0 ≤ B) {w : completedHilbert.E}
      (hCap : ShiftCap c (B*R) w) : E.graphBound q w ((1 + B)^q * W * ‖w‖) := by
    obtain ⟨a, ha, haNorm⟩ := reached_wait_capped_power E hE (mul_nonneg hB hR₀) hq hCap
    have hScale : (1 + B*R)^q ≤ (1 + B)^q * W := calc
      _ ≤ ((1 + B)*R)^q := Real.rpow_le_rpow (by positivity) (by nlinarith only [hR]) hq
      _ = _ := by rw [Real.mul_rpow (by positivity) hR₀, show R^q = W from (Real.rpow_mul hj₀ _ _).symm]
    exact ⟨a, ha, haNorm.trans (mul_le_mul_of_nonneg_right hScale (norm_nonneg _))⟩
  obtain ⟨a, ha, haNorm⟩ := hCapped hK₀ hvCap
  obtain ⟨u, hu, huNorm⟩ := hMap L hL v a ha
  obtain ⟨b, hb, hbNorm⟩ := hCapped hD₀ hzCap
  change completedHilbert.E at b
  have haBudget : ‖a‖ ≤ (1 + K)^q * W * P :=
    haNorm.trans (mul_le_mul_of_nonneg_left hv (by positivity))
  have hbBudget : ‖b‖ ≤ (1 + D)^q * W * (2*P) :=
    hbNorm.trans (mul_le_mul_of_nonneg_left hz (by positivity))
  refine ⟨u - b, graphSub hu hb, (norm_sub_le _ _).trans ?_⟩
  calc
    _ ≤ M*((1 + K)^q * W * P) + (1 + D)^q * W * (2*P) :=
      add_le_add (huNorm.trans (mul_le_mul_of_nonneg_left haBudget hM)) hbBudget
    _ = C*W*P := by dsimp only [C]; ring

end QG.Scalar.Dynamics.Radiation.ShiftRows
