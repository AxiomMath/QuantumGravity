import QG.Scalar.Measurements.Stations.Optics.StationLowConformal
import QG.Scalar.Measurements.Stations.Rays.StationPolarConformal

/-! Transfer joint low and high bounds through the conformal change of coordinates. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The same product of the rate and coefficient bounds controls all regular terms. -/
theorem StationProbeChart.jointConformal {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {z : Label} {τ b : ℝ}
    {P : SeedDiamondRawInputs e z τ b} {Q : QuotientPoint → QuotientPoint}
    {u v : QuotientPoint → ℝ} (h : StationProbeChart P b 0 Q u v)
    {M C : ℝ} (hM : 1 ≤ M) (hC : 1 ≤ C)
    (p : QuotientPoint) (ht : 0 ≤ p.1) (hd : p.1+p.2 ≤ b) (hr : 0 < p.2)
    (hρ : ‖stationPolarRho Q p‖ ≤ M)
    (hκ : ‖-(stationPolarRho Q p * stationPolarKappa Q p)‖ ≤ M)
    (h₀ : |seedMonopolePotential P (Q p) + 2 * P.fields.k (Q p) / (Q p).2^2| ≤ C)
    (h₁ : |seedMasterPolarPotential P 2 (Q p) 1 1 + 12 * P.fields.k (Q p) / (Q p).2^2| ≤ C)
    (hHigh : ∀ a ≥ (6:ℝ), ‖seedMasterPolarConnection P a (Q p)‖ ≤ C/a ∧
      ‖seedMasterPolarPotential P a (Q p) +
        (a * P.fields.k (Q p)/(Q p).2^2) • (1:Block2)‖ ≤ C) :
    (∀ j : ModeIndex, j.degree < 2 → let n := (order true j : ℝ)
      |stationLowPotential P Q j p - n*(n+1)*(1+p.2^2*u p)/p.2^2| ≤ M*C) ∧
    (∀ a ≥ (6:ℝ), ‖stationPolarConnection P Q a p‖ ≤ M*C/a ∧
      ‖stationPolarPotential P Q a p -
        (a*(1+p.2^2*u p)/p.2^2) • (1:Block2)‖ ≤ M*C) := by
  obtain ⟨_, _, _, _, _, _, _, hAngle⟩ := h.nullRates ht hd hr
  let rate := -(stationPolarRho Q p * stationPolarKappa Q p)
  let physicalPole (a : ℝ) := a * P.fields.k (Q p) / (Q p).2^2
  let conformalPole (a : ℝ) := a * (1+p.2^2*u p) / p.2^2
  have hCancel (a : ℝ) : rate * physicalPole a = -conformalPole a := by
    have hPole : conformalPole a =
        (stationPolarRho Q p * stationPolarKappa Q p) * physicalPole a := by
      dsimp only [conformalPole, physicalPole]
      rw [mul_div_assoc, hAngle]
      ring
    rw [hPole]
    exact neg_mul _ _
  have hScalar (W a : ℝ) (hW : |W + physicalPole a| ≤ C) :
      |rate * W - conformalPole a| ≤ M*C := by
    have hEq : rate * W - conformalPole a = rate * (W + physicalPole a) := by
      rw [mul_add, hCancel, sub_eq_add_neg]
    rw [hEq, abs_mul]
    have hRate : |rate| ≤ M := by simpa only [Real.norm_eq_abs] using hκ
    exact (mul_le_mul_of_nonneg_left hW (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hRate (zero_le_one.trans hC))
  constructor
  · intro j hj n
    by_cases hDegree : j.degree = 0
    · have hn : n*(n+1) = 2 := by norm_num [n, order, hDegree]
      rw [hn, stationLowPotential, ite_eq_left hDegree]
      exact hScalar _ 2 h₀
    · have hOne : j.degree = 1 := by omega
      have hn : n*(n+1) = 12 := by norm_num [n, order, hOne]
      rw [hn, stationLowPotential, ite_eq_right hDegree]
      exact hScalar _ 12 h₁
  · intro a ha
    obtain ⟨hA, hZ⟩ := hHigh a ha
    constructor
    · rw [stationPolarConnection, norm_smul, mul_div_assoc]
      exact mul_le_mul hρ hA (norm_nonneg _) (zero_le_one.trans hM)
    · have hEq :
          rate • (seedMasterPolarPotential P a (Q p) + physicalPole a • (1:Block2)) =
          rate • seedMasterPolarPotential P a (Q p) - conformalPole a • (1:Block2) := by
        simp only [smul_add, smul_smul, hCancel, neg_smul, sub_eq_add_neg]
      change ‖rate • seedMasterPolarPotential P a (Q p) - conformalPole a • (1:Block2)‖ ≤ M*C
      rw [← hEq, norm_smul]
      exact mul_le_mul hκ hZ (norm_nonneg _) (zero_le_one.trans hM)

end QG.Scalar.Measurements.Stations
