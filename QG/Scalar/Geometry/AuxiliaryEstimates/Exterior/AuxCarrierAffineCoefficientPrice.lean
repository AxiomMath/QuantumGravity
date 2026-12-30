import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenUndividedCoefficients
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierFullResidualPrice
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighNorms

/-! Multiplier prices on the affine chart use weighted Fourier L¹ for the
stationary entrance and cylindrical L² for the evolving increment. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private exists_cylinderRescaledL1Price_two_le from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierFullResidualPrice
open private carrierRescaledNorm_order_mono from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierAccelerationPrice

private theorem cylinderRescaledL1Price_add_le (ε : ℝ) (r : ℕ) (A B : CylinderL1) :
    cylinderRescaledL1Price ε r (A + B) ≤
      cylinderRescaledL1Price ε r A + cylinderRescaledL1Price ε r B := by
  let W (C : CylinderL1) := cylinderRescaledMode ε r (fun l ξ => C (l, ξ))
  have he : W (A + B) =ᵐ[phaseFrequencyMeasure] W A + W B :=
    (Lp.coeFn_add A B).mono fun p hp => by
      change (A + B) p = A p + B p at hp
      simp only [W, cylinderRescaledMode, hp, Pi.add_apply, Prod.mk.eta, mul_add]
  unfold cylinderRescaledL1Price
  rw [← mul_add, show eLpNorm (W (A + B)) 1 phaseFrequencyMeasure = _ from eLpNorm_congr_ae he]
  exact mul_le_mul' le_rfl (eLpNorm_add_le le_rfl)

private theorem eLpNorm_rescaledL1_order_mono (ε : ℝ) {r r' : ℕ} (h : r ≤ r')
    (C : CylinderL1) :
    eLpNorm (cylinderRescaledMode ε r (fun l ξ => C (l, ξ))) 1 phaseFrequencyMeasure ≤
      eLpNorm (cylinderRescaledMode ε r' (fun l ξ => C (l, ξ))) 1 phaseFrequencyMeasure := by
  refine eLpNorm_mono_ae ((cylinderRescaledMode_measurable ε r
    (f := fun l ξ => C (l, ξ)) (fun l => (Lp.stronglyMeasurable C).measurable.comp
      (measurable_const.prodMk measurable_id))).aestronglyMeasurable) ?_
  filter_upwards [] with p
  let W : ℝ := 1 + (p.1 : ℝ)^2 + ε^2 * ‖p.2‖^2
  have hW : 1 ≤ W := by
    dsimp only [W]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  change ‖(↑(W^r) : ℂ) * C p‖ ≤ ‖(↑(W^r') : ℂ) * C p‖
  simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (pow_nonneg (zero_le_one.trans hW) _)] using
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hW h) (norm_nonneg (C p))

theorem carrierReachedConfigurationHigh_mono_order (ε : ℝ) {m m' : ℕ} (hm : m ≤ m')
    (n : ℕ) (u : CylinderReducedState) :
    carrierReachedConfigurationHigh ε m n u ≤ carrierReachedConfigurationHigh ε m' n u := by
  unfold carrierReachedConfigurationHigh
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  apply enorm_le_iff_norm_le.mp
  rw [enorm_cylinderCutRescaledWeight_eq_projected, ← ofReal_norm]
  exact (carrierRescaledNorm_order_mono ε hm _).trans
    (carrierReachedConfigurationHigh_bounds ε m' n u j)

set_option maxRecDepth 4500 in
set_option maxHeartbeats 3500000 in
theorem exists_cylinderUndividedCoefficient_affine_multiplier_prices {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) :
    ∃ δ K : ℝ≥0∞, 0 < δ ∧ K < ∞ ∧
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (s n : ℕ) (a : ReducedComponent → HarmonicLp 1)
      (u : CylinderReducedState) {h h₀ : ℝ≥0∞}, h ≤ δ → h₀ ≤ h →
    let Z := configurationSources s n a u
    P.Fits s Z → M.Fits s Z → P.Fits s a → M.Fits s a →
    (∀ j, ModeConjugateSymmetric (sourceDensity s (Z j))) →
    (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
    (∀ t x, let z j := (evalMode 0 (sourceDensity s (Z j)) t x).re
      (∀ k, z ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) ∧
      z ∈ eball (0 : ReducedComponent → ℝ) M.radius) →
    (∀ t x, let z j := (evalMode 0 (sourceDensity s (a j)) t x).re
      (∀ k, z ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) ∧
      z ∈ eball (0 : ReducedComponent → ℝ) M.radius) →
    (∀ j, modeSourceNorm 0 1 (sourceDensity s (Z j)) ≤ h) →
    (∀ j, modeSourceNorm 8 1 (sourceDensity s (a j)) ≤ h₀) →
    ∀ q, cylinderRescaledL1Price ε 2 (cylinderUndividedCoefficient P M s Z q) ≤
      ENNReal.ofReal (ε ^ (-3/2 : ℝ)) *
        (K * (h₀ + ENNReal.ofReal (carrierReachedConfigurationHigh ε 5 n u))) := by
  classical
  choose d L hd hL hEach using fun q => exists_carrierUndividedCoefficient_frozen_split P M q 4
  obtain ⟨J,hJ,hL1⟩ := exists_cylinderRescaledL1Price_two_le
  let δ := Finset.univ.inf' Finset.univ_nonempty d
  let H := ∑ q, L q
  let K := (4 + J) * H
  have hδ : 0 < δ := (Finset.lt_inf'_iff _).2 fun q _ => hd q
  have hH : H < ∞ := ENNReal.sum_lt_top.mpr fun q _ => hL q
  have hK : K < ∞ := ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨by norm_num, hJ⟩) hH
  refine ⟨δ,K,hδ,hK,?_⟩
  intro ε hε hε₁ s n a u h h₀ hh hh₀ Z hP hM hPa hMa hZr har hZball haball hLow hFixed q
  have hD : h ≤ d q := hh.trans (Finset.inf'_le _ (Finset.mem_univ q))
  have hKq : L q ≤ H := Finset.single_le_sum (f := L) (fun _ _ => zero_le) (Finset.mem_univ q)
  obtain ⟨_,hF,hInc⟩ := hEach q (show |ε| ≤ 1 by rwa [abs_of_pos hε]) s n a u hD hh₀
    hP hM hPa hMa hZr har hZball haball hLow hFixed
  let C := cylinderUndividedCoefficient P M s Z q
  let C₀ := cylinderUndividedCoefficient P M s a q
  let E := ENNReal.ofReal (ε ^ (-3/2 : ℝ))
  let U := ENNReal.ofReal (carrierReachedConfigurationHigh ε 5 n u)
  have hE : 1 ≤ E := by
    apply ENNReal.one_le_ofReal.mpr
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num : (-3/2 : ℝ) ≤ 0)
  have hBase : cylinderRescaledL1Price ε 2 C₀ ≤ 4 * (H * h₀) := by
    unfold cylinderRescaledL1Price
    rw [show ENNReal.ofReal ((2 : ℝ)^2) = (4 : ℝ≥0∞) by norm_num]
    exact mul_le_mul' le_rfl ((eLpNorm_rescaledL1_order_mono ε (by decide : 2 ≤ 4) C₀).trans
      (hF.trans (mul_le_mul' hKq le_rfl)))
  have hInc' : cylinderRescaledL1Price ε 2 (C - C₀) ≤ J * E * (H * U) :=
    (hL1 hε _).trans (mul_le_mul' le_rfl (hInc.trans (mul_le_mul' hKq
      (ENNReal.ofReal_le_ofReal (carrierReachedConfigurationHigh_mono_order ε (by decide) n u)))))
  calc
    cylinderRescaledL1Price ε 2 C ≤
        cylinderRescaledL1Price ε 2 C₀ + cylinderRescaledL1Price ε 2 (C - C₀) := by
      simpa only [add_sub_cancel] using cylinderRescaledL1Price_add_le ε 2 C₀ (C - C₀)
    _ ≤ 4 * (H * h₀) + J * E * (H * U) := add_le_add hBase hInc'
    _ ≤ E * (4 * (H * h₀)) + E * (J * (H * U)) := by
      rw [mul_left_comm E J]
      exact add_le_add (le_mul_of_one_le_left' hE) (by simp [mul_assoc])
    _ ≤ E * (K * (h₀ + U)) := by
      rw [← mul_add]
      refine mul_le_mul' le_rfl ?_
      rw [show K * (h₀ + U) = 4 * (H * (h₀ + U)) + J * (H * (h₀ + U)) by
        simp only [K, add_mul, mul_assoc]]
      exact add_le_add (mul_le_mul' le_rfl (mul_le_mul' le_rfl le_self_add))
        (mul_le_mul' le_rfl (mul_le_mul' le_rfl le_add_self))

end QG.Scalar.Geometry.AuxiliaryPrice
