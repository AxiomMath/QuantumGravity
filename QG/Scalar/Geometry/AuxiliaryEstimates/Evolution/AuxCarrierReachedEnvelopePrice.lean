import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanAngularCompatibility
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedSpatialGradient
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierEnvelopeMultiplierPrices

/-! First envelope derivatives under the ordinary gradient price and
the exact angular compatibility of the reached configuration. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private envelopeDerivative envelopeDerivative_space from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedJets

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2800000 in
/-- The spatial envelope derivative costs ε times the ordinary gradient.
The unscaled angular derivative costs the reached longitudinal rate,
ordinary longitudinal gradient, and entrance discrepancy divided by Q. -/
theorem carrierReached_envelopePrice_of_ordinary_gradient
    (s n : ℕ) (hs : 1 ≤ s) {ε Q : ℝ} (hε : 0 < ε) (hQ : 0 < Q)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
    (g₀ : ReducedComponent → CylinderL2) {B G R : ℝ}
    (hB : 0 ≤ B)
    (hComp : ∀ j, u (.inr (((2 : Axis).succ),j)) =
      cylinderCut n (g₀ j) + cylinderCutDerivative Q n 2 (u (.inl j)))
    (hRate : ∀ j θ x, ‖(cylinderCutReadout n 0 θ x (u (.inr (((2 : Axis).succ),j)))).re‖ ≤ G)
    (hTail : ∀ j θ x, ‖(evalMode 0 (phaseModeDerivative Q 2 (sourceDensity s (a j))) θ x).re -
      (cylinderCutReadout n 0 θ x (g₀ j)).re‖ ≤ R)
    (hOrd : ∀ j (i : Axis) θ x, ‖(evalMode 0
      (phaseModeDerivative 0 i (sourceDensity s (configurationSources s n a u j))) θ x).re‖ ≤ B) :
    let U := max (ε*B) ((G+B+R)/Q)
    0 ≤ U ∧
    (∀ j d θ x, ‖(evalMode 0 (cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some d)
      (sourceDensity s (configurationSources s n a u j))) θ x).re‖ ≤ U) ∧
    (ε⁻¹ ≤ Q → ε*B*Q ≤ 1 → G+B+R ≤ 1 → U*(ε⁻¹+|Q|) ≤ 2) := by
  intro U
  refine ⟨(mul_nonneg hε.le hB).trans (le_max_left _ _),?_,?_⟩
  · intro j d θ x
    let F := sourceDensity s (configurationSources s n a u j)
    induction d using Fin.cases with
    | zero =>
      have hEnv : cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some (0 : Index)) F =
          angularModeDerivative F := by
        ext l ξ
        simp [cylinderEnvelopeDifferentiated, cylinderEnvelopeEnergySymbol,
          cylinderEnvelopeSymbol, angularModeDerivative]
      change ‖(evalMode 0 (cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some (0 : Index)) F) θ x).re‖ ≤ U
      rw [hEnv]
      refine ((le_div_iff₀ hQ).mpr ?_).trans (le_max_right _ _)
      rw [mul_comm, ← Real.norm_of_nonneg hQ.le, ← norm_mul,
        carrierReachedMean_angular_compatibility s n hs Q θ x a u j (g₀ j) (hComp j)]
      exact (norm_sub_le _ _).trans
        ((add_le_add (hRate j θ x) ((norm_sub_le _ _).trans (add_le_add (hOrd j 2 θ x) (hTail j θ x)))).trans_eq (by ring))
    | succ i =>
      have hEnv : cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some i.succ) F =
          fun l ξ => (ε : ℂ) * phaseModeDerivative 0 i F l ξ :=
        (show _ = envelopeDerivative ε i.succ F by
          ext l ξ
          simp only [cylinderEnvelopeDifferentiated,Fin.prod_univ_one,envelopeDerivative]).trans
          (envelopeDerivative_space ε i F)
      change ‖(evalMode 0 (cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some i.succ) F) θ x).re‖ ≤ U
      rw [hEnv,evalMode_const_mul]
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,norm_mul,
        Real.norm_of_nonneg hε.le]
      exact (mul_le_mul_of_nonneg_left (hOrd j i θ x) hε.le).trans (le_max_left _ _)
  · intro hInv hSpace hAngle
    have hU : U ≤ Q⁻¹ := by
      rw [← one_div]
      exact max_le ((le_div_iff₀ hQ).mpr hSpace) (div_le_div_of_nonneg_right hAngle hQ.le)
    rw [abs_of_pos hQ]
    calc
      _ ≤ Q⁻¹ * (ε⁻¹+Q) := mul_le_mul_of_nonneg_right hU (by positivity)
      _ ≤ Q⁻¹ * (Q+Q) := mul_le_mul_of_nonneg_left (add_le_add hInv le_rfl) (inv_nonneg.mpr hQ.le)
      _ = 2 := by rw [mul_add,inv_mul_cancel₀ hQ.ne']; norm_num

end QG.Scalar.Geometry.AuxiliaryPrice
