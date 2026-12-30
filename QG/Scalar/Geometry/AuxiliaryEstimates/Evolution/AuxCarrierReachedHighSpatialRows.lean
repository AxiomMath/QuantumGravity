import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighTimeRows
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighShiftedJet

/-! The physical high-low price for the exact projected spatial rows.
The shifted rate consumes the 44th envelope derivative. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 3000
set_option maxHeartbeats 800000

open private cylinderCutDerivative_cut_input from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedMatrix

/-- Apply the order-44 commutator to the actual lifted spatial rate.
The high rate endpoint costs `ε⁻¹ + |Q|` times the undifferentiated
order-44 rate norm. The low endpoint is the physical shifted-rate
supremum. The price is uniform in cutoff and carrier. -/
theorem exists_norm_cylinderUndividedSpaceCommSum_orderFortyFour_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Q : ℝ) (n : ℕ) (A : Axis → Index → Index → CylinderL1)
      (w : Index → CylinderL2) {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ {E : ℝ} (A₁ A₁₀ V₀ : Axis → ℝ),
      0 ≤ E → (∀ i, 0 ≤ A₁ i) → (∀ i, 0 ≤ A₁₀ i) → (∀ i, 0 ≤ V₀ i) →
      (∀ k, eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => cylinderCut n (w k) (l,ξ))) 2
        phaseFrequencyMeasure ≤ ENNReal.ofReal E) →
      (∀ i b k a θ x, ‖(evalMode 0 (cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some a)
        (fun l ξ => A i b k (l,ξ))) θ x).re‖ ≤ A₁ i) →
      (∀ i k θ x, ‖(evalMode 0 (fun l ξ => cylinderCutDerivative Q n i (w k) (l,ξ)) θ x).re‖ ≤ V₀ i) →
      (∀ i b k, ModeConjugateSymmetric (fun l ξ => A i b k (l,ξ))) →
      (∀ i k, ModeConjugateSymmetric (fun l ξ => cylinderCutDerivative Q n i (w k) (l,ξ))) →
      (∀ i b k, eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => A i b k (l,ξ))) 2 phaseFrequencyMeasure ≤
        ENNReal.ofReal (A₁₀ i)) →
      ∀ (I : Fin 44 → Option Index) (b : Index),
      let J := cylinderRescaledCutJet ε I n
      let comm (p : CylinderL1) (x : CylinderL2) :=
        J (cylinderCut n (cylinderConvolution p x)) - cylinderCut n (cylinderConvolution p (J x))
      ‖∑ i, ∑ k, comm (A i b k) (cylinderCutDerivative Q n i (cylinderCut n (w k)))‖ ≤
        K * ∑ i, (A₁ i * ((ε⁻¹ + |Q|) * E) + A₁₀ i * V₀ i) := by
  obtain ⟨K,hK,hRow⟩ := exists_norm_cylinderUndividedTimeCommSum_orderFortyFour_le
  refine ⟨K,hK,?_⟩
  intro Q n A w ε hε hε₁ E A₁ A₁₀ V₀ hE hA₁ hA₁₀ hV₀ hw hAlow hVlow hAr hVr hAhigh I b J comm
  let v (i : Axis) (k : Index) := cylinderCutDerivative Q n i (w k)
  have hProj (i : Axis) (k : Index) : cylinderCut n (v i k) = v i k := cylinderCut_cutDerivative Q n i _
  have hHigh (i : Axis) : cylinderRescaledCutJetMax ε n 43 (v i) ≤ (ε⁻¹ + |Q|) * E :=
    Finset.sup'_le _ _ fun p _ => norm_cylinderRescaledCutJet_fortyThree_shifted_le hε Q n i p.2
      (w p.1) hE (hw p.1)
  have hh (i : Axis) : ‖∑ k, comm (A i b k)
      (cylinderCutDerivative Q n i (cylinderCut n (w k)))‖ ≤
      K * (A₁ i * ((ε⁻¹ + |Q|) * E) + A₁₀ i * V₀ i) := by
    have hEq (k : Index) : cylinderCutDerivative Q n i (cylinderCut n (w k)) =
        cylinderCut n (v i k) := by rw [cylinderCutDerivative_cut_input,hProj]
    simp only [hEq]
    exact hRow n (A i) (v i) hε hε₁ (hA₁ i) (hA₁₀ i) (hV₀ i) (hHigh i) (hAlow i)
      (fun k θ x => by simpa only [hProj] using hVlow i k θ x) (hAr i)
      (fun k => by simpa only [hProj] using hVr i k) (hAhigh i) I b
  exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hh i)).trans_eq
    (Finset.mul_sum ..).symm

end QG.Scalar.Geometry.AuxiliaryPrice
