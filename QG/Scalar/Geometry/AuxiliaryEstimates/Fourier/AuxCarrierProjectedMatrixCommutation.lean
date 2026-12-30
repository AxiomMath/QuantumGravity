import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderMatrixTime
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderEnvelopeCut

/-! Commuting a projected frequency multiplier with the undivided
matrix equation retains the original time and spatial blocks. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- The forcing of a commuted projected matrix equation contains the
spatial commutator with a positive sign and the time-block commutator
with a negative sign. This applies to every ordered rescaled envelope
jet because its multiplier commutes with the cut and shifted derivative. -/
theorem cylinderMatrixFlow_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : ℝ) (n : ℕ) (J : CylinderL2 →L[ℂ] CylinderL2)
    (hCut : ∀ x, J (cylinderCut n x) = cylinderCut n (J x))
    (hD : ∀ i x, J (cylinderCutDerivative Q n i x) = cylinderCutDerivative Q n i (J x))
    (K : Axis → ι → ι → ℝ) (A : Axis → ι → ι → CylinderL1) (B : ι → ι → CylinderL1)
    (u v f : ι → CylinderL2)
    (hflow : ∀ a, (∑ b, cylinderMatrixTimeBlock n B a b (v b)) =
      (∑ i, ∑ b, cylinderCut n (cylinderConvolution (A i a b)
        (cylinderCutDerivative Q n i (cylinderCut n (u b))))) +
      (∑ i, ∑ b, (K i a b : ℂ) • cylinderCutDerivative Q n i (u b)) + f a) (a : ι) :
    let C (p : CylinderL1) (x : CylinderL2) :=
      J (cylinderCut n (cylinderConvolution p x)) - cylinderCut n (cylinderConvolution p (J x))
    let g := J (f a) + (∑ i, ∑ b, C (A i a b) (cylinderCutDerivative Q n i (cylinderCut n (u b)))) -
      (∑ b, C (B a b) (cylinderCut n (v b)))
    (∑ b, cylinderMatrixTimeBlock n B a b (J (v b))) =
      (∑ i, ∑ b, cylinderCut n (cylinderConvolution (A i a b)
        (cylinderCutDerivative Q n i (cylinderCut n (J (u b)))))) +
      (∑ i, ∑ b, (K i a b : ℂ) • cylinderCutDerivative Q n i (J (u b))) + g := by
  intro C g
  have hTime (b : ι) :
      J (cylinderMatrixTimeBlock n B a b (v b)) =
        cylinderMatrixTimeBlock n B a b (J (v b)) + C (B a b) (cylinderCut n (v b)) := by
    simp only [cylinderMatrixTimeBlock, add_apply, map_add]
    have hp : J (cylinderTimePerturbation n (B a b) (v b)) =
        cylinderTimePerturbation n (B a b) (J (v b)) + C (B a b) (cylinderCut n (v b)) := by
      change J (cylinderCut n (cylinderConvolution (B a b) (cylinderCut n (v b)))) =
        cylinderCut n (cylinderConvolution (B a b) (cylinderCut n (J (v b)))) +
          (J (cylinderCut n (cylinderConvolution (B a b) (cylinderCut n (v b)))) -
            cylinderCut n (cylinderConvolution (B a b) (J (cylinderCut n (v b)))))
      rw [hCut (v b)]
      abel
    rw [hp]
    split <;> simp only [one_apply_eq_self, zero_apply, map_zero, zero_add, add_assoc]
  have hSpace (i : Axis) (b : ι) :
      J (cylinderCut n (cylinderConvolution (A i a b)
        (cylinderCutDerivative Q n i (cylinderCut n (u b))))) =
      cylinderCut n (cylinderConvolution (A i a b) (cylinderCutDerivative Q n i (cylinderCut n (J (u b))))) +
        C (A i a b) (cylinderCutDerivative Q n i (cylinderCut n (u b))) := by
    dsimp [C]
    rw [hD, hCut (u b)]
    abel
  have h := congrArg J (hflow a)
  simp only [map_sum, map_add, map_smul, hTime, hSpace, hD, Finset.sum_add_distrib] at h
  calc
    _ = ((∑ b, cylinderMatrixTimeBlock n B a b (J (v b))) + (∑ b, C (B a b) (cylinderCut n (v b)))) -
        (∑ b, C (B a b) (cylinderCut n (v b))) := by abel
    _ = _ := by rw [h]; dsimp [g]; abel

end QG.Scalar.Geometry.AuxiliaryPrice
