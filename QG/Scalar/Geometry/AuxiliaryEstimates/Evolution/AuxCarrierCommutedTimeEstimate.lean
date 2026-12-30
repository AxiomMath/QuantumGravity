import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledCutJet
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderMatrixTime

/-! Coercive substitution for the actual compressed time block at the
lower order required by the top time commutator. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- Maximum commuted rate over all components and words of the given
order. The identity letter includes lower orders. -/
def cylinderRescaledCutJetMax (ε : ℝ) (n d : ℕ) (v : Index → CylinderL2) : ℝ :=
  Finset.univ.sup' ⟨(0,fun _ => none),Finset.mem_univ _⟩ fun
    p : Index × (Fin d → Option Index) => ‖cylinderRescaledCutJet ε p.2 n (v p.1)‖

theorem norm_cylinderRescaledCutJet_le_max (ε : ℝ) (n d : ℕ) (v : Index → CylinderL2)
    (I : Fin d → Option Index) (b : Index) :
    ‖cylinderRescaledCutJet ε I n (v b)‖ ≤ cylinderRescaledCutJetMax ε n d v :=
  Finset.le_sup' (fun p : Index × (Fin d → Option Index) =>
    ‖cylinderRescaledCutJet ε p.2 n (v p.1)‖) (Finset.mem_univ (b,I))

/-- At any word order, the compressed time equation controls the
commuted time rate from the commuted spatial and forcing rows. A tame
time-commutator price of size at most one fourth is absorbed at that same
order, so applying this estimate at order nine avoids a loss of the
tenth derivative in the outer energy. -/
theorem cylinderRescaledCutJetMax_of_timeBlock (ε : ℝ) (n d : ℕ)
    (B : Index → Index → CylinderL1) (v f : Index → CylinderL2)
    (hB : ∀ a, (∑ b, ‖B a b‖) ≤ 1/4)
    (hFlow : ∀ a, (∑ b, cylinderMatrixTimeBlock n B a b (v b)) = f a)
    {F R : ℝ}
    (hF : ∀ (I : Fin d → Option Index) a, ‖cylinderRescaledCutJet ε I n (f a)‖ ≤ F)
    (hR : ∀ (I : Fin d → Option Index) a,
      let J := cylinderRescaledCutJet ε I n
      ‖∑ b, (J (cylinderTimePerturbation n (B a b) (v b)) -
        cylinderTimePerturbation n (B a b) (J (v b)))‖ ≤
        (1/4 : ℝ) * cylinderRescaledCutJetMax ε n d v + R) :
    cylinderRescaledCutJetMax ε n d v ≤ 2 * (F + R) := by
  let N := cylinderRescaledCutJetMax ε n d v
  have hN : 0 ≤ N := (norm_nonneg _).trans (norm_cylinderRescaledCutJet_le_max ε n d v (fun _ => none) 0)
  suffices h : N ≤ F + (1/4 : ℝ) * N + ((1/4 : ℝ) * N + R) by linarith
  apply Finset.sup'_le
  intro p _
  let J := cylinderRescaledCutJet ε p.2 n
  let A (b : Index) := cylinderTimePerturbation n (B p.1 b)
  let C := ∑ b, (J (A b (v b)) - A b (J (v b)))
  have hDiag (b : Index) :
      (if p.1 = b then (1 : CylinderL2 →L[ℂ] CylinderL2) else 0) (v b) =
        if p.1 = b then v b else 0 := by
    by_cases h : p.1 = b <;> simp [h]
  have hEq := congrArg J (hFlow p.1)
  simp only [cylinderMatrixTimeBlock,add_apply,hDiag,Finset.sum_add_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,↓reduceIte,map_add,map_sum] at hEq
  have hRow : J (v p.1) + (∑ b, A b (J (v b))) + C = J (f p.1) := by
    dsimp only [C]
    rw [Finset.sum_sub_distrib]
    simpa only [A,add_assoc,add_sub_cancel] using hEq
  have hP : ‖∑ b, A b (J (v b))‖ ≤ (1/4 : ℝ) * N := calc
    _ ≤ ∑ b, ‖A b (J (v b))‖ := norm_sum_le _ _
    _ ≤ ∑ b, ‖B p.1 b‖ * N := Finset.sum_le_sum fun b _ =>
      ((A b).le_opNorm _).trans
        (mul_le_mul (cylinderTimePerturbation_norm_le n _) (norm_cylinderRescaledCutJet_le_max ε n d v p.2 b)
          (norm_nonneg _) (norm_nonneg _))
    _ = (∑ b, ‖B p.1 b‖) * N := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (hB p.1) hN
  have hR' : ‖C‖ ≤ (1/4 : ℝ) * N + R := hR p.2 p.1
  have hDecompose : J (v p.1) = J (f p.1) - (∑ b, A b (J (v b))) - C := by
    rw [← hRow]
    abel
  change ‖J (v p.1)‖ ≤ _
  rw [hDecompose]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (hF p.2 p.1) hP)) hR')

end QG.Scalar.Geometry.AuxiliaryPrice
