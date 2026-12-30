import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedRows
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderMatrixTime

/-! The exact undivided matrix on the reached projected rates. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

open private cylinder_ae_of_mode from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressedReadout
open private normL1_finite from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderReducedReadout

/-- Coefficient tails on the time block. The velocity keeps the mass
perturbation of the original compressed equation. -/
def cylinderUndividedTimeTail {c : Constants} (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) (s : ℕ) (a : ReducedComponent → HarmonicLp 1) (b k : Index) : CylinderL1 :=
  Fin.cases (Fin.cases (cylinderMassSource M s a) (fun _ => 0) k)
    (fun i => Fin.cases 0 (fun j => normalizedCylinderCoefficient s
      (undividedCoefficientTail P M s a (.inl (i,j.succ)))) k) b

/-- Coefficient tails on each symmetric principal matrix. Its lower
velocity column is the transpose of the upper gradient row. -/
def cylinderUndividedSpaceTail {c : Constants} (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) (s : ℕ) (a : ReducedComponent → HarmonicLp 1)
    (i : Axis) (b k : Index) : CylinderL1 :=
  Fin.cases (normalizedCylinderCoefficient s (undividedCoefficientTail P M s a (.inl (i,k))))
    (fun j => Fin.cases (normalizedCylinderCoefficient s
      (undividedCoefficientTail P M s a (.inl (i,j.succ)))) (fun _ => 0) k) b

/-- Flat symmetric principal matrix. -/
def cylinderUndividedSpaceFlat (i : Axis) (b k : Index) : ℝ :=
  Fin.cases (reducedPrincipal 0 i k)
    (fun j => Fin.cases (reducedPrincipal 0 i j.succ) (fun _ => 0) k) b

theorem cylinderUndividedSpaceTail_symm {c : Constants} (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) (s : ℕ) (a : ReducedComponent → HarmonicLp 1)
    (i : Axis) (b k : Index) :
    cylinderUndividedSpaceTail P M s a i b k = cylinderUndividedSpaceTail P M s a i k b := by
  induction b using Fin.cases <;> induction k using Fin.cases <;>
    simp only [cylinderUndividedSpaceTail, Fin.cases_zero, Fin.cases_succ]

theorem cylinderUndividedSpaceFlat_symm (i : Axis) (b k : Index) :
    cylinderUndividedSpaceFlat i b k = cylinderUndividedSpaceFlat i k b := by
  induction b using Fin.cases <;> induction k using Fin.cases <;>
    simp only [cylinderUndividedSpaceFlat, Fin.cases_zero, Fin.cases_succ]

/-- The common real configuration makes the spatial gradient block
symmetric as an operator density. -/
theorem cylinderUndividedTimeTail_symm {c : Constants} (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) (s : ℕ) {a : ReducedComponent → HarmonicLp 1}
    (ha : P.Fits s a) (hm : M.Fits s a) (z : ℝ → Space3 → ReducedComponent → ℝ)
    (hRead : ∀ θ x j, evalMode 0 (sourceDensity s (a j)) θ x = (z θ x j : ℂ))
    (hRad : ∀ θ x i, z θ x ∈ eball (0 : ReducedComponent → ℝ) (P.radius i))
    (hRadM : ∀ θ x, z θ x ∈ eball (0 : ReducedComponent → ℝ) M.radius)
    (hSymm : ∀ θ x, (reducedInverse (z θ x)).IsSymm) (b k : Index) :
    cylinderUndividedTimeTail P M s a b k = cylinderUndividedTimeTail P M s a k b := by
  induction b using Fin.cases <;> induction k using Fin.cases
  · rfl
  · rfl
  · rfl
  case succ.succ i j =>
    let F := undividedCoefficientTail P M s a (.inl (i,j.succ))
    let G := undividedCoefficientTail P M s a (.inl (j,i.succ))
    have hReadEq (θ : ℝ) (x : Space3) :
        evalMode 0 (sourceDensity s F) θ x = evalMode 0 (sourceDensity s G) θ x := by
      have hF := evalMode_undividedCoefficientTail P M s 0 θ x ha hm (z θ x) (hRead θ x)
        (.inl (i,j.succ)) (hRad θ x _) (hRadM θ x)
      have hG := evalMode_undividedCoefficientTail P M s 0 θ x ha hm (z θ x) (hRead θ x)
        (.inl (j,i.succ)) (hRad θ x _) (hRadM θ x)
      have hFlat : reducedPrincipal 0 i j.succ = reducedPrincipal 0 j i.succ := by
        simp only [reducedPrincipal_zero, Fin.succ_inj, eq_comm (a := j)]
      have hV : -reducedInverse (z θ x) 0 0 * reducedPrincipal (z θ x) i j.succ =
          -reducedInverse (z θ x) 0 0 * reducedPrincipal (z θ x) j i.succ := by
        simp only [reducedPrincipal, Fin.cases_succ, (hSymm θ x).apply i.succ j.succ]
      change (reducedPrincipal 0 i j.succ : ℂ) + evalMode 0 (sourceDensity s F) θ x = _ at hF
      change (reducedPrincipal 0 j i.succ : ℂ) + evalMode 0 (sourceDensity s G) θ x = _ at hG
      rw [hFlat] at hF
      apply add_left_cancel (a := (reducedPrincipal 0 j i.succ : ℂ))
      exact hF.trans ((congrArg (fun x : ℝ => (x : ℂ)) hV).trans hG.symm)
    have hEq := evalMode_injective_ae 0 (sourceDensity_measurable s F) (sourceDensity_measurable s G)
      (normL1_finite s F) (normL1_finite s G) hReadEq
    change normalizedCylinderCoefficient s F = normalizedCylinderCoefficient s G
    apply Lp.ext
    refine (normalizedCylinderCoefficient_ae s F).trans (EventuallyEq.trans ?_
      (normalizedCylinderCoefficient_ae s G).symm)
    exact (cylinder_ae_of_mode (sourceDensity_measurable s F) (sourceDensity_measurable s G) hEq).mono
      (fun p hp => congrArg (fun x : ℂ => (auxFourierNormalization : ℂ) * x) hp)

private theorem cylinderMatrixTimeBlock_apply (n : ℕ) (B : Index → Index → CylinderL1)
    (i b : Index) (v : CylinderL2) :
    cylinderMatrixTimeBlock n B i b v = (if i = b then v else 0) +
      cylinderCut n (cylinderConvolution (B i b) (cylinderCut n v)) := by
  change ((if i = b then 1 else 0) : CylinderL2 →L[ℂ] CylinderL2) v + _ = _
  split <;> rfl

private theorem cylinderCutDerivative_cut_input (Q : ℝ) (n : ℕ) (i : Axis) (y : CylinderL2) :
    cylinderCutDerivative Q n i (cylinderCut n y) = cylinderCutDerivative Q n i y := by
  apply Lp.ext
  filter_upwards [cylinderCutDerivative_ae Q n i (cylinderCut n y),
    cylinderCutDerivative_ae Q n i y, cylinderCut_ae n y] with p h₁ h₂ h₃
  classical
  by_cases hp : p ∈ cylinderCutSet n
  · simp only [h₁, h₂, h₃, Set.indicator_of_mem hp]
  · simp only [h₁, h₂, Set.indicator_of_notMem hp]

private theorem cylinderMatrixTimeBlock_zero_offDiag (n : ℕ) (B : Index → Index → CylinderL1)
    {i k : Index} (hik : i ≠ k) (hB : B i k = 0) (v : CylinderL2) :
    cylinderMatrixTimeBlock n B i k v = 0 := by
  rw [cylinderMatrixTimeBlock_apply, hB]
  simp only [hik, ite_false, map_zero, zero_apply, add_zero]

private theorem undividedMatrixGradientRow (n : ℕ) (Q : ℝ) (w v : Index → CylinderL2)
    (B : Index → Index → CylinderL1) (C : Axis → Index → Index → CylinderL1)
    (K : Axis → Index → Index → ℝ)
    (hv : ∀ i : Axis, v i.succ = cylinderCutDerivative Q n i (w 0))
    (hB : ∀ i : Axis, B i.succ 0 = 0)
    (hBC : ∀ i b : Axis, C i b.succ 0 = B b.succ i.succ)
    (hC : ∀ i b k : Axis, C i b.succ k.succ = 0)
    (hK : ∀ i b : Axis, K i b.succ 0 = if i = b then 1 else 0)
    (hKzero : ∀ i b k : Axis, K i b.succ k.succ = 0) (b : Axis) :
    (∑ k, cylinderMatrixTimeBlock n B b.succ k (v k)) =
      (∑ i : Axis, ∑ k : Index, cylinderCut n (cylinderConvolution (C i b.succ k)
        (cylinderCutDerivative Q n i (cylinderCut n (w k))))) +
      (∑ i : Axis, ∑ k : Index, (K i b.succ k : ℂ) • cylinderCutDerivative Q n i (w k)) := by
  let D (i : Axis) := cylinderCutDerivative Q n i
  let X (i : Axis) := cylinderCut n (cylinderConvolution (B b.succ i.succ) (D i (w 0)))
  have hTime : (∑ k, cylinderMatrixTimeBlock n B b.succ k (v k)) =
      D b (w 0) + ∑ i, X i := by
    rw [Fin.sum_univ_succ, cylinderMatrixTimeBlock_zero_offDiag n B (Fin.succ_ne_zero b) (hB b)]
    simp only [zero_add, cylinderMatrixTimeBlock_apply, Fin.succ_inj, hv,
      cylinderCut_cutDerivative, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, D, X]
  have hSpace (i : Axis) :
      (∑ k : Index, cylinderCut n (cylinderConvolution (C i b.succ k) (D i (w k)))) = X i := by
    rw [Fin.sum_univ_succ, hBC]
    simp only [hC, map_zero, zero_apply, Finset.sum_const_zero, add_zero, X]
  have hFlat (i : Axis) :
      (∑ k : Index, (K i b.succ k : ℂ) • D i (w k)) = if i = b then D b (w 0) else 0 := by
    rw [Fin.sum_univ_succ, hK]
    simp only [hKzero, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, add_zero]
    by_cases hi : i = b <;> simp only [hi, ite_true, ite_false, Complex.ofReal_one, Complex.ofReal_zero,
      one_smul, zero_smul]
  rw [hTime]
  simp only [cylinderCutDerivative_cut_input]
  change D b (w 0) + ∑ i, X i =
    (∑ i : Axis, ∑ k : Index, cylinderCut n (cylinderConvolution (C i b.succ k) (D i (w k)))) +
    (∑ i : Axis, ∑ k : Index, (K i b.succ k : ℂ) • D i (w k))
  simp only [hSpace, hFlat, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_comm]

set_option maxHeartbeats 2500000 in
/-- The actual attained rate satisfies the undivided symmetric matrix
system with a quadratic forcing confined to the velocity row. -/
theorem cylinderCompressedField_eq_undividedMatrix {c : Constants} (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) (s n : ℕ) (Q : ℝ) (a : ReducedComponent → HarmonicLp 1)
    (u : CylinderReducedState) (j : ReducedComponent)
    (hMass : ‖cylinderMassSource M s (configurationSources s n a u)‖ < 1)
    (hSymm : ∀ b k, cylinderUndividedTimeTail P M s (configurationSources s n a u) b k =
      cylinderUndividedTimeTail P M s (configurationSources s n a u) k b) (b : Index) :
    let A := configurationSources s n a u
    let w (k : Index) := u (.inr (k,j))
    let v (k : Index) := cylinderCompressedField P M s n Q a u (.inr (k,j))
    let B := cylinderUndividedTimeTail P M s A
    let C := cylinderUndividedSpaceTail P M s A
    let K := cylinderUndividedSpaceFlat
    let L (k l : ReducedRate) := accelerationToCylinder s (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l))
    let F := cylinderCut n (∑ k : ReducedRate, ∑ l : ReducedRate,
      ((reducedQuadratic c 0 j k l : ℂ) • L k l + cylinderConvolution
        (normalizedCylinderCoefficient s (undividedCoefficientTail P M s A (.inr (j,k,l)))) (L k l)))
    (∑ k, cylinderMatrixTimeBlock n B b k (v k)) =
      (∑ i : Axis, ∑ k : Index, cylinderCut n (cylinderConvolution (C i b k)
        (cylinderCutDerivative Q n i (cylinderCut n (w k))))) +
      (∑ i : Axis, ∑ k : Index, (K i b k : ℂ) • cylinderCutDerivative Q n i (w k)) +
      (if b = 0 then F else 0) := by
  intro A w v B C K L F
  induction b using Fin.cases with
  | zero =>
    have hB₀ : B 0 0 = cylinderMassSource M s A := rfl
    have hB₁ (k : Axis) : B 0 k.succ = 0 := rfl
    have hLeft : (∑ k, cylinderMatrixTimeBlock n B 0 k (v k)) =
        cylinderTimeBlock n (cylinderMassSource M s A) (v 0) := by
      rw [Fin.sum_univ_succ]
      have hOff (k : Axis) :
          cylinderMatrixTimeBlock n B 0 k.succ (v k.succ) = 0 :=
        cylinderMatrixTimeBlock_zero_offDiag n B (Fin.succ_ne_zero k).symm (hB₁ k) _
      simp only [hOff, Finset.sum_const_zero, add_zero, cylinderMatrixTimeBlock_apply,
        hB₀, ↓reduceIte, cylinderTimeBlock_apply]
    have hMassV : cylinderTimeBlock n (cylinderMassSource M s A) (v 0) =
        cylinderCut n (cylinderBeforeDivision P M s n Q a u j) :=
      (cylinderTimeBlock_inverse_projected n _ hMass _).2
    let D (i : Axis) (k : Index) := cylinderCutDerivative Q n i (w k)
    have hPrincipal (i : Axis) (k : Index) :
        cylinderCut n ((K i 0 k : ℂ) • D i k + cylinderConvolution (C i 0 k) (D i k)) =
          (K i 0 k : ℂ) • D i k + cylinderCut n (cylinderConvolution (C i 0 k) (D i k)) := by
      simp only [map_add, map_smul, D, cylinderCut_cutDerivative]
    have hBefore : cylinderCut n (cylinderBeforeDivision P M s n Q a u j) =
        cylinderCut n (∑ i : Axis, ∑ k : Index,
          ((K i 0 k : ℂ) • D i k + cylinderConvolution (C i 0 k) (D i k))) + F :=
      (congrArg (cylinderCut n) (cylinderBeforeDivision_eq_undividedRows P M s n Q a u j)).trans
        ((cylinderCut n).map_add _ _)
    rw [hLeft, hMassV, hBefore]
    simp only [map_sum, hPrincipal]
    simp only [Finset.sum_add_distrib, D, cylinderCutDerivative_cut_input, ↓reduceIte]
    exact congrArg (fun z : CylinderL2 => z + F) (add_comm _ _)
  | succ b =>
    have hv (i : Axis) : v i.succ = cylinderCutDerivative Q n i (w 0) := rfl
    have hB (i : Axis) : B i.succ 0 = 0 := rfl
    have hBC (i b : Axis) : C i b.succ 0 = B b.succ i.succ := hSymm i.succ b.succ
    have hC (i b k : Axis) : C i b.succ k.succ = 0 := rfl
    have hK (i b : Axis) : K i b.succ 0 = if i = b then 1 else 0 := by
      change reducedPrincipal 0 i b.succ = _
      rw [reducedPrincipal_zero]
      simp only [Fin.succ_inj, eq_comm (a := b)]
    have hKzero (i b k : Axis) : K i b.succ k.succ = 0 := rfl
    simpa only [Fin.succ_ne_zero, ite_false, add_zero] using
      undividedMatrixGradientRow n Q w v B C K hv hB hBC hC hK hKzero b

end QG.Scalar.Geometry.AuxiliaryPrice
