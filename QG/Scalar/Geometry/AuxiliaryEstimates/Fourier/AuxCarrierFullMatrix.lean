import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedMatrix
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCutoffStability

/-! The reached symmetric carrier system with configuration and all rate
columns in one block. In relative energy the configuration can then pay
the analytic coefficient difference together with the rates. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cylinderCut_matrixRow_eq from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCutoffStability

/-- Lift a rate matrix diagonally over the physical tensor and scalar
components, with zero coefficients in the configuration rows. -/
def carrierRateBlock {E : Type*} [Zero E] (A : Index → Index → E) :
    ReducedState → ReducedState → E
  | .inr (b,j), .inr (k,l) => if l = j then A b k else 0
  | _, _ => 0

theorem carrierRateBlock_symm {E : Type*} [Zero E] {A : Index → Index → E}
    (hA : ∀ b k, A b k = A k b) (a b : ReducedState) :
    carrierRateBlock A a b = carrierRateBlock A b a := by
  rcases a with j | ⟨i,j⟩ <;> rcases b with l | ⟨k,l⟩
  · rfl
  · rfl
  · rfl
  · by_cases h : l = j
    · subst l
      simpa [carrierRateBlock] using hA i k
    · simp [carrierRateBlock, h, Ne.symm h]

private theorem cylinderMatrixTimeBlock_carrierRateBlock_inl (n : ℕ) (B : Index → Index → CylinderL1)
    (v : CylinderReducedState) (j : ReducedComponent) :
    ∑ k, cylinderMatrixTimeBlock n (carrierRateBlock B) (.inl j) k (v k) = v (.inl j) := by
  simp only [cylinderMatrixTimeBlock, show ∀ k, carrierRateBlock B (.inl j) k = 0 from fun _ => rfl,
    map_zero, add_zero]
  rw [Finset.sum_eq_single (.inl j)]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

private theorem cylinderMatrixTimeBlock_carrierRateBlock_inr (n : ℕ) (B : Index → Index → CylinderL1)
    (v : CylinderReducedState) (b : Index) (j : ReducedComponent) :
    ∑ k, cylinderMatrixTimeBlock n (carrierRateBlock B) (.inr (b,j)) k (v k) =
      ∑ k : Index, cylinderMatrixTimeBlock n B b k (v (.inr (k,j))) := by
  have hTerm (k : Index) (l : ReducedComponent) :
      cylinderMatrixTimeBlock n (carrierRateBlock B) (.inr (b,j)) (.inr (k,l)) (v (.inr (k,l))) =
        if l = j then cylinderMatrixTimeBlock n B b k (v (.inr (k,j))) else 0 := by
    by_cases h : l = j
    · subst l
      simp [cylinderMatrixTimeBlock, carrierRateBlock]
    · have hn : (b,j) ≠ (k,l) := fun e => h (congrArg Prod.snd e).symm
      simp [cylinderMatrixTimeBlock, carrierRateBlock, h, hn]
  have hZero (l : ReducedComponent) :
      cylinderMatrixTimeBlock n (carrierRateBlock B) (.inr (b,j)) (.inl l) (v (.inl l)) = 0 := by
    simp [cylinderMatrixTimeBlock, carrierRateBlock]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [hZero, Finset.sum_const_zero, zero_add, hTerm, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

private theorem cylinderMatrixRow_carrierRateBlock_inl (K : Axis → Index → Index → ℝ)
    (A : Axis → Index → Index → CylinderL1)
    (D : Axis → ReducedState → CylinderL2) (j : ReducedComponent) :
    cylinderMatrixRow (fun i => carrierRateBlock (K i)) (fun i => carrierRateBlock (A i))
      D (.inl j) = 0 := by
  simp [cylinderMatrixRow, show ∀ (i : Axis) (k : ReducedState),
    carrierRateBlock (K i) (.inl j) k = 0 from fun _ _ => rfl,
    show ∀ (i : Axis) (k : ReducedState),
    carrierRateBlock (A i) (.inl j) k = 0 from fun _ _ => rfl]

private theorem cylinderMatrixRow_carrierRateBlock_inr (K : Axis → Index → Index → ℝ)
    (A : Axis → Index → Index → CylinderL1)
    (D : Axis → ReducedState → CylinderL2) (b : Index) (j : ReducedComponent) :
    cylinderMatrixRow (fun i => carrierRateBlock (K i)) (fun i => carrierRateBlock (A i))
      D (.inr (b,j)) =
      cylinderMatrixRow K A (fun i k => D i (.inr (k,j))) b := by
  have hTerm (i : Axis) (k : Index) (l : ReducedComponent) :
      ((carrierRateBlock (K i) (.inr (b,j)) (.inr (k,l)) : ℝ) : ℂ) • D i (.inr (k,l)) +
        cylinderConvolution (carrierRateBlock (A i) (.inr (b,j)) (.inr (k,l))) (D i (.inr (k,l))) =
        if l = j then (K i b k : ℂ) • D i (.inr (k,j)) +
          cylinderConvolution (A i b k) (D i (.inr (k,j))) else 0 := by
    by_cases h : l = j
    · subst l
      simp [carrierRateBlock]
    · simp [carrierRateBlock, h]
  unfold cylinderMatrixRow
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hZero (l : ReducedComponent) :
      ((carrierRateBlock (K i) (.inr (b,j)) (.inl l) : ℝ) : ℂ) • D i (.inl l) +
        cylinderConvolution (carrierRateBlock (A i) (.inr (b,j)) (.inl l)) (D i (.inl l)) = 0 := by
    simp [carrierRateBlock]
  simp only [hZero, Finset.sum_const_zero, zero_add, hTerm, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- The uncompressed forcing of the full symmetric reduced system.
On configurations it is the corresponding time derivative. On rates it
is the original quadratic acceleration in the time-rate row. -/
def cylinderCarrierFullForcing {c : Constants} (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) (s n : ℕ) (a : ReducedComponent → HarmonicLp 1)
    (u : CylinderReducedState) : CylinderReducedState
  | .inl j => u (.inr (0,j))
  | .inr (b,j) => if b = 0 then
      ∑ k : ReducedRate, ∑ l : ReducedRate,
        let d := accelerationToCylinder s (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l))
        (reducedQuadratic c 0 j k l : ℂ) • d + cylinderConvolution
          (normalizedCylinderCoefficient s
            (undividedCoefficientTail P M s (configurationSources s n a u) (.inr (j,k,l)))) d
    else 0

set_option maxHeartbeats 1800000 in
/-- The exact cutoff field satisfies the projected full undivided matrix
equation. Both the configuration increment and every derivative are in
the same energy space. -/
theorem cylinderCompressedField_eq_fullMatrix {c : Constants} (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) (s n : ℕ) (Q : ℝ) (a : ReducedComponent → HarmonicLp 1)
    (u : CylinderReducedState) (hCut : ∀ k, cylinderCut n (u k) = u k)
    (hMass : ‖cylinderMassSource M s (configurationSources s n a u)‖ < 1)
    (hSymm : ∀ b k, cylinderUndividedTimeTail P M s (configurationSources s n a u) b k =
      cylinderUndividedTimeTail P M s (configurationSources s n a u) k b)
    (b : ReducedState) :
    let z := configurationSources s n a u
    let B := carrierRateBlock (cylinderUndividedTimeTail P M s z)
    let A := fun i => carrierRateBlock (cylinderUndividedSpaceTail P M s z i)
    let K := fun i => carrierRateBlock (cylinderUndividedSpaceFlat i)
    let v := cylinderCompressedField P M s n Q a u
    (∑ k, cylinderMatrixTimeBlock n B b k (v k)) =
      cylinderCut n (cylinderMatrixRow K A (fun i k => cylinderCutDerivative Q n i (u k)) b +
        cylinderCarrierFullForcing P M s n a u b) := by
  intro z B A K v
  rcases b with j | ⟨b,j⟩
  · rw [cylinderMatrixTimeBlock_carrierRateBlock_inl, cylinderMatrixRow_carrierRateBlock_inl, zero_add]
    exact (hCut (.inr (0,j))).symm
  · rw [cylinderMatrixTimeBlock_carrierRateBlock_inr, cylinderMatrixRow_carrierRateBlock_inr, map_add,
      cylinderCut_matrixRow_eq Q n _ _ (fun k => u (.inr (k,j))) (fun k => hCut _) b]
    have h := cylinderCompressedField_eq_undividedMatrix P M s n Q a u j hMass hSymm b
    by_cases hb : b = 0 <;> simpa [cylinderCarrierFullForcing, hb] using h

end QG.Scalar.Geometry.AuxiliaryPrice
