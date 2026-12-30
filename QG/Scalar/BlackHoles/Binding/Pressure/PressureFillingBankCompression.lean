import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingBalancedTrace
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! The diagonal and cross blocks of an operator on two Euclidean coordinate banks. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.PressureFillingBankCompression

open PressureFillingBalancedTrace (pairedOccupationMatrix)

variable {α β : Type*} [Fintype α] [Fintype β]

local notation "E" => EuclideanSpace ℂ
local notation "L2" => WithLp 2 (E α × E β)

private def split : E (α ⊕ β) ≃ₗᵢ[ℂ] L2 :=
  PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ => ℂ)

private def leftPart : E (α ⊕ β) →L[ℂ] E α :=
  (WithLp.fstL 2 ℂ (E α) (E β)).comp split.toContinuousLinearEquiv.toContinuousLinearMap

private def rightPart : E (α ⊕ β) →L[ℂ] E β :=
  (WithLp.sndL 2 ℂ (E α) (E β)).comp split.toContinuousLinearEquiv.toContinuousLinearMap

/-- Extend a vector by zero from the left coordinate bank. -/
def leftBank : E α →L[ℂ] E (α ⊕ β) :=
  split.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((WithLp.prodContinuousLinearEquiv 2 ℂ (E α) (E β)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℂ (E α) (E β)))

/-- Extend a vector by zero from the right coordinate bank. -/
def rightBank : E β →L[ℂ] E (α ⊕ β) :=
  split.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((WithLp.prodContinuousLinearEquiv 2 ℂ (E α) (E β)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℂ (E α) (E β)))

/-- The coordinates of the left zero extension. -/
theorem leftBank_apply (x : E α) (i : α ⊕ β) :
    leftBank x i = Sum.elim (fun a => x a) (fun _ => 0) i := by
  cases i <;> rfl

/-- The coordinates of the right zero extension. -/
theorem rightBank_apply (y : E β) (i : α ⊕ β) :
    rightBank y i = Sum.elim (fun _ => 0) (fun b => y b) i := by
  cases i <;> rfl

private theorem split_leftBank (x : E α) :
    (split : E (α ⊕ β) ≃ₗᵢ[ℂ] L2) (leftBank x) = WithLp.toLp 2 (x, 0) := by
  change split (split.symm (WithLp.toLp 2 (x, 0))) = _
  exact split.apply_symm_apply _

private theorem split_rightBank (y : E β) :
    (split : E (α ⊕ β) ≃ₗᵢ[ℂ] L2) (rightBank y) = WithLp.toLp 2 (0, y) := by
  change split (split.symm (WithLp.toLp 2 (0, y))) = _
  exact split.apply_symm_apply _

private theorem leftPart_apply (x : E (α ⊕ β)) (i : α) :
    leftPart x i = x (Sum.inl i) := rfl

private theorem rightPart_apply (x : E (α ⊕ β)) (i : β) :
    rightPart x i = x (Sum.inr i) := rfl

private theorem leftPart_leftBank (x : E α) :
    leftPart (leftBank (β := β) x) = x := by
  change (split (leftBank x) : L2).fst = x
  rw [split_leftBank]
  rfl

private theorem rightPart_leftBank (x : E α) :
    rightPart (leftBank (β := β) x) = 0 := by
  change (split (leftBank x) : L2).snd = 0
  rw [split_leftBank]
  rfl

private theorem leftPart_rightBank (y : E β) :
    leftPart (rightBank (α := α) y) = 0 := by
  change (split (rightBank y) : L2).fst = 0
  rw [split_rightBank]
  rfl

private theorem rightPart_rightBank (y : E β) :
    rightPart (rightBank (α := α) y) = y := by
  change (split (rightBank y) : L2).snd = y
  rw [split_rightBank]
  rfl

private theorem bank_recombine (x : E (α ⊕ β)) :
    leftBank (leftPart x) + rightBank (rightPart x) = x := by
  apply (split : E (α ⊕ β) ≃ₗᵢ[ℂ] L2).injective
  rw [map_add, split_leftBank, split_rightBank]
  change WithLp.toLp 2 ((split x : L2).fst, (0 : E β)) +
    WithLp.toLp 2 ((0 : E α), (split x : L2).snd) = split x
  apply WithLp.ofLp_injective
  ext <;> simp

private theorem norm_sq_parts (x : E (α ⊕ β)) :
    ‖x‖ ^ 2 = ‖leftPart x‖ ^ 2 + ‖rightPart x‖ ^ 2 := by
  rw [← (split : E (α ⊕ β) ≃ₗᵢ[ℂ] L2).norm_map x, WithLp.prod_norm_sq_eq_of_L2]
  rfl

private theorem leftPart_norm_le (x : E (α ⊕ β)) : ‖leftPart x‖ ≤ ‖x‖ := by
  rw [← (split : E (α ⊕ β) ≃ₗᵢ[ℂ] L2).norm_map x]
  exact WithLp.norm_fst_le (E α) (split x : L2)

private theorem rightPart_norm_le (x : E (α ⊕ β)) : ‖rightPart x‖ ≤ ‖x‖ := by
  rw [← (split : E (α ⊕ β) ≃ₗᵢ[ℂ] L2).norm_map x]
  exact WithLp.norm_snd_le (E α) (split x : L2)

/-- Zero extension from the left preserves the Euclidean norm. -/
theorem norm_leftBank (x : E α) : ‖leftBank (β := β) x‖ = ‖x‖ := by
  rw [← (split : E (α ⊕ β) ≃ₗᵢ[ℂ] L2).norm_map (leftBank x), split_leftBank]
  exact WithLp.norm_toLp_fst 2 (E α) (E β) x

/-- Zero extension from the right preserves the Euclidean norm. -/
theorem norm_rightBank (y : E β) : ‖rightBank (α := α) y‖ = ‖y‖ := by
  rw [← (split : E (α ⊕ β) ≃ₗᵢ[ℂ] L2).norm_map (rightBank y), split_rightBank]
  exact WithLp.norm_toLp_snd 2 (E α) (E β) y

private theorem inner_leftBank (x : E α) (z : E (α ⊕ β)) :
    ⟪leftBank x, z⟫_ℂ = ⟪x, leftPart z⟫_ℂ := by
  rw [← (split : E (α ⊕ β) ≃ₗᵢ[ℂ] L2).inner_map_map, split_leftBank, WithLp.prod_inner_apply]
  change ⟪x, leftPart z⟫_ℂ + ⟪(0 : E β), rightPart z⟫_ℂ = _
  simp

private theorem inner_rightBank (y : E β) (z : E (α ⊕ β)) :
    ⟪rightBank y, z⟫_ℂ = ⟪y, rightPart z⟫_ℂ := by
  rw [← (split : E (α ⊕ β) ≃ₗᵢ[ℂ] L2).inner_map_map, split_rightBank, WithLp.prod_inner_apply]
  change ⟪(0 : E α), leftPart z⟫_ℂ + ⟪y, rightPart z⟫_ℂ = _
  simp

/-- Retain the two diagonal blocks of the original operator. -/
def bankDiagonal (U : E (α ⊕ β) →L[ℂ] E (α ⊕ β)) :
    E (α ⊕ β) →L[ℂ] E (α ⊕ β) :=
  leftBank.comp (leftPart.comp (U.comp (leftBank.comp leftPart))) +
    rightBank.comp (rightPart.comp (U.comp (rightBank.comp rightPart)))

private theorem leftPart_diagonal (U : E (α ⊕ β) →L[ℂ] E (α ⊕ β)) (x : E (α ⊕ β)) :
    leftPart (bankDiagonal U x) = leftPart (U (leftBank (leftPart x))) := by
  simp only [bankDiagonal, add_apply, ContinuousLinearMap.comp_apply, map_add,
    leftPart_leftBank, leftPart_rightBank, add_zero]

private theorem rightPart_diagonal (U : E (α ⊕ β) →L[ℂ] E (α ⊕ β)) (x : E (α ⊕ β)) :
    rightPart (bankDiagonal U x) = rightPart (U (rightBank (rightPart x))) := by
  simp only [bankDiagonal, add_apply, ContinuousLinearMap.comp_apply, map_add,
    rightPart_leftBank, rightPart_rightBank, zero_add]

/-- Compression to the two diagonal blocks preserves the contraction bound. -/
theorem bankDiagonal_contraction (U : E (α ⊕ β) →L[ℂ] E (α ⊕ β)) (hU : ‖U‖ ≤ 1) :
    ‖bankDiagonal U‖ ≤ 1 := by
  refine (bankDiagonal U).opNorm_le_bound zero_le_one fun x => ?_
  rw [one_mul]
  have hL : ‖leftPart (bankDiagonal U x)‖ ≤ ‖leftPart x‖ := by
    rw [leftPart_diagonal]
    exact (leftPart_norm_le _).trans
      ((U.le_of_opNorm_le hU _).trans_eq (by rw [one_mul, norm_leftBank]))
  have hR : ‖rightPart (bankDiagonal U x)‖ ≤ ‖rightPart x‖ := by
    rw [rightPart_diagonal]
    exact (rightPart_norm_le _).trans
      ((U.le_of_opNorm_le hU _).trans_eq (by rw [one_mul, norm_rightBank]))
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_parts (bankDiagonal U x), norm_sq_parts x]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hL _) (pow_le_pow_left₀ (norm_nonneg _) hR _)

private theorem leftPart_cross (U : E (α ⊕ β) →L[ℂ] E (α ⊕ β)) (x : E (α ⊕ β)) :
    leftPart ((U - bankDiagonal U) x) = leftPart (U (rightBank (rightPart x))) := by
  have hx := congrArg (fun z => leftPart (U z)) (bank_recombine x)
  simp only [map_add] at hx
  rw [sub_apply, map_sub, leftPart_diagonal, ← hx, add_sub_cancel_left]

private theorem rightPart_cross (U : E (α ⊕ β) →L[ℂ] E (α ⊕ β)) (x : E (α ⊕ β)) :
    rightPart ((U - bankDiagonal U) x) = rightPart (U (leftBank (leftPart x))) := by
  have hx := congrArg (fun z => rightPart (U z)) (bank_recombine x)
  simp only [map_add] at hx
  rw [sub_apply, map_sub, rightPart_diagonal, ← hx, add_sub_cancel_right]

private theorem norm_le_of_inner_self {ι : Type*} [Fintype ι] (x : E ι) {r : ℝ} (hr : 0 ≤ r)
    (h : ‖⟪x, x⟫_ℂ‖ ≤ r * ‖x‖) : ‖x‖ ≤ r := by
  rcases (norm_nonneg x).eq_or_lt with hx | hx
  · rwa [← hx]
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, pow_two] at h
  exact le_of_mul_le_mul_right h hx

/-- A common bilinear bound for the two cross blocks is also an operator-norm
bound for their sum on the orthogonal direct sum of the banks. -/
theorem bankDiagonal_cross_norm (U : E (α ⊕ β) →L[ℂ] E (α ⊕ β)) {ε : ℝ} (hε : 0 ≤ ε)
    (hLR : ∀ x : E α, ∀ y : E β, ‖⟪leftBank x, U (rightBank y)⟫_ℂ‖ ≤ ε * ‖x‖ * ‖y‖)
    (hRL : ∀ y : E β, ∀ x : E α, ‖⟪rightBank y, U (leftBank x)⟫_ℂ‖ ≤ ε * ‖y‖ * ‖x‖) :
    ‖U - bankDiagonal U‖ ≤ ε := by
  refine (U - bankDiagonal U).opNorm_le_bound hε fun z => ?_
  have hL : ‖leftPart ((U - bankDiagonal U) z)‖ ≤ ε * ‖rightPart z‖ := by
    rw [leftPart_cross]
    let y := rightPart z
    let x := leftPart (U (rightBank y))
    apply norm_le_of_inner_self x (mul_nonneg hε (norm_nonneg y))
    rw [mul_right_comm]
    simpa only [inner_leftBank] using hLR x y
  have hR : ‖rightPart ((U - bankDiagonal U) z)‖ ≤ ε * ‖leftPart z‖ := by
    rw [rightPart_cross]
    let x := leftPart z
    let y := rightPart (U (leftBank x))
    apply norm_le_of_inner_self y (mul_nonneg hε (norm_nonneg x))
    rw [mul_right_comm]
    simpa only [inner_rightBank] using hRL y x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε (norm_nonneg z))).mp
  rw [norm_sq_parts ((U - bankDiagonal U) z), mul_pow, norm_sq_parts z,
    mul_add, add_comm (ε ^ 2 * ‖leftPart z‖ ^ 2), ← mul_pow, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hL _) (pow_le_pow_left₀ (norm_nonneg _) hR _)

private theorem leftPart_basis_inl (j : α) :
    leftPart (EuclideanSpace.basisFun (α ⊕ β) ℂ (Sum.inl j)) = EuclideanSpace.basisFun α ℂ j := by
  ext i
  simp [leftPart_apply, EuclideanSpace.basisFun_apply, PiLp.single_apply]

private theorem rightPart_basis_inl (j : α) :
    rightPart (EuclideanSpace.basisFun (α ⊕ β) ℂ (Sum.inl j)) = 0 := by
  ext i
  simp [rightPart_apply, EuclideanSpace.basisFun_apply]

private theorem leftPart_basis_inr (j : β) :
    leftPart (EuclideanSpace.basisFun (α ⊕ β) ℂ (Sum.inr j)) = 0 := by
  ext i
  simp [leftPart_apply, EuclideanSpace.basisFun_apply]

private theorem rightPart_basis_inr (j : β) :
    rightPart (EuclideanSpace.basisFun (α ⊕ β) ℂ (Sum.inr j)) = EuclideanSpace.basisFun β ℂ j := by
  ext i
  simp [rightPart_apply, EuclideanSpace.basisFun_apply, PiLp.single_apply]

/-- Left zero extension sends each coordinate basis vector to its sum-index basis vector. -/
theorem leftBank_basis (j : α) :
    leftBank (EuclideanSpace.basisFun α ℂ j) = EuclideanSpace.basisFun (α ⊕ β) ℂ (Sum.inl j) := by
  have h := bank_recombine (EuclideanSpace.basisFun (α ⊕ β) ℂ (Sum.inl j))
  simpa only [leftPart_basis_inl, rightPart_basis_inl, map_zero, add_zero] using h

/-- Right zero extension sends each coordinate basis vector to its sum-index basis vector. -/
theorem rightBank_basis (j : β) :
    rightBank (EuclideanSpace.basisFun β ℂ j) = EuclideanSpace.basisFun (α ⊕ β) ℂ (Sum.inr j) := by
  have h := bank_recombine (EuclideanSpace.basisFun (α ⊕ β) ℂ (Sum.inr j))
  simpa only [leftPart_basis_inr, rightPart_basis_inr, map_zero, zero_add] using h

/-- The two diagonal blocks have the original entries, in the matrix format
used by the balanced occupation trace. -/
theorem bankDiagonal_entry (U : E (α ⊕ β) →L[ℂ] E (α ⊕ β)) :
    let F := EuclideanSpace.basisFun (α ⊕ β) ℂ
    let A : Matrix α α ℂ := Matrix.of fun i j => ⟪F (Sum.inl i), U (F (Sum.inl j))⟫_ℂ
    let B : Matrix β β ℂ := Matrix.of fun i j => ⟪F (Sum.inr i), U (F (Sum.inr j))⟫_ℂ
    ∀ i j, ⟪F i, bankDiagonal U (F j)⟫_ℂ = pairedOccupationMatrix A B i j := by
  dsimp only
  intro i j
  let F := EuclideanSpace.basisFun (α ⊕ β) ℂ
  rcases i with i | i <;> rcases j with j | j
  · change ⟪F (Sum.inl i), bankDiagonal U (F (Sum.inl j))⟫_ℂ =
      ⟪F (Sum.inl i), U (F (Sum.inl j))⟫_ℂ
    rw [show F (Sum.inl i) = leftBank (EuclideanSpace.basisFun α ℂ i) from (leftBank_basis i).symm]
    simp only [inner_leftBank, leftPart_diagonal, F, leftPart_basis_inl]
    rw [leftBank_basis]
  · change ⟪F (Sum.inl i), bankDiagonal U (F (Sum.inr j))⟫_ℂ = 0
    rw [show F (Sum.inl i) = leftBank (EuclideanSpace.basisFun α ℂ i) from (leftBank_basis i).symm]
    simp only [inner_leftBank, leftPart_diagonal, F, leftPart_basis_inr, map_zero, inner_zero_right]
  · change ⟪F (Sum.inr i), bankDiagonal U (F (Sum.inl j))⟫_ℂ = 0
    rw [show F (Sum.inr i) = rightBank (EuclideanSpace.basisFun β ℂ i) from (rightBank_basis i).symm]
    simp only [inner_rightBank, rightPart_diagonal, F, rightPart_basis_inl, map_zero, inner_zero_right]
  · change ⟪F (Sum.inr i), bankDiagonal U (F (Sum.inr j))⟫_ℂ =
      ⟪F (Sum.inr i), U (F (Sum.inr j))⟫_ℂ
    rw [show F (Sum.inr i) = rightBank (EuclideanSpace.basisFun β ℂ i) from (rightBank_basis i).symm]
    simp only [inner_rightBank, rightPart_diagonal, F, rightPart_basis_inr]
    rw [rightBank_basis]

end QG.Scalar.Binding.PressureFillingBankCompression
