import QG.Scalar.BlackHoles.Binding.Vacancies.Shift
import QG.Recognition.Spectral

/-! Unitary extension of a fixed-space binding with the two actual
complement isometries. The crossed terms vanish by the source and target
projections. -/

noncomputable section

open ContinuousLinearMap QG.ScalarModel
open scoped InnerProductSpace

namespace QG.Scalar.Binding.BindingCompletion

variable {H : Hilbert}

/-- The partial isometry and the two specified complement maps. -/
structure Data (H : Hilbert) where
  fixed : Op H
  project : IsStarProjection fixed
  head : Op H
  headFixed : head * fixed = head
  source : head.adjoint * head = fixed
  first : Iso H H
  second : Iso H H
  firstProjector : projector first = 1 - fixed
  secondProjector : projector second = 1 - head * head.adjoint

variable (D : Data H)

private abbrev I₁ : Op H := D.first.toContinuousLinearMap
private abbrev I₂ : Op H := D.second.toContinuousLinearMap

private def remainder : Op H := I₂ D * (I₁ D).adjoint

private theorem first_left : (I₁ D).adjoint * I₁ D = 1 := D.first.adjoint_comp_self
private theorem second_left : (I₂ D).adjoint * I₂ D = 1 := D.second.adjoint_comp_self

private theorem first_right : I₁ D * (I₁ D).adjoint = 1 - D.fixed := D.firstProjector

private theorem second_right : I₂ D * (I₂ D).adjoint = 1 - D.head * D.head.adjoint :=
  D.secondProjector

private theorem remainder_source : (remainder D).adjoint * remainder D = 1 - D.fixed := by
  rw [remainder, show (I₂ D * (I₁ D).adjoint).adjoint = I₁ D * (I₂ D).adjoint by
    simp only [← star_eq_adjoint, star_mul, star_star]]
  rw [mul_assoc, ← mul_assoc ((I₂ D).adjoint), second_left, one_mul, first_right]

private theorem remainder_target :
    remainder D * (remainder D).adjoint = 1 - D.head * D.head.adjoint := by
  rw [remainder, show (I₂ D * (I₁ D).adjoint).adjoint = I₁ D * (I₂ D).adjoint by
    simp only [← star_eq_adjoint, star_mul, star_star]]
  rw [mul_assoc, ← mul_assoc ((I₁ D).adjoint), first_left, one_mul, second_right]

private theorem first_adjoint_fixed : (I₁ D).adjoint * D.fixed = 0 := by
  have h : (I₁ D).adjoint * (1 - D.fixed) = (I₁ D).adjoint := by
    rw [← first_right, ← mul_assoc, first_left, one_mul]
  rw [mul_sub, mul_one, sub_eq_self] at h
  exact h

private theorem remainder_fixed : remainder D * D.fixed = 0 := by
  rw [remainder, mul_assoc, first_adjoint_fixed, mul_zero]

private theorem headAdjoint_second : D.head.adjoint * I₂ D = 0 := by
  have hi : (1 - D.head * D.head.adjoint) * I₂ D = I₂ D := by
    rw [← second_right, mul_assoc, second_left, mul_one]
  have hz : D.head.adjoint * (1 - D.head * D.head.adjoint) = 0 := by
    have h : D.fixed * D.head.adjoint = D.head.adjoint := by
      have h' := congrArg star D.headFixed
      simpa only [star_mul, D.project.isSelfAdjoint.star_eq, star_eq_adjoint] using h'
    rw [mul_sub, mul_one, ← mul_assoc, D.source, h, sub_self]
  calc
    _ = D.head.adjoint * ((1 - D.head * D.head.adjoint) * I₂ D) := by rw [hi]
    _ = 0 := by rw [← mul_assoc, hz, zero_mul]

private theorem head_adjoint_remainder : D.head.adjoint * remainder D = 0 := by
  rw [remainder, ← mul_assoc, headAdjoint_second, zero_mul]

private theorem head_remainder_adjoint : D.head * (remainder D).adjoint = 0 := by
  have h : D.fixed * (remainder D).adjoint = 0 := by
    have h' := congrArg star (remainder_fixed D)
    simpa only [star_mul, star_zero, D.project.isSelfAdjoint.star_eq, star_eq_adjoint] using h'
  rw [← D.headFixed, mul_assoc, h, mul_zero]

/-- The prescribed fixed head plus the two isometries on its complement. -/
def operator : Op H := D.head + remainder D

private theorem operator_left : (operator D).adjoint * operator D = 1 := by
  have h : (remainder D).adjoint * D.head = 0 := by
    change star (remainder D) * D.head = 0
    simpa only [star_mul, star_zero, star_star] using
      congrArg star (show star D.head * remainder D = 0 from head_adjoint_remainder D)
  rw [operator, show (D.head + remainder D).adjoint = D.head.adjoint + (remainder D).adjoint by
    simp only [← star_eq_adjoint, star_add]]
  simp only [add_mul, mul_add, D.source, head_adjoint_remainder, h, remainder_source, add_zero, zero_add]
  abel

private theorem operator_right : operator D * (operator D).adjoint = 1 := by
  have h : remainder D * D.head.adjoint = 0 := by
    change remainder D * star D.head = 0
    simpa only [star_mul, star_zero, star_star] using
      congrArg star (show D.head * star (remainder D) = 0 from head_remainder_adjoint D)
  rw [operator, show (D.head + remainder D).adjoint = D.head.adjoint + (remainder D).adjoint by
    simp only [← star_eq_adjoint, star_add]]
  simp only [add_mul, mul_add, head_remainder_adjoint, h, remainder_target, add_zero, zero_add]
  abel

private def isometry : Iso H H :=
  (operator D).toLinearMap.isometryOfInner fun v w => by
    change ⟪operator D v, operator D w⟫_ℂ = ⟪v, w⟫_ℂ
    rw [← (operator D).adjoint_inner_right]
    change ⟪v, ((operator D).adjoint * operator D) w⟫_ℂ = ⟪v, w⟫_ℂ
    rw [operator_left, one_apply_eq_self]

/-- The canonical binding operation is unitary on the full ambient Fock space. -/
def unitary : ScalarModel.Unitary H H :=
  LinearIsometryEquiv.ofSurjective (isometry D) fun v =>
    ⟨(operator D).adjoint v, congrArg (fun T : Op H => T v) (operator_right D)⟩

theorem unitaryOp_eq : unitaryOp (unitary D) = operator D := by
  ext v
  rfl

theorem operator_fixed : operator D * D.fixed = D.head := by
  rw [operator, add_mul, D.headFixed, remainder_fixed, add_zero]

/-- The conjugated fixed projection is exactly the range projection of the
head. In particular the second isometry fills its entire complement. -/
theorem target_projector :
    pullOp (unitary D).symm D.fixed = D.head * D.head.adjoint := by
  have h₁ : unitaryOp (unitary D).symm = (operator D).adjoint := by
    rw [← unitaryOp_eq]
    exact (unitary D).adjoint_eq_symm.symm
  have h₂ : (operator D * D.fixed).adjoint = D.fixed * (operator D).adjoint := by
    change star (operator D * D.fixed) = D.fixed * star (operator D)
    rw [star_mul, D.project.isSelfAdjoint.star_eq]
  rw [pullOp, LinearIsometryEquiv.symm_symm, unitaryOp_eq, h₁]
  calc
    _ = (operator D * (D.fixed * D.fixed)) * (operator D).adjoint := by
      rw [show D.fixed * D.fixed = D.fixed from D.project.isIdempotentElem]
    _ = (operator D * D.fixed) * (D.fixed * (operator D).adjoint) := by
      simp only [mul_assoc]
    _ = _ := by rw [← h₂, operator_fixed]

/-- The literal frozen completion formula on every ambient vector. -/
theorem completion :
    projector D.first = 1 - D.fixed ∧
    projector D.second = 1 - pullOp (unitary D).symm D.fixed ∧
    ∀ v, unitary D v = unitary D (D.fixed v) + D.second (D.first.toContinuousLinearMap.adjoint v) := by
  refine ⟨D.firstProjector, by rw [target_projector, D.secondProjector], fun v => ?_⟩
  change operator D v = (operator D * D.fixed) v + remainder D v
  rw [operator_fixed]
  rfl

/-- The norm identity on the projected source supplies both initial
projection equations of the assembled head. -/
theorem head_laws (P V : Op H) (hP : IsStarProjection P) (hV : ∀ v, ‖V v‖ = ‖P v‖) :
    V * P = V ∧ V.adjoint * V = P := by
  have hPP : P * P = P := hP.isIdempotentElem
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    have hv : P (P v) = P v := congrArg (fun T : Op H => T v) hPP
    have hz : V (P v - v) = 0 := by
      apply norm_eq_zero.mp
      rw [hV, map_sub, hv, sub_self, norm_zero]
    change V (P v) = V v
    exact sub_eq_zero.mp (by simpa only [map_sub] using hz)
  · apply QG.Recognition.operatorDiag
    intro v
    have hself : P.adjoint = P := hP.isSelfAdjoint.star_eq
    change ⟪v, V.adjoint (V v)⟫_ℂ = ⟪v, P v⟫_ℂ
    calc
      _ = ⟪V v, V v⟫_ℂ := V.adjoint_inner_right _ _
      _ = ⟪P v, P v⟫_ℂ := by simp only [inner_self_eq_norm_sq_to_K, hV]
      _ = _ := by
        rw [← P.adjoint_inner_right, hself]
        exact congrArg (fun T : Op H => ⟪v, T v⟫_ℂ) hPP

/-- Two strongly resolved head families complete the fixed-span isometry.
This is the common construction for binding and occupation. -/
def ofShifts {ι κ : Type} (P V : Op H) (hP : IsStarProjection P)
    (hV : ∀ v, ‖V v‖ = ‖P v‖)
    (A : ShiftLevels H ι) (B : ShiftLevels H κ)
    (hA : ∀ v, HasSum (fun i => A.level 0 i v) (P v))
    (hB : ∀ v, HasSum (fun i => B.level 0 i v) ((V * V.adjoint) v)) : Data H where
  fixed := P
  project := hP
  head := V
  headFixed := (head_laws P V hP hV).1
  source := (head_laws P V hP hV).2
  first := A.shift
  second := B.shift
  firstProjector := A.projector_shift P hA
  secondProjector := B.projector_shift (V * V.adjoint) hB

/-- The full unitary agrees with the fixed-head map on its prescribed source. -/
theorem unitary_eq_head {v : H.E} (hv : D.fixed v = v) : unitary D v = D.head v := by
  have h := congrArg (fun T : Op H => T v) (operator_fixed D)
  change operator D (D.fixed v) = D.head v at h
  rw [hv] at h
  exact h

/-- The unitary retains any common additive intertwiner, including a real
mate that is conjugate-linear over the ambient complex Hilbert space. -/
theorem unitary_intertwines (T : H.E →+ H.E)
    (head : ∀ v, D.head (T v) = T (D.head v))
    (first : ∀ v, D.first.toContinuousLinearMap.adjoint (T v) =
      T (D.first.toContinuousLinearMap.adjoint v))
    (second : ∀ v, D.second (T v) = T (D.second v)) :
    ∀ v, unitary D (T v) = T (unitary D v) := by
  intro v
  change D.head (T v) + D.second (D.first.toContinuousLinearMap.adjoint (T v)) =
    T (D.head v + D.second (D.first.toContinuousLinearMap.adjoint v))
  rw [head, first, second, T.map_add]

end QG.Scalar.Binding.BindingCompletion
