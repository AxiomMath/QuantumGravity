import QG.Scalar.Scattering.Collision.Generators.CountClosure
import Mathlib.Analysis.Normed.Operator.Extend

/-! Riesz representation of a one-sided bounded collision form on the core. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c}

private theorem finiteCount_le {N K : ℕ} {u : x.H.E} (h : N ≤ K)
    (hu : finiteCount x N u) : finiteCount x K u :=
  (finiteCount_iff K u).2 fun n hn => (finiteCount_iff N u).1 hu n (h.trans_lt hn)

private theorem boundedEnergy_le {D E : ℝ} {u : x.H.E} (h : D ≤ E)
    (hu : boundedEnergy x D u) : boundedEnergy x E u :=
  (boundedEnergy_iff E u).2 fun n =>
    ((boundedEnergy_iff D u).1 hu n).mono fun _ hk hE => hk (h.trans_lt hE)

/-- The algebraic finite-energy, finite-occupation collision core. -/
def collisionCoreSubmodule (x : Realized c) : Submodule ℂ x.H.E where
  carrier := collisionCore x
  zero_mem' := ⟨0, 0, map_zero _, map_zero _⟩
  add_mem' := by
    rintro u v ⟨N, D, huE, huN⟩ ⟨K, E, hvE, hvK⟩
    have huE' := boundedEnergy_le (le_max_left D E) huE
    have hvE' := boundedEnergy_le (le_max_right D E) hvE
    have huN' := finiteCount_le (le_max_left N K) huN
    have hvK' := finiteCount_le (le_max_right N K) hvK
    refine ⟨max N K, max D E, ?_, ?_⟩
    · unfold boundedEnergy at *
      rw [map_add, huE', hvE']
    · unfold finiteCount at *
      rw [map_add, huN', hvK']
  smul_mem' := by
    rintro a u ⟨N, D, huE, huN⟩
    refine ⟨N, D, ?_, ?_⟩
    · unfold boundedEnergy at *
      rw [map_smul, huE]
    · unfold finiteCount at *
      rw [map_smul, huN]

private theorem dense_collisionCore_coe (x : Realized c) :
    DenseRange ((collisionCoreSubmodule x).subtype : collisionCoreSubmodule x → x.H.E) :=
  (dense_collisionCore x).denseRange_val

/-- Evaluate the canonical finite lift at a common count cutoff for both core
vectors. The choice of cutoff is immaterial by `liftElement_stable`. -/
def collisionCoreElement (p : Packets x) (M : BlockLaw) (u v : collisionCoreSubmodule x) : ℂ :=
  liftElement p M (max u.property.choose v.property.choose) u v

theorem collisionCoreElement_eq (p : Packets x) (M : BlockLaw)
    (u v : collisionCoreSubmodule x) {N : ℕ}
    (hu : finiteCount x N u) (hv : finiteCount x N v) :
    collisionCoreElement p M u v = liftElement p M N u v := by
  let K := max u.property.choose v.property.choose
  have huK : finiteCount x K u := finiteCount_le (le_max_left _ _) u.property.choose_spec.choose_spec.2
  have hvK : finiteCount x K v := finiteCount_le (le_max_right _ _) v.property.choose_spec.choose_spec.2
  change liftElement p M K u v = liftElement p M N u v
  rcases le_total K N with h | h
  · exact liftElement_stable p M h huK hvK
  · exact (liftElement_stable p M h hu hv).symm

theorem collisionCoreElement_adjoint (p : Packets x) {M : BlockLaw} (hM : SymmetricBlocks M)
    (u v : collisionCoreSubmodule x) :
    collisionCoreElement p M v u = conj (collisionCoreElement p M u v) := by
  rw [collisionCoreElement, collisionCoreElement, max_comm v.property.choose u.property.choose]
  exact liftElement_adjoint p hM _ _ _

section Riesz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} (hD : DenseRange (D.subtype : D → H))
  (F : D →ₗ[ℂ] D →ₛₗ[starRingEnd ℂ] ℂ)
  (hbound : ∀ u, ∃ C : ℝ, ∀ v, ‖F u v‖ ≤ C * ‖v‖)

private def testingFunctional (u : D) : D →ₗ[ℂ] ℂ where
  toFun v := conj (F u v)
  map_add' v w := by rw [map_add, map_add]
  map_smul' a v := by simp [map_smulₛₗ, smul_eq_mul]

include hbound in
private theorem testingFunctional_bound (u : D) :
    ∃ C : ℝ, ∀ v : D, ‖testingFunctional F u v‖ ≤ C * ‖D.subtype v‖ := by
  obtain ⟨C, hC⟩ := hbound u
  refine ⟨C, fun v => ?_⟩
  change ‖conj (F u v)‖ ≤ C * ‖v‖
  simpa only [Complex.norm_conj] using hC v

variable [CompleteSpace H]

private def rieszVector (u : D) : H :=
  (InnerProductSpace.toDual ℂ H).symm ((testingFunctional F u).extendOfNorm D.subtype)

include hD hbound in
private theorem inner_rieszVector (u v : D) : ⟪D.subtype v, rieszVector F u⟫_ℂ = F u v := by
  rw [← inner_conj_symm, rieszVector, InnerProductSpace.toDual_symm_apply]
  rw [LinearMap.extendOfNorm_eq hD (testingFunctional_bound F hbound u)]
  exact Complex.conj_conj _

include hD hbound in
/-- One-sided boundedness on a dense core represents each column of the
core form by an ambient Hilbert vector. -/
def rieszCoreOperator : H →ₗ.[ℂ] H :=
  LinearPMap.mk D
    { toFun := rieszVector F
      map_add' := fun u v => by
        apply hD.eq_of_inner_right ℂ
        intro w
        rw [inner_add_right, inner_rieszVector hD F hbound,
          inner_rieszVector hD F hbound, inner_rieszVector hD F hbound, map_add]
        rfl
      map_smul' := fun a u => by
        apply hD.eq_of_inner_right ℂ
        intro w
        rw [inner_smul_right, inner_rieszVector hD F hbound,
          inner_rieszVector hD F hbound, map_smul]
        rfl }

@[simp] theorem rieszCoreOperator_domain : (rieszCoreOperator hD F hbound).domain = D := rfl

theorem rieszCoreOperator_inner (u v : D) :
    ⟪(v : H), rieszCoreOperator hD F hbound u⟫_ℂ = F u v :=
  inner_rieszVector hD F hbound u v

theorem rieszCoreOperator_symmetric (hsym : ∀ u v, F v u = conj (F u v)) :
    (rieszCoreOperator hD F hbound).IsFormalAdjoint (rieszCoreOperator hD F hbound) := by
  intro u v
  change ⟪rieszCoreOperator hD F hbound u, (v : H)⟫_ℂ =
    ⟪(u : H), rieszCoreOperator hD F hbound v⟫_ℂ
  calc
    _ = conj ⟪(v : H), rieszCoreOperator hD F hbound u⟫_ℂ := (inner_conj_symm _ _).symm
    _ = conj (F u v) := congrArg (starRingEnd ℂ) (rieszCoreOperator_inner hD F hbound u v)
    _ = F v u := (hsym u v).symm
    _ = _ := (rieszCoreOperator_inner hD F hbound v u).symm

theorem rieszCoreOperator_norm_le (u : D) (C : ℝ) (hC₀ : 0 ≤ C)
    (hC : ∀ v, ‖F u v‖ ≤ C * ‖v‖) : ‖rieszCoreOperator hD F hbound u‖ ≤ C := by
  let y := rieszCoreOperator hD F hbound u
  have hy : ‖y‖ = ‖(testingFunctional F u).extendOfNorm D.subtype‖ :=
    (InnerProductSpace.toDual ℂ H).symm.norm_map _
  rw [show rieszCoreOperator hD F hbound u = y from rfl, hy]
  exact ContinuousLinearMap.opNorm_le_bound _ hC₀
    (LinearMap.norm_extendOfNorm_apply_le hD C (fun v => by
      change ‖conj (F u v)‖ ≤ C * ‖v‖
      simpa only [Complex.norm_conj] using hC v))

end Riesz

end QG.Scalar.Scattering
