import QG.Scalar.Scattering.Products.OrderedSplit
import QG.Boson.Shear

/-! One bounded creation vertex also gives its crossed two-input
contraction. Polarization consumes the binomial factor in the split. -/

noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition
open private config_total from QG.Boson.Removal.Extension

variable {H : Hilbert} {c : Constants} (S : Sectors H)

theorem orderedPower_exp (n : ℕ) (u v : realFrameSpace) :
    ⟪S.expVec (configuration u), orderedPower S n v⟫_ℂ = (⟪u,v⟫_ℝ : ℂ)^n / n.factorial := by
  rw [← orderedPower_inner S n u v]
  change _ = ⟪orderedCount S n (S.expVec (configuration u)), orderedPower S n v⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right, orderedCount_adjoint, orderedCount_power]

theorem orderedPower_add (u v : realFrameSpace) :
    orderedPower S 1 (u + v) = orderedPower S 1 u + orderedPower S 1 v := by
  apply eqByTotal (config_total S)
  intro x
  simp only [inner_add_right, orderedPower_exp, pow_one, Complex.ofReal_add, add_div]

theorem orderedSplit_mixed (u v : realFrameSpace) :
    (orderedSplit S 1 1).adjoint (orderedPure (orderedPower S 1 u) (orderedPower S 1 v)) =
      orderedPower S 2 (u+v) - orderedPower S 2 u - orderedPower S 2 v := by
  apply eqByTotal (config_total S)
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right, orderedSplit_exp, orderedPure_inner,
    orderedPower_inner, orderedPower_inner, inner_sub_right, inner_sub_right, orderedPower_exp,
    orderedPower_exp, orderedPower_exp, inner_add_right, Complex.ofReal_add]
  norm_num [Nat.factorial]
  ring

private def represent {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E →L[ℝ] ℝ) : E :=
  (InnerProductSpace.toDual ℝ E).symm f

private theorem represent_inner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E →L[ℝ] ℝ) (v : E) : ⟪represent f,v⟫_ℝ = f v :=
  InnerProductSpace.toDual_symm_apply

/-- The real displacement direction in the first commutator. -/
def orderedLeg (A : Shear c) (r h : realFrameSpace) : realFrameSpace :=
  represent ((6/c.hbar) • A.A r h)

set_option synthInstance.maxSize 512 in
theorem orderedLeg_inner (A : Shear c) (r h v : realFrameSpace) :
    ⟪orderedLeg A r h, v⟫_ℝ = (6/c.hbar) * A.A r h v := by
  exact represent_inner (E := ↥realFrameSpace) ((6/c.hbar) • A.A r h) v

structure OrderedVertex (A : Shear c) (T : Op H) : Prop where
  input : ∀ x, T (orderedCount S 1 x) = T x
  diagonal : ∀ r v : realFrameSpace,
    ⟪orderedPower S 2 v, T (orderedPower S 1 r)⟫_ℂ = 3/(c.hbar : ℂ) * A.A r v v

def orderedOpening (T : Op H) : H.E →L[ℂ] OrderedTensor H.E H.E :=
  (orderedSplit S 1 1).comp T

namespace OrderedVertex
variable {S} {A : Shear c} {T : Op H}

set_option maxHeartbeats 850000 in
theorem opening (hT : OrderedVertex S A T) (r u v : realFrameSpace) :
    ⟪orderedPure (orderedPower S 1 u) (orderedPower S 1 v),
        orderedOpening S T (orderedPower S 1 r)⟫_ℂ = 6/(c.hbar : ℂ) * A.A r u v := by
  unfold orderedOpening
  rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left, orderedSplit_mixed,
    inner_sub_left, inner_sub_left, hT.diagonal, hT.diagonal, hT.diagonal]
  simp only [map_add, add_apply, A.swap₂ r v u, Complex.ofReal_add]
  ring

set_option maxHeartbeats 620000 in
theorem crossed (hT : OrderedVertex S A T) (r h : realFrameSpace) :
    (orderedOpening S T).adjoint (orderedPure (orderedPower S 1 r) (orderedPower S 1 h)) =
      orderedPower S 1 (orderedLeg A r h) := by
  apply eqByTotal (config_total S)
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right, orderedPower_exp]
  have he : orderedOpening S T (S.expVec (configuration u)) =
      orderedOpening S T (orderedPower S 1 u) := by
    unfold orderedOpening orderedPower
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hT.input]
  rw [he, ← inner_conj_symm, hT.opening, real_inner_comm, orderedLeg_inner]
  have hA : A.A u r h = A.A r h u := (A.swap₁ u r h).trans (A.swap₂ r u h)
  rw [hA]
  simp [map_ofNat]

end OrderedVertex

end QG.Scalar.Scattering
