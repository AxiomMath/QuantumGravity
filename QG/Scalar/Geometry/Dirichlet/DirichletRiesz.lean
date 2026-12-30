import QG.Scalar.Geometry.Dirichlet.DirichletInverse
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Riesz inversion of the differentiated weak functional. The product
uses the max norm, so representation is performed one Hilbert slot at a time. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Scalar.Geometry
namespace Dirichlet
open ScalarModel QG.Geometry

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 100000

private def representAlong {H Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup Z] [NormedSpace ℝ Z] (j : H →L[ℝ] Z) :
    (Z →L[ℝ] ℝ) →L[ℝ] H :=
  (InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (ContinuousLinearMap.compL ℝ H Z ℝ).flip j

private theorem representAlong_inner {H Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup Z] [NormedSpace ℝ Z] (j : H →L[ℝ] Z)
    (l : Z →L[ℝ] ℝ) (x : H) : ⟪representAlong j l, x⟫_ℝ = l (j x) :=
  InnerProductSpace.toDual_symm_apply (y := l.comp j)

variable {s : ℕ}

section Product

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private abbrev FourSlots (U V : Type*) := (U × V) × (U × V)
private def productRiesz (U V : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] : (FourSlots U V →L[ℝ] ℝ) →L[ℝ] FourSlots U V :=
  let a := ContinuousLinearMap.inl ℝ (U × V) (U × V)
  let b := ContinuousLinearMap.inr ℝ (U × V) (U × V)
  let u := ContinuousLinearMap.inl ℝ U V
  let v := ContinuousLinearMap.inr ℝ U V
  ((representAlong (a ∘L u)).prod (representAlong (a ∘L v))).prod
    ((representAlong (b ∘L u)).prod (representAlong (b ∘L v)))

private theorem productRiesz_pair (l : FourSlots U V →L[ℝ] ℝ) (a : FourSlots U V) :
    let p := productRiesz U V l
    ⟪p.1.1, a.1.1⟫_ℝ + ⟪p.1.2, a.1.2⟫_ℝ + ⟪p.2.1, a.2.1⟫_ℝ + ⟪p.2.2, a.2.2⟫_ℝ = l a := by
  let i := ContinuousLinearMap.inl ℝ (U × V) (U × V)
  let j := ContinuousLinearMap.inr ℝ (U × V) (U × V)
  let u := ContinuousLinearMap.inl ℝ U V
  let v := ContinuousLinearMap.inr ℝ U V
  change ⟪representAlong (i ∘L u) l, a.1.1⟫_ℝ +
    ⟪representAlong (i ∘L v) l, a.1.2⟫_ℝ +
    ⟪representAlong (j ∘L u) l, a.2.1⟫_ℝ +
    ⟪representAlong (j ∘L v) l, a.2.2⟫_ℝ = _
  rw [representAlong_inner, representAlong_inner, representAlong_inner, representAlong_inner,
    ← map_add, ← map_add, ← map_add]
  congr 1
  change ((a.1.1, 0), (0, 0)) + ((0, a.1.2), (0, 0)) + ((0, 0), (a.2.1, 0)) +
    ((0, 0), (0, a.2.2)) = a
  simp only [Prod.mk_add_mk, add_zero, zero_add]

end Product

private theorem existsRepr (s : ℕ) : ∃ R : (Auxiliary s →L[ℝ] ℝ) →L[ℝ] Auxiliary s,
    ∀ l a, pairing (R l) a = l a := by
  have h (U V : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] :
      ∃ R : (FourSlots U V →L[ℝ] ℝ) →L[ℝ] FourSlots U V, ∀ l (a : FourSlots U V),
        ⟪(R l).1.1, a.1.1⟫_ℝ + ⟪(R l).1.2, a.1.2⟫_ℝ +
        ⟪(R l).2.1, a.2.1⟫_ℝ + ⟪(R l).2.2, a.2.2⟫_ℝ = l a :=
    ⟨productRiesz U V, productRiesz_pair⟩
  exact h (ScalarCompletion s) (VectorField s)

def representFunctional (s : ℕ) : (Auxiliary s →L[ℝ] ℝ) →L[ℝ] Auxiliary s :=
  (existsRepr s).choose

theorem pairing_represent (l : Auxiliary s →L[ℝ] ℝ) (a : Auxiliary s) :
    pairing (representFunctional s l) a = l a :=
  (existsRepr s).choose_spec l a

theorem pairing_ext {p q : Auxiliary s}
    (h : ∀ a, pairing p (includeAux s a) = pairing q (includeAux s a)) : p = q := by
  apply sub_eq_zero.mp
  apply pairing_dense
  intro a
  have he (b : Auxiliary s) : pairing (p - q) b = pairing p b - pairing q b := by
    simp only [pairing, Prod.fst_sub, Prod.snd_sub, inner_sub_left]
    ring
  rw [he, h, sub_self]

/-- The solution operator of the flat auxiliary problem with a general bounded load. -/
def flatInverse (c : Constants) (s : ℕ) : (Auxiliary s →L[ℝ] ℝ) →L[ℝ] Auxiliary s :=
  (flatOperator c s).symm.toContinuousLinearMap ∘L representFunctional s

theorem flatInverse_iff (c : Constants) (l : Auxiliary s →L[ℝ] ℝ) (p : Auxiliary s) :
    flatInverse c s l = p ↔ ∀ a : TestAux, l (includeAux s a) =
      pairing (flatOperator c s p) (includeAux s a) := by
  change (flatOperator c s).symm (representFunctional s l) = p ↔ _
  rw [ContinuousLinearEquiv.symm_apply_eq]
  refine ⟨fun h a => ?_, fun h => pairing_ext fun a => (pairing_represent l _).trans (h a)⟩
  rw [← h, pairing_represent]

theorem flatInverse_zero_iff (c : Constants) (l : Auxiliary s →L[ℝ] ℝ) :
    flatInverse c s l = 0 ↔ l = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ map_zero _⟩
  apply ContinuousLinearMap.ext
  have he : representFunctional s l = 0 := by
    apply (flatOperator c s).symm.injective
    rw [map_zero (flatOperator c s).symm]
    exact h
  intro a
  rw [← pairing_represent l a, he]
  simp [pairing]

end Dirichlet
end QG.Scalar.Geometry
