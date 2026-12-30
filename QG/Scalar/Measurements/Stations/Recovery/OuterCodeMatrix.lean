import QG.Scalar.Measurements.Stations.Recovery.OuterCodePauli
import Mathlib.Data.Matrix.Mul

/-! The two binary matrix tests and the uniform fibres used to select a matrix. -/

noncomputable section

open scoped BigOperators Matrix

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

abbrev OuterIndex (k d : ℕ) := Fin k ⊕ Fin d
abbrev OuterInput (k d : ℕ) := OuterIndex k d → ZMod 2
abbrev OuterMatrix (s k d : ℕ) := Matrix (Fin s) (OuterIndex k d) (ZMod 2)

def outerImage {s k d : ℕ} (A : OuterMatrix s k d) (v : OuterInput k d) : BinaryWord s := A *ᵥ v

def outerSyndrome {s k d : ℕ} (A : OuterMatrix s k d) (z : BinaryWord s) : BinaryWord d :=
  fun j => ∑ i, z i * A i (Sum.inr j)

structure OuterMatrixGood {s k d : ℕ} (A : OuterMatrix s k d) : Prop where
  image : ∀ v : OuterInput k d, v ≠ 0 → s/40 < binaryWeight (outerImage A v)
  signs : ∀ z : BinaryWord s, z ≠ 0 → binaryWeight z ≤ s/40 → outerSyndrome A z ≠ 0

theorem outerImage_injective {s k d : ℕ} {A : OuterMatrix s k d} (hA : OuterMatrixGood A) :
    Function.Injective (outerImage A) := by
  intro x y hxy
  by_contra h
  have hTest := hA.image (x-y) (sub_ne_zero.mpr h)
  have hz : outerImage A (x-y) = 0 := by
    rw [outerImage, Matrix.mulVec_sub]
    change outerImage A x - outerImage A y = 0
    rw [hxy, sub_self]
  have hw : binaryWeight (0 : BinaryWord s) = 0 := by simp [binaryWeight]
  rw [hz, hw] at hTest
  omega

def outerImageEval {s k d : ℕ} (v : OuterInput k d) : OuterMatrix s k d →+ BinaryWord s where
  toFun A := outerImage A v
  map_zero' := Matrix.zero_mulVec v
  map_add' A B := Matrix.add_mulVec A B v

def outerSyndromeEval {s k d : ℕ} (z : BinaryWord s) : OuterMatrix s k d →+ BinaryWord d where
  toFun A := outerSyndrome A z
  map_zero' := by funext j; simp [outerSyndrome]
  map_add' A B := by
    funext j
    simp only [outerSyndrome, Matrix.add_apply, mul_add, Pi.add_apply, Finset.sum_add_distrib]

theorem outerImageEval_surjective {s k d : ℕ} {v : OuterInput k d} (hv : v ≠ 0) :
    Function.Surjective (@outerImageEval s k d v) := by
  classical
  have h : ∃ j, v j = 1 := by
    by_contra! he
    exact hv (funext fun j => (binary_zero_or_one (v j)).resolve_right (he j))
  obtain ⟨j, hj⟩ := h
  intro y
  refine ⟨fun i l => if l = j then y i else 0, ?_⟩
  funext i
  change (∑ l, (if l = j then y i else 0)*v l) = y i
  rw [Finset.sum_eq_single j]
  · simp [hj]
  · intro l _ hl
    simp [hl]
  · simp

theorem outerSyndromeEval_surjective {s k d : ℕ} {z : BinaryWord s} (hz : z ≠ 0) :
    Function.Surjective (@outerSyndromeEval s k d z) := by
  classical
  have h : ∃ i, z i = 1 := by
    by_contra! he
    exact hz (funext fun i => (binary_zero_or_one (z i)).resolve_right (he i))
  obtain ⟨i, hi⟩ := h
  intro y
  refine ⟨fun j l => if j = i then Sum.elim (fun _ => 0) y l else 0, ?_⟩
  funext l
  change (∑ j, z j * (if j = i then y l else 0)) = y l
  rw [Finset.sum_eq_single i]
  · simp [hi]
  · intro j _ hj
    simp [hj]
  · simp

private def additiveFibreEquiv {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hf : Function.Surjective f) : A ≃ B × {a : A // f a = 0} := by
  let g := Function.surjInv hf
  have hg : Function.RightInverse g f := Function.rightInverse_surjInv hf
  exact {
    toFun := fun a => ⟨f a, ⟨a-g (f a), by rw [map_sub, hg, sub_self]⟩⟩
    invFun := fun w => w.2.val+g w.1
    left_inv := fun a => sub_add_cancel _ _
    right_inv := by
      rintro ⟨b, a⟩
      have h : f (a.val+g b) = b := by rw [map_add, a.property, hg, zero_add]
      apply Prod.ext h
      exact Subtype.ext (by simp [h]) }

/-- A surjective additive homomorphism has uniform fibres on the full
finite input space. -/
theorem additive_filter_fraction {A B : Type} [Fintype A] [Fintype B] [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hf : Function.Surjective f) (S : Finset B) [DecidablePred (fun a : A => f a ∈ S)] :
    ((Finset.univ.filter fun a : A => f a ∈ S).card : ℝ)/Fintype.card A =
      (S.card : ℝ)/Fintype.card B := by
  classical
  let e := additiveFibreEquiv f hf
  let K := {a : A // f a = 0}
  let T := Finset.univ.filter fun a : A => f a ∈ S
  let eT : T ≃ S × K := {
    toFun := fun a => ⟨⟨(e a.val).1, (Finset.mem_filter.mp a.property).2⟩, (e a.val).2⟩
    invFun := fun b => ⟨e.symm ⟨b.1.val,b.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change (e (e.symm (b.1.val,b.2))).1 ∈ S
      rw [e.apply_symm_apply]
      exact b.1.property⟩⟩
    left_inv := fun a => Subtype.ext (e.symm_apply_apply a.val)
    right_inv := by
      rintro ⟨b,a⟩
      apply Prod.ext
      · apply Subtype.ext
        exact congrArg Prod.fst (e.apply_symm_apply (b.val,a))
      · exact congrArg (fun p : B × K => p.2) (e.apply_symm_apply (b.val,a)) }
  have hA : Fintype.card A = Fintype.card B*Fintype.card K := by
    simpa only [Fintype.card_prod] using Fintype.card_congr e
  have hT : T.card = S.card*Fintype.card K := by
    simpa only [Fintype.card_coe, Fintype.card_prod] using Fintype.card_congr eT
  have hK : (Fintype.card K : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (⟨⟨0, map_zero f⟩⟩ : Nonempty K)).ne'
  change (T.card : ℝ)/Fintype.card A = _
  rw [hA, hT, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hK]

end QG.Scalar.Measurements.Stations
