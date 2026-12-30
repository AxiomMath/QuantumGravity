import QG.Scalar.Scattering.Trees.Vertices.TreePairSource
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Ring.MinimalAxioms

/-! The canonical square-free coefficients form a differential ring. -/

noncomputable section
open scoped BigOperators
namespace QG.Scalar.Scattering
open ScalarModel

variable {ι : Type} [DecidableEq ι]

private theorem wardConvolution_congr {A : Finset ι} {f f' g g' : Finset ι → ℂ}
    (hf : ∀ B ⊆ A, f B = f' B) (hg : ∀ B ⊆ A, g B = g' B) :
    jetMul f g A = jetMul f' g' A := by
  apply Finset.sum_congr rfl
  intro B hB
  rw [hf B (Finset.mem_powerset.mp hB), hg (A \ B) Finset.sdiff_subset]

private theorem wardConvolution_insert (f g : Finset ι → ℂ) {A : Finset ι} {a : ι}
    (ha : a ∉ A) : jetMul f g (insert a A) =
      jetMul (fun B => f (insert a B)) g A + jetMul f (fun B => g (insert a B)) A := by
  unfold jetMul
  rw [Finset.sum_powerset_insert ha, add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro B hB
    rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem ha]
  · apply Finset.sum_congr rfl
    intro B hB
    rw [Finset.insert_sdiff_of_notMem A (fun h => ha (Finset.mem_powerset.mp hB h))]

private theorem wardConvolution_add_left (f g h : Finset ι → ℂ) (A : Finset ι) :
    jetMul (fun B => f B + g B) h A = jetMul f h A + jetMul g h A := by
  simp [jetMul, add_mul, Finset.sum_add_distrib]

private theorem wardConvolution_add_right (f g h : Finset ι → ℂ) (A : Finset ι) :
    jetMul f (fun B => g B + h B) A = jetMul f g A + jetMul f h A := by
  simp [jetMul, mul_add, Finset.sum_add_distrib]

private theorem wardConvolution_assoc (f g h : Finset ι → ℂ) (A : Finset ι) :
    jetMul (jetMul f g) h A = jetMul f (jetMul g h) A := by
  induction A using Finset.induction_on generalizing f g h with
  | empty => simp [jetMul, mul_assoc]
  | @insert a A ha ih =>
    let s (f : Finset ι → ℂ) (B : Finset ι) := f (insert a B)
    have key (f g : Finset ι → ℂ) (B : Finset ι) (hB : B ⊆ A) :
        s (jetMul f g) B = jetMul (s f) g B + jetMul f (s g) B :=
      wardConvolution_insert f g (fun h => ha (hB h))
    rw [wardConvolution_insert _ _ ha, wardConvolution_insert f (jetMul g h) ha]
    change jetMul (s (jetMul f g)) h A + jetMul (jetMul f g) (s h) A =
      jetMul (s f) (jetMul g h) A + jetMul f (s (jetMul g h)) A
    rw [wardConvolution_congr (key f g) (fun _ _ => rfl),
      wardConvolution_congr (fun _ _ => rfl) (key g h)]
    simp only [wardConvolution_add_left, wardConvolution_add_right, ih]
    abel

private theorem wardConvolution_comm (f g : Finset ι → ℂ) (A : Finset ι) :
    jetMul f g A = jetMul g f A := by
  unfold jetMul
  refine Finset.sum_bij (fun B _ => A \ B) (fun B _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
    ?_ ?_ ?_
  · intro B hB C hC h
    have he := congrArg (fun S : Finset ι => A \ S) h
    simpa only [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hB),
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hC)] using he
  · intro B hB
    exact ⟨A \ B, Finset.mem_powerset.mpr Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hB)⟩
  · intro B hB
    rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hB), mul_comm]

def WardJet (ι : Type) := Finset ι → ℂ

namespace WardJet

instance : FunLike (WardJet ι) (Finset ι) ℂ where
  coe := id
  coe_injective _ _ h := h

omit [DecidableEq ι] in
@[ext] theorem ext {f g : WardJet ι} (h : ∀ A, f A = g A) : f = g := funext h

instance : Add (WardJet ι) := inferInstanceAs (Add (Finset ι → ℂ))
instance : Neg (WardJet ι) := inferInstanceAs (Neg (Finset ι → ℂ))
instance : Zero (WardJet ι) := inferInstanceAs (Zero (Finset ι → ℂ))
instance : Mul (WardJet ι) := ⟨jetMul⟩
instance : One (WardJet ι) := ⟨fun B => if B = ∅ then 1 else 0⟩

omit [DecidableEq ι] in
@[simp] theorem add_apply (f g : WardJet ι) (A : Finset ι) : (f + g) A = f A + g A := rfl
omit [DecidableEq ι] in
@[simp] theorem neg_apply (f : WardJet ι) (A : Finset ι) : (-f) A = -(f A) := rfl
omit [DecidableEq ι] in
@[simp] theorem zero_apply (A : Finset ι) : (0 : WardJet ι) A = 0 := rfl
@[simp] theorem one_apply (A : Finset ι) : (1 : WardJet ι) A = if A = ∅ then 1 else 0 := rfl
theorem mul_apply (f g : WardJet ι) (A : Finset ι) : (f * g) A = jetMul f g A := rfl

instance : CommRing (WardJet ι) := CommRing.ofMinimalAxioms
  (fun f g h => funext fun A => add_assoc (f A) (g A) (h A))
  (fun f => funext fun A => zero_add (f A))
  (fun f => funext fun A => neg_add_cancel (f A))
  (fun f g h => funext fun A => wardConvolution_assoc f g h A)
  (fun f g => funext fun A => wardConvolution_comm f g A)
  (fun f => funext fun A => by
    change (∑ B ∈ A.powerset, (if B = ∅ then 1 else 0) * f (A \ B)) = f A
    simp [ite_mul])
  (fun f g h => funext fun A => wardConvolution_add_right f g h A)

def constant : ℂ →+* WardJet ι where
  toFun z := fun B => if B = ∅ then z else 0
  map_zero' := by ext B; simp
  map_one' := rfl
  map_add' z w := by
    ext B
    change (if B = ∅ then z + w else 0) =
      (if B = ∅ then z else 0) + (if B = ∅ then w else 0)
    by_cases h : B = ∅ <;> simp [h]
  map_mul' z w := by
    ext B
    change (if B = ∅ then z * w else 0) =
      ∑ C ∈ B.powerset, (if C = ∅ then z else 0) * (if B \ C = ∅ then w else 0)
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_powerset,
      Finset.empty_subset, ite_true, Finset.sdiff_empty]
    by_cases h : B = ∅ <;> simp [h]

theorem constant_apply (z : ℂ) (A : Finset ι) : constant z A = if A = ∅ then z else 0 := rfl

theorem constant_mul_apply (z : ℂ) (f : WardJet ι) (A : Finset ι) :
    (constant (ι := ι) z * f) A = z * f A := by
  change (∑ B ∈ A.powerset, (if B = ∅ then z else 0) * f (A \ B)) = z * f A
  simp [ite_mul]

def diff (p : ι → Index → ℂ) (i : Index) : WardJet ι →+ WardJet ι where
  toFun f := fun A => (∑ a ∈ A, p a i) * f A
  map_zero' := by ext A; simp
  map_add' f g := by ext A; exact mul_add _ _ _

theorem diff_apply (p : ι → Index → ℂ) (i : Index) (f : WardJet ι) (A : Finset ι) :
    diff p i f A = (∑ a ∈ A, p a i) * f A := rfl

theorem diff_mul (p : ι → Index → ℂ) (i : Index) (f g : WardJet ι) :
    diff p i (f * g) = diff p i f * g + f * diff p i g := by
  ext A
  simp only [diff_apply, add_apply, mul_apply, jetMul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro B hB
  rw [← Finset.sum_sdiff (Finset.mem_powerset.mp hB) (f := fun a => p a i)]
  ring

theorem diff_comm (p : ι → Index → ℂ) (i j : Index) (f : WardJet ι) :
    diff p i (diff p j f) = diff p j (diff p i f) := by
  ext A
  simp only [diff_apply]
  ring

def SupportedAt (a : ι) (f : WardJet ι) : Prop := ∀ B, a ∉ B → f B = 0

theorem supportedAt_diff (p : ι → Index → ℂ) (i : Index) {a : ι} {f : WardJet ι}
    (hf : SupportedAt a f) : SupportedAt a (diff p i f) := by
  intro B hB
  rw [diff_apply, hf B hB, mul_zero]

theorem supportedAt_mul {a : ι} {f g : WardJet ι} (hf : SupportedAt a f) : SupportedAt a (f * g) := by
  intro B hB
  apply Finset.sum_eq_zero
  intro C hC
  rw [hf C (fun h => hB (Finset.mem_powerset.mp hC h)), zero_mul]

theorem supportedAt_product_zero {a : ι} {f g : WardJet ι} (hf : SupportedAt a f)
    (hg : SupportedAt a g) : f * g = 0 := by
  ext B
  apply Finset.sum_eq_zero
  intro C _
  by_cases hC : a ∈ C
  · rw [hg (B \ C) (by simp [hC]), mul_zero]
  · rw [hf C hC, zero_mul]

end WardJet
end QG.Scalar.Scattering
