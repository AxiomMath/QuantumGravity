import QG.Approximation.Symbols.ResizeBox
import QG.Approximation.Regulators.Increments

/-! Vanishing of every coefficient through the old endpoint is preserved by unquantized restrictions. Reconstruct the high part without collecting any interpolation errors. -/

noncomputable section
open Finset Filter MvPolynomial
open scoped Topology
namespace QG.Approximation
open ScalarModel QG.Geometry QG.Oscillator

variable {g s a b G S n J D j k : ℕ} {A B : PhasePoly n}

def Above (J : ℕ) (A : PhasePoly n) := ∀ d ≤ J, homogeneousComponent d A = 0

theorem Above.zero (J n : ℕ) : Above J (0 : PhasePoly n) := fun _ _ => map_zero _

theorem Above.mono (h : Above D A) (hJ : J ≤ D) : Above J A :=
  fun _ hd => h _ (hd.trans hJ)

theorem Above.add (ha : Above J A) (hb : Above J B) : Above J (A + B) := by
  intro d hd
  rw [map_add,ha d hd,hb d hd,add_zero]

theorem Above.smul (ha : Above J A) (r : ℂ) : Above J (r • A) := by
  intro d hd
  rw [map_smul,ha d hd,smul_zero]

theorem Above.resize {A : PhasePoly (g+s)} (ha : Above J A) :
    Above J (Approximation.resize g s G S A) := by
  intro d hd
  rw [← resize_component,ha d hd,map_zero]

theorem Above.complete (h : Above J A) (hd : A.totalDegree ≤ D) :
    ∑ i ∈ Ioc J D, homogeneousComponent i A = A := by
  have hs : ∑ i ∈ Finset.range (D+1), homogeneousComponent i A = A := by
    refine Eq.trans (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hd))
      (fun i _ hi => homogeneousComponent_eq_zero _ _ ?_)).symm A.sum_homogeneousComponent
    simp only [Finset.mem_range] at hi
    omega
  refine Eq.trans (Finset.sum_subset ?_ ?_) hs
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hi).2)
  intro i hi hi'
  simp only [mem_range] at hi
  simp only [mem_Ioc] at hi'
  exact h _ (by omega)

theorem sum_Ioc_next {M : Type*} [AddCommMonoid M] (f : ℕ → M) (h : J ≤ D) :
    ∑ j ∈ Ioc J (D+1), f j = (∑ j ∈ Ioc J D, f j) + f (D+1) := by
  have he : Ioc J (D+1) = insert (D+1) (Ioc J D) := by
    ext j
    simp only [mem_Ioc,mem_insert]
    omega
  rw [he,sum_insert (by simp),add_comm]

theorem padded_sum (hbar μ : ℝ) (e : ℕ → SymbolPoly n) (T : CoreOp n) (h : k ≤ j) :
    T + ∑ i ∈ Ioc (2*k) (2*j), polyQuant hbar (withPadding μ i (e i)) =
      Reference.padded hbar T k j μ (pairError hbar e) := by
  induction j, h using Nat.le_induction with
  | base => simp [Reference.padded]
  | succ j hj ih =>
    rw [padded_succ _ _ hj,show 2*(j+1) = 2*j+1+1 by omega,
      sum_Ioc_next _ (by omega),sum_Ioc_next _ (by omega),← add_assoc,← add_assoc,ih,
      add_assoc,show 2*j+1+1 = 2*(j+1) by omega,padded_pair]

def prescription (U : Box a b → PhasePoly n) (μ : ℝ) (d : ℕ) (θ : Box a b) :=
  homogeneousComponent d (U θ) + (μ:ℂ) • symbol (radialLayer n d)

theorem BoxPolynomial.prescription {U : Box a b → PhasePoly (g+s)}
    (h : BoxPolynomial g s U) (μ : ℝ) (d : ℕ) :
    BoxPolynomial g s (Approximation.prescription U μ d) :=
  (h.component d).add ((BoxPolynomial.radial g s a b d).smul
    (continuous_const (y := μ)) (fun _ _ _ _ => Or.inl rfl))

theorem prescription_degree (U : Box a b → PhasePoly n) (μ : ℝ) (d : ℕ) (θ : Box a b) :
    (prescription U μ d θ).IsHomogeneous d := by
  rw [prescription,smul_eq_C_mul]
  exact (homogeneousComponent_isHomogeneous d (U θ)).add
    ((radialLayer_degree n d).symbol_homogeneous.C_mul _)

end QG.Approximation
