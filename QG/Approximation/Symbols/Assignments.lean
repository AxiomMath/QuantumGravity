import QG.Approximation.Symbols.Selection

/-! Expand the ordered product over every tag assignment. The Gram test eliminates all terms except the identity, including assignments which repeat a tag. -/

noncomputable section
open Set Filter Finset
open scoped Topology
namespace QG.Approximation
open ScalarModel

variable {n a b g s d : ℕ} {δ ε : ℝ}

namespace Arrangement
variable (P : Arrangement a b n) (D : Direction) (c : Constants) (A : ℕ)
  (z : Grid n g s) (y : Grid n g s)

def mass (δ : ℝ) (k : Momenta n) :=
  ∏ i, Profile.weight a b δ (P.center i) (k i)

theorem mass_nonneg (δ : ℝ) (k : Momenta n) : 0 ≤ P.mass δ k :=
  prod_nonneg fun _ _ => Profile.weight_pos ..

theorem mass_center (δ : ℝ) : P.mass δ P.center = 1 :=
  prod_eq_one fun i _ => Profile.weight_center a b δ (P.nonzero i)

theorem mass_continuous (δ : ℝ) : Continuous (P.mass δ) :=
  continuous_finsetProd _ fun i _ =>
    (Profile.weight_regular a b δ (P.nonzero i)).comp (continuous_apply i)

def sectionValue (θ : Box a b) (k : Momenta n) (i j : Fin n) :=
  amplitude c (z i).field (k i) (k (P.probe i))
    (ideal D A (P.tag z j) (z i).field (y i) (θ,k i))

theorem section_sum (δ : ℝ) (θ : Box a b) (k : Momenta n) (i : Fin n) :
    amplitude c (z i).field (k i) (k (P.probe i))
      (ideal D A (P.additions z δ) (z i).field (y i) (θ,k i)) =
    ∑ j, (Profile.weight a b δ (P.center j) (k i) : ℂ) *
      P.sectionValue D c A z y θ k i j := by
  rw [additions,ideal_sum,amplitude_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [narrowTag,Profile.ideal_weight,amplitude_smul]
  rfl

theorem isolated_product (θ : Box a b) (k : Momenta n)
    (h : ∀ σ : Fin n → Fin n, (∀ i, Profile.weight a b δ (P.center (σ i)) (k i) ≠ 0) →
       σ = id) :
    (∏ i, amplitude c (z i).field (k i) (k (P.probe i))
      (ideal D A (P.additions z δ) (z i).field (y i) (θ,k i))) =
    ↑(P.mass δ k) * P.output D c A z y θ k := by
  simp_rw [section_sum]
  rw [Fintype.prod_sum,sum_eq_single id]
  · rw [prod_mul_distrib,mass,Complex.ofReal_prod]
    rfl
  · intro σ _ hn
    obtain ⟨i,hi⟩ : ∃ i, Profile.weight a b δ (P.center (σ i)) (k i) = 0 := by
      by_contra! he
      exact hn (h σ he)
    exact prod_eq_zero (mem_univ i) (by rw [hi,Complex.ofReal_zero,zero_mul])
  simp

theorem pointwise {x : Table n g s a b}
    (G : Pattern n) (hG : ordering z G)
    (θ : Box a b) (k : Momenta n)
    (h : ∀ σ, (∀ i, Profile.weight a b δ (P.center (σ i)) (k i) ≠ 0) →
      P.accurate D c A z x ε σ y θ k) :
    ‖(↑(P.constant c A z) : ℂ)⁻¹ *
      G.response P.probe c (fun i v => ideal D A (P.additions z δ) (G.field i) (y i) (θ,v)) k -
      ↑(P.mass δ k * x y θ)‖ ≤ ε * P.mass δ k := by
  unfold ordering at hG
  simp only [Pattern.response,hG]
  rw [P.isolated_product D c A z y θ k (fun σ he => (h σ he).1),
    mul_left_comm,Complex.ofReal_mul,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (P.mass_nonneg ..),mul_comm ε]
  by_cases h0 : P.mass δ k = 0
  · rw [h0,zero_mul,zero_mul]
  have hi := prod_ne_zero_iff.mp h0
  exact mul_le_mul_of_nonneg_left (h id (fun i => hi i (mem_univ _))).2.le (P.mass_nonneg ..)

end Arrangement
end QG.Approximation
