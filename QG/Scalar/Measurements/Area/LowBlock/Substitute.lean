import QG.Scalar.Measurements.Area.LowBlock.CartesianMonomials
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Degrees

/-! Cartesian substitution in the three radii and the marked numerator. -/

noncomputable section

namespace QG.Scalar.Measurements.Area.LowBlock

open ScalarModel MvPolynomial

set_option maxHeartbeats 950000

theorem totalDegree_substitute {α β : Type*} (P : MvPolynomial α ℝ)
    (f : α → MvPolynomial β ℝ) {d : ℕ} (hf : ∀ i, (f i).totalDegree ≤ d) :
    (bind₁ f P).totalDegree ≤ P.totalDegree * d := by
  conv_lhs => rw [P.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ m.support, m i * d := Finset.sum_le_sum fun i _ =>
      (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hf i))
    _ ≤ P.totalDegree * d := by
      rw [← Finset.sum_mul]
      exact Nat.mul_le_mul_right d (le_totalDegree hm)

theorem eval_substitute {α β : Type*} (P : MvPolynomial α ℝ)
    (f : α → MvPolynomial β ℝ) (x : β → ℝ) :
    eval x (bind₁ f P) = eval (fun i => eval x (f i)) P :=
  aeval_bind₁ x f P

abbrev PairPolynomial := MvPolynomial (Axis ⊕ Axis) ℝ

def pairPoint (x y : Space3) : (Axis ⊕ Axis) → ℝ := Sum.elim (fun i => x i) (fun i => y i)

def leftX (i : Axis) : PairPolynomial := X (.inl i)
def rightX (i : Axis) : PairPolynomial := X (.inr i)
def closingX (i : Axis) : PairPolynomial := -leftX i - rightX i

def normPoly {α : Type*} (g : Axis → MvPolynomial α ℝ) := ∑ i, g i ^ 2

theorem eval_normPoly {α : Type*} (g : Axis → MvPolynomial α ℝ) (z : α → ℝ)
    (x : Space3) (h : ∀ i, eval z (g i) = x i) : eval z (normPoly g) = ‖x‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,normPoly,map_sum]
  simp only [map_pow,h]

theorem normPoly_degree {α : Type*} (g : Axis → MvPolynomial α ℝ)
    (h : ∀ i, (g i).totalDegree ≤ 1) : (normPoly g).totalDegree ≤ 2 := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (h i))

theorem closingX_degree (i : Axis) : (closingX i).totalDegree ≤ 1 := by
  refine (totalDegree_sub _ _).trans ?_
  simp only [leftX,rightX,totalDegree_neg,totalDegree_X,max_self,le_refl]

theorem eval_closingX (x y : Space3) (i : Axis) :
    eval (pairPoint x y) (closingX i) = (-x-y) i := by
  rw [closingX,leftX,rightX,map_sub,map_neg,eval_X,eval_X]
  rfl

def radiusCoordinates : Fin 3 → PairPolynomial :=
  ![normPoly leftX,normPoly rightX,normPoly closingX]

theorem radiusCoordinates_degree (i : Fin 3) : (radiusCoordinates i).totalDegree ≤ 2 := by
  fin_cases i
  · exact normPoly_degree leftX (fun _ => (totalDegree_X _).le)
  · exact normPoly_degree rightX (fun _ => (totalDegree_X _).le)
  · exact normPoly_degree closingX closingX_degree

theorem eval_radiusCoordinates (x y : Space3) :
    (fun i => eval (pairPoint x y) (radiusCoordinates i)) = ![‖x‖^2,‖y‖^2,‖-x-y‖^2] := by
  funext i
  fin_cases i
  · exact eval_normPoly leftX _ x (fun _ => eval_X _)
  · exact eval_normPoly rightX _ y (fun _ => eval_X _)
  · exact eval_normPoly closingX _ _ (eval_closingX x y)

def cartPower {α : Type*} {d : ℕ} (a : CartIndex d) (f : Axis → MvPolynomial α ℝ) :=
  ∏ i, f i ^ (a i : ℕ)

theorem cartPower_degree {α : Type*} {d : ℕ} (a : CartIndex d)
    (f : Axis → MvPolynomial α ℝ) (h : ∀ i, (f i).totalDegree ≤ 1) :
    (cartPower a f).totalDegree ≤ 3*d := by
  refine (totalDegree_finsetProd _ _).trans ?_
  have he : 3*d = ∑ _ : Axis, d := by simp [Axis]
  rw [he]
  apply Finset.sum_le_sum
  intro i _
  refine (totalDegree_pow _ _).trans ?_
  exact (Nat.mul_le_mul_left _ (h i)).trans (by rw [mul_one]; exact Nat.le_of_lt_succ (a i).isLt)

def cartesianSymbol {d : ℕ} (a : CartIndex d) (i j : Axis) (P : MvPolynomial (Fin 3) ℝ) :
    PairPolynomial :=
  closingX i * closingX j * cartPower a closingX * bind₁ radiusCoordinates P

theorem cartesianSymbol_degree {d : ℕ} (a : CartIndex d) (i j : Axis)
    (P : MvPolynomial (Fin 3) ℝ) :
    (cartesianSymbol a i j P).totalDegree ≤ 2+3*d+P.totalDegree*2 := by
  refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_
    (totalDegree_substitute P _ radiusCoordinates_degree))
  refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ (cartPower_degree a _ closingX_degree))
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (closingX_degree i) (closingX_degree j))

theorem eval_cartesianSymbol {d : ℕ} (a : CartIndex d) (i j : Axis) (P : MvPolynomial (Fin 3) ℝ)
    (x y : Space3) : eval (pairPoint x y) (cartesianSymbol a i j P) =
      (-x-y) i * (-x-y) j * cartMonomial a (-x-y) *
        eval ![‖x‖^2,‖y‖^2,‖-x-y‖^2] P := by
  unfold cartesianSymbol cartPower
  simp only [map_mul,map_prod,map_pow,eval_substitute,eval_closingX,eval_radiusCoordinates]
  rfl

end QG.Scalar.Measurements.Area.LowBlock
