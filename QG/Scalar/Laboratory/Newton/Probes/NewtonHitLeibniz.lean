import QG.Scalar.Laboratory.Newton.Probes.NewtonHitSquare

/-! Evaluate each form bracket inside a common larger square before
using the product rule. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Scattering QG.Spectral
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} (D : NewtonLocalGroup c)

/-- The same self-adjoint compression used in the low-output test. -/
def newtonHitK (m : ℕ) : Op completedHilbert :=
  newtonHitQ m * D.row m * newtonHitQ m

theorem newtonHitK_adj (m : ℕ) : (newtonHitK D m).adjoint = newtonHitK D m := by
  apply LinearMap.IsSymmetric.clm_adjoint_eq
  intro x y
  let Q := newtonHitQ m
  have hQ : Q.adjoint = Q := newtonHitQ_adj m
  change ⟪Q (D.row m (Q x)), y⟫_ℂ = ⟪x, Q (D.row m (Q y))⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right Q (D.row m (Q x)) y,
    ← ContinuousLinearMap.adjoint_inner_left Q (D.row m (Q y)) x, hQ]
  exact symmetricPair (realSymmetric D.generator measurable_id)
    (D.step m (Q x) (newtonHitQ_count c m x)).1 (D.step m (Q y) (newtonHitQ_count c m y)).1

theorem newtonHitK_right {n m : ℕ} (h : n < m) :
    newtonHitK D m * newtonHitQ n = D.row n * newtonHitQ n := by
  unfold newtonHitK
  rw [mul_assoc _ (newtonHitQ m),(newtonHitQ_mul h.le).2]
  ext x
  have hv := newtonHitQ_count c n x
  have he := graphUnique (D.step m _ (finiteCount_mono h.le hv)).1 (D.step n _ hv).1
  change newtonHitQ m (D.row m (newtonHitQ n x)) = D.row n (newtonHitQ n x)
  rw [he]
  exact finiteCount_mono h (D.raises n _ hv)

theorem newtonHitBracket_eq {n m : ℕ} (h : n < m) (A : Op completedHilbert) :
    newtonHitBracket D n A =
      newtonHitQ n * (newtonHitK D m * A - A * newtonHitK D m) * newtonHitQ n := by
  have hAdj : (newtonHitK D m * newtonHitQ n).adjoint =
      (newtonHitQ n).adjoint * (newtonHitK D m).adjoint :=
    ContinuousLinearMap.adjoint_comp _ _
  unfold newtonHitBracket
  dsimp only
  rw [← newtonHitK_right D h,hAdj,newtonHitK_adj,newtonHitQ_adj,mul_sub,sub_mul]
  simp only [mul_assoc]

theorem newtonHitBracket_one (n : ℕ) : newtonHitBracket D n 1 = 0 := by
  rw [newtonHitBracket_eq D (Nat.lt_succ_self n)]
  simp

/-- The interior counts of A and B can differ from that of the
generator. The rule uses any common ceiling for the indicated sides. -/
theorem newtonHitBracket_leibniz {n k : ℕ} (h : n ≤ k) (A B : Op completedHilbert)
    (hA : newtonHitQ n * A * newtonHitQ k = newtonHitQ n * A)
    (hB : newtonHitQ k * (B * newtonHitQ n) = B * newtonHitQ n) :
    newtonHitBracket D n (A * B) =
      newtonHitQ n * newtonHitBracket D k A * (B * newtonHitQ n) +
      newtonHitQ n * A * (newtonHitBracket D k B * newtonHitQ n) := by
  have hK := Nat.lt_succ_self k
  let K := newtonHitK D (k+1)
  have expand : K * (A * B) - A * B * K = (K * A - A * K) * B + A * (K * B - B * K) := by
    rw [sub_mul,mul_sub]
    simp only [mul_assoc]
    abel
  rw [newtonHitBracket_eq D (h.trans_lt hK), newtonHitBracket_eq D hK,
    newtonHitBracket_eq D hK,expand]
  let P := newtonHitQ k
  let Q := newtonHitQ n
  let X := K * A - A * K
  let Y := K * B - B * K
  change Q * (X * B + A * Y) * Q =
    Q * (P * X * P) * (B * Q) + Q * A * (P * Y * P * Q)
  have ⟨hQP,hPQ⟩ : Q * P = Q ∧ P * Q = Q := newtonHitQ_mul h
  rw [← mul_assoc Q (P * X),← mul_assoc Q P X,hQP,mul_assoc _ P (B * Q),hB,
    mul_assoc _ P Q,hPQ,← mul_assoc (Q * A),← mul_assoc (Q * A) P,hA,mul_add,add_mul]
  simp only [mul_assoc,Q]

end QG.Scalar.Laboratory
