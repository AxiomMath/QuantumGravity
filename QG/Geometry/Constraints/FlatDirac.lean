import QG.Geometry.Constraints.Clifford
import QG.Geometry.Constraints.ClassicalOperators

/-! The flat Dirac operator on the four real spinor components. -/

noncomputable section

namespace QG.Geometry

open ScalarModel

abbrev SobSpin (s d : ℕ) := SpinIndex → Sob s d

/-- The constant-coefficient Pauli operator gains one weight and loses
one derivative in the completed spaces. -/
def flatDirac (s d : ℕ) : SobSpin (s + 1) d →L[ℝ] SobSpin s (d + 1) :=
  .pi fun r => ∑ i : Axis, ∑ t : SpinIndex,
    pauli i r t • (sobDeriv s d i ∘L ContinuousLinearMap.proj t)

theorem flatDirac_apply (s d : ℕ) (ψ : SobSpin (s + 1) d) (r : SpinIndex) :
    flatDirac s d ψ r = ∑ i, ∑ t, pauli i r t • sobDeriv s d i (ψ t) := by
  simp only [flatDirac, ContinuousLinearMap.pi_apply, sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

/-- The antisymmetric part of the Pauli product drops out against a
quantity symmetric in the two spatial indices. -/
private theorem pauli_contract {V : Type*} [AddCommGroup V] [Module ℝ V]
    (X : Axis → Axis → SpinIndex → V) (hX : ∀ i j t, X i j t = X j i t) (r : SpinIndex) :
    (∑ i, ∑ j, ∑ t, (pauli i * pauli j) r t • X i j t) = ∑ i, X i i r := by
  let lhs := ∑ i, ∑ j, ∑ t, (pauli i * pauli j) r t • X i j t
  have hswap : (∑ i, ∑ j, ∑ t, (pauli j * pauli i) r t • X i j t) = lhs := by
    unfold lhs
    rw [Finset.sum_comm (f := fun i j => ∑ t, (pauli j * pauli i) r t • X i j t)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact Finset.sum_congr rfl fun t _ => congrArg ((pauli i * pauli j) r t • ·) (hX j i t)
  have hdiag (i j : Axis) :
      (∑ t, (pauli i * pauli j + pauli j * pauli i) r t • X i j t) =
        (2 * kr i j) • X i j r := by
    rw [pauli_anticommute]
    have h (t : SpinIndex) :
        ((2 * kr i j) • (1 : EndSpin)) r t • X i j t =
          if r = t then (2 * kr i j) • X i j r else 0 := by
      by_cases hrt : r = t
      · subst t
        simp
      · simp [hrt]
    simp_rw [h, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have htrace (i : Axis) :
      (∑ j, (2 * kr i j) • X i j r) = (2 : ℝ) • X i i r := by
    have h (j : Axis) :
        (2 * kr i j) • X i j r = if i = j then (2 : ℝ) • X i i r else 0 := by
      by_cases hij : i = j
      · subst j
        simp [kr]
      · simp [kr, hij]
    simp_rw [h, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  change lhs = _
  apply smul_right_injective V (by norm_num : (2 : ℝ) ≠ 0)
  change (2 : ℝ) • lhs = (2 : ℝ) • ∑ i, X i i r
  calc
    _ = ∑ i, ∑ j, ∑ t, (pauli i * pauli j + pauli j * pauli i) r t • X i j t := by
      simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, hswap]
      exact two_smul ℝ lhs
    _ = _ := by simp_rw [hdiag, htrace, Finset.smul_sum]

/-- The square of the flat Dirac operator is the scalar Laplacian in each component. -/
theorem flatDirac_sq (s d : ℕ) (ψ : SobSpin (s + 2) d) (r : SpinIndex) :
    flatDirac s (d + 1) (flatDirac (s + 1) d ψ) r = sobLap s d (ψ r) := by
  let X (i j : Axis) (t : SpinIndex) : Sob s (d + 2) :=
    sobDeriv s (d + 1) i (sobDeriv (s + 1) d j (ψ t))
  have hX (i j : Axis) (t : SpinIndex) : X i j t = X j i t :=
    sobDeriv_comm s d i j (ψ t)
  calc
    _ = ∑ i, ∑ j, ∑ t, (pauli i * pauli j) r t • X i j t := by
      simp only [flatDirac_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      simp only [X, Matrix.mul_apply, Finset.sum_smul]
    _ = ∑ i, X i i r := pauli_contract X hX r
    _ = _ := by simp only [X, sobLap, sum_apply, ContinuousLinearMap.comp_apply]

/-- Apply the flat Dirac operator to the source, then invert its scalar
Laplacian componentwise. -/
def diracInv (s : ℕ) : SobSpin (s + 2) 1 →L[ℝ] SobSpin (s + 3) 0 :=
  ContinuousLinearMap.piMap (fun _ => lapInv (s + 1)) ∘L flatDirac (s + 1) 1

theorem diracInv_apply (s : ℕ) (g : SobSpin (s + 2) 1) (r : SpinIndex) :
    diracInv s g r = lapInv (s + 1) (flatDirac (s + 1) 1 g r) := rfl

private theorem forgetOffset_sobLap {s d e : ℕ} (h : e ≤ d) (u : Sob (s + 2) d) :
    sobLap s e (forgetOrder (s + 2) d (s + 2) e u) =
      forgetOrder s (d + 2) s (e + 2) (sobLap s d u) := by
  refine (dense_tests (s + 2) d).induction_on u (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro f
  rw [forgetOrder_test le_rfl h, sobLap_test, sobLap_test,
    forgetOrder_test le_rfl (Nat.add_le_add_right h 2)]

private theorem forgetOffset_injective {s d e : ℕ} (h : e ≤ d) :
    Function.Injective (forgetOrder (s + 1) d (s + 1) e) := by
  intro u v huv
  apply sobValue_injective s d
  ext x
  exact congrFun ((sobValue_forget le_rfl h u).symm.trans
    ((congrArg (fun z => ⇑(sobValue s e z)) huv).trans (sobValue_forget le_rfl h v))) x

private theorem laplace_kernel_offset_one (s : ℕ) (u : Sob (s + 2) 1)
    (hu : sobLap s 1 u = 0) : u = 0 := by
  let v := forgetOrder (s + 2) 1 (s + 2) 0 u
  have hLap : sobLap s 0 v = 0 := by
    dsimp only [v]
    rw [forgetOffset_sobLap (Nat.zero_le 1), hu, map_zero]
  have hv : v = 0 := by rw [← lapInv_sobLap s v, hLap, map_zero]
  apply forgetOffset_injective (s := s + 1) (Nat.zero_le 1)
  exact hv.trans ((forgetOrder (s + 2) 1 (s + 2) 0).map_zero).symm

theorem diracInv_flatDirac (s : ℕ) (ψ : SobSpin (s + 3) 0) :
    diracInv s (flatDirac (s + 2) 0 ψ) = ψ := by
  funext r
  rw [diracInv_apply, flatDirac_sq (s + 1) 0, lapInv_sobLap]

theorem flatDirac_diracInv (s : ℕ) (g : SobSpin (s + 2) 1) :
    flatDirac (s + 2) 0 (diracInv s g) = g := by
  let u := flatDirac (s + 2) 0 (diracInv s g) - g
  have hD : flatDirac (s + 1) 1 u = 0 := by
    dsimp only [u]
    rw [map_sub]
    funext r
    simp only [Pi.sub_apply, Pi.zero_apply, flatDirac_sq (s + 1) 0, diracInv_apply,
      sobLap_lapInv, sub_self]
  funext r
  have hLap : sobLap s 1 (u r) = 0 := by
    rw [← flatDirac_sq s 1, hD, map_zero]
    rfl
  exact sub_eq_zero.mp (laplace_kernel_offset_one s (u r) hLap)

/-- The flat Dirac isomorphism between weighted completions. -/
def diracEquiv (s : ℕ) : SobSpin (s + 3) 0 ≃L[ℝ] SobSpin (s + 2) 1 :=
  ContinuousLinearEquiv.equivOfInverse (flatDirac (s + 2) 0) (diracInv s)
    (diracInv_flatDirac s) (flatDirac_diracInv s)

theorem diracEquiv_apply (s : ℕ) (ψ : SobSpin (s + 3) 0) :
    diracEquiv s ψ = flatDirac (s + 2) 0 ψ := rfl

theorem diracEquiv_symm_apply (s : ℕ) (g : SobSpin (s + 2) 1) (r : SpinIndex) :
    (diracEquiv s).symm g r = lapInv (s + 1) (flatDirac (s + 1) 1 g r) := rfl

end QG.Geometry
