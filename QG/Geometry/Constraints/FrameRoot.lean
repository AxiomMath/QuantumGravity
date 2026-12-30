import QG.Geometry.Constraints.SobProduct
import QG.Geometry.Constraints.NormComparison
import QG.Geometry.Constraints.Inversion

/-! Matrix square-root corrections near the identity, with symmetric
input giving a symmetric correction. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Geometry
open ScalarModel

abbrev SobMatrix (s d : ℕ) := Axis → Axis → Sob s d

def matrixValue (s d : ℕ) (A : SobMatrix (s + 1) d) (x : Space3) : Mat3 :=
  Matrix.of fun i j => sobValue s d (A i j) x

private def sobMulZero (s : ℕ) (a b : Sob (s + 1) 0) : Sob (s + 1) 0 :=
  sobMul s 0 0 a b

private def matrixSquare (s : ℕ) (A : SobMatrix (s + 1) 0) : SobMatrix (s + 1) 0 :=
  fun i j => ∑ k : Axis, sobMulZero s (A i k) (A k j)

private def matrixEntry (s : ℕ) (i j : Axis) : SobMatrix (s + 1) 0 →L[ℝ] Sob (s + 1) 0 :=
  ContinuousLinearMap.proj j ∘L ContinuousLinearMap.proj i

private theorem matrixSquareTerm (s : ℕ) (i j k : Axis) :
    AnalyticAt ℝ (fun A : SobMatrix (s + 1) 0 => sobMulZero s (A i k) (A k j)) 0 ∧
      HasFDerivAt (fun A : SobMatrix (s + 1) 0 => sobMulZero s (A i k) (A k j))
        (0 : SobMatrix (s + 1) 0 →L[ℝ] Sob (s + 1) 0) 0 := by
  let E := Sob (s + 1) 0
  let D := (matrixEntry s i k).prod (matrixEntry s k j)
  let B : E →L[ℝ] E →L[ℝ] E := sobMul s 0 0
  have hB : HasFDerivAt (fun xy : E × E => B xy.1 xy.2) (0 : E × E →L[ℝ] E) (D 0) := by
    rw [map_zero]
    convert B.isBoundedBilinearMap.hasFDerivAt (0 : E × E) using 1
    apply ContinuousLinearMap.ext
    intro xy
    simp [IsBoundedBilinearMap.deriv_apply]
  refine ⟨(B.analyticAt_bilinear (D 0)).comp (D.analyticAt 0), ?_⟩
  have h := hB.comp 0 D.hasFDerivAt
  rw [ContinuousLinearMap.zero_comp] at h
  exact h

private theorem matrixSquare_analytic (s : ℕ) : AnalyticAt ℝ (matrixSquare s) 0 := by
  apply AnalyticAt.pi
  intro i
  apply AnalyticAt.pi
  intro j
  exact Finset.analyticAt_fun_sum _ fun k _ => (matrixSquareTerm s i j k).1

private theorem matrixSquare_deriv (s : ℕ) :
    HasFDerivAt (matrixSquare s) (0 : SobMatrix (s + 1) 0 →L[ℝ] SobMatrix (s + 1) 0) 0 := by
  apply hasFDerivAt_pi''
  intro i
  rw [ContinuousLinearMap.comp_zero]
  apply hasFDerivAt_pi''
  intro j
  rw [ContinuousLinearMap.comp_zero]
  have h := HasFDerivAt.fun_sum (u := (Finset.univ : Finset Axis))
    (fun k _ => (matrixSquareTerm s i j k).2)
  rw [Finset.sum_const_zero] at h
  exact h

private def matrixSwap (s : ℕ) : SobMatrix (s + 1) 0 →L[ℝ] SobMatrix (s + 1) 0 :=
  .pi fun i => .pi fun j => ContinuousLinearMap.proj i ∘L ContinuousLinearMap.proj j

private theorem matrixSwap_apply (s : ℕ) (A : SobMatrix (s + 1) 0) (i j : Axis) :
    matrixSwap s A i j = A j i := rfl

private theorem sobMul_comm_zero (s : ℕ) (a b : Sob (s + 1) 0) :
    sobMulZero s a b = sobMulZero s b a := by
  apply sobValue_ext (s := s) (d := 0)
  intro x
  have h₁ := congrFun (sobValue_mul s 0 0 a b) x
  have h₂ := congrFun (sobValue_mul s 0 0 b a) x
  exact h₁.trans ((mul_comm _ _).trans h₂.symm)

private theorem matrixSwap_square (s : ℕ) (A : SobMatrix (s + 1) 0) :
    matrixSwap s (matrixSquare s A) = matrixSquare s (matrixSwap s A) := by
  funext i j
  simp only [matrixSwap_apply, matrixSquare]
  exact Finset.sum_congr rfl fun k _ => sobMul_comm_zero s _ _

private theorem matrixValue_add (s d : ℕ) (A B : SobMatrix (s + 1) d) (x : Space3) :
    matrixValue s d (A + B) x = matrixValue s d A x + matrixValue s d B x := by
  apply Matrix.ext
  intro i j
  exact (sobEval s d x).map_add (A i j) (B i j)

private theorem matrixValue_smul (s d : ℕ) (c : ℝ) (A : SobMatrix (s + 1) d) (x : Space3) :
    matrixValue s d (c • A) x = c • matrixValue s d A x := by
  apply Matrix.ext
  intro i j
  exact (sobEval s d x).map_smul c (A i j)

private theorem matrixValue_square (s : ℕ) (A : SobMatrix (s + 1) 0) (x : Space3) :
    matrixValue s 0 (matrixSquare s A) x = matrixValue s 0 A x * matrixValue s 0 A x := by
  apply Matrix.ext
  intro i j
  simp only [matrixValue, Matrix.mul_apply, Matrix.of_apply, matrixSquare]
  change (sobEval s 0 x) (∑ k : Axis, sobMulZero s (A i k) (A k j)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => congrFun (sobValue_mul s 0 0 (A i k) (A k j)) x

/-- Near the identity, the matrix square root has an analytic Sobolev correction
that preserves symmetry and squares pointwise to the prescribed matrix. -/
theorem frame_root (s : ℕ) :
    ∃ R : SobMatrix (s + 1) 0 → SobMatrix (s + 1) 0, R 0 = 0 ∧ AnalyticAt ℝ R 0 ∧
      ∀ᶠ A in 𝓝 (0 : SobMatrix (s + 1) 0),
        (∀ x, (1 + matrixValue s 0 (R A) x) ^ 2 = 1 + matrixValue s 0 A x) ∧
          ((∀ i j, A i j = A j i) → ∀ i j, R A i j = R A j i) := by
  let V := SobMatrix (s + 1) 0
  let T := matrixSwap s
  let P : V → V := fun v => v + (1 / 2 : ℝ) • matrixSquare s v
  let I := ContinuousLinearMap.id ℝ V
  let L : V →L[ℝ] V := (1 / 2 : ℝ) • I
  have hP0 : P 0 = 0 := by
    have hQ0 : matrixSquare s 0 = 0 := by
      funext i j
      simp [matrixSquare, sobMulZero]
    simp [P, hQ0]
  have ha : AnalyticAt ℝ P 0 :=
    analyticAt_id.add ((matrixSquare_analytic s).const_smul (c := (1 / 2 : ℝ)))
  have hhalf : HasFDerivAt (fun v : V => (1 / 2 : ℝ) • matrixSquare s v) (0 : V →L[ℝ] V) 0 := by
    have h := L.hasFDerivAt.comp 0 (matrixSquare_deriv s)
    rw [ContinuousLinearMap.comp_zero] at h
    exact h
  have hd : HasFDerivAt P (ContinuousLinearMap.id ℝ V) 0 := by
    have h := I.hasFDerivAt.fun_add hhalf
    rw [add_zero] at h
    exact h
  obtain ⟨H, hH, hH0, _, hleft, hright⟩ :=
    analytic_inverse (A := ContinuousLinearEquiv.refl ℝ V) ha hd
  rw [hP0] at hH hH0 hright
  let R : V → V := H ∘ L
  have hR0 : R 0 = 0 := by simp [R, hH0]
  have hHL : AnalyticAt ℝ H (L 0) := by simpa only [map_zero] using hH
  have hR : AnalyticAt ℝ R 0 := hHL.comp (L.analyticAt 0)
  refine ⟨R, hR0, hR, ?_⟩
  have hL : Tendsto L (𝓝 (0 : V)) (𝓝 (0 : V)) := by
    have hc : ContinuousAt L (0 : V) := L.continuous.continuousAt
    simpa only [map_zero] using hc.tendsto
  have hRT : Tendsto (fun A : V => T (R A)) (𝓝 (0 : V)) (𝓝 (0 : V)) := by
    have hc : ContinuousAt T (0 : V) := T.continuous.continuousAt
    have hr : Tendsto R (𝓝 (0 : V)) (𝓝 (0 : V)) := by
      simpa only [hR0] using hR.continuousAt.tendsto
    simpa only [Function.comp_def, map_zero] using hc.tendsto.comp hr
  filter_upwards [hL.eventually hright, hRT.eventually hleft] with A hA hAT
  have hPA : P (R A) = L A := hA
  constructor
  · intro x
    have he : R A + (1 / 2 : ℝ) • matrixSquare s (R A) = (1 / 2 : ℝ) • A := hPA
    have h₂ := congrArg (fun v : V => (2 : ℝ) • v) he
    have hquad : (2 : ℝ) • R A + matrixSquare s (R A) = A := by
      simpa only [smul_add, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] using h₂
    have hx := congrArg (fun M => matrixValue s 0 M x) hquad
    change matrixValue s 0 ((2 : ℝ) • R A + matrixSquare s (R A)) x =
      matrixValue s 0 A x at hx
    rw [matrixValue_add, matrixValue_smul, matrixValue_square] at hx
    calc
      _ = 1 + ((2 : ℝ) • matrixValue s 0 (R A) x +
          matrixValue s 0 (R A) x * matrixValue s 0 (R A) x) := by
        simp only [pow_two, add_mul, mul_add, one_mul, mul_one, two_smul]
        ac_rfl
      _ = _ := congrArg (fun M : Mat3 => 1 + M) hx
  · intro hsym i j
    have hT : T A = A := funext fun i => funext fun j => (hsym i j).symm
    have hPT : P (T (R A)) = T (P (R A)) := by
      simp only [P, map_add, map_smul]
      rw [matrixSwap_square s (R A)]
    have hfix : P (T (R A)) = L A := by
      rw [hPT, hPA]
      change T ((1 / 2 : ℝ) • A) = (1 / 2 : ℝ) • A
      rw [map_smul, hT]
    have hswap : R A = T (R A) := by
      change H (P (T (R A))) = T (R A) at hAT
      rw [hfix] at hAT
      exact hAT
    exact congrArg (fun M : V => M i j) hswap

end QG.Geometry
