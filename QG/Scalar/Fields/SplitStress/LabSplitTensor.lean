import QG.Canonical.AppliedStress

/-! The laboratory frame row for operators on the common fifth graph. -/

noncomputable section

open scoped BigOperators InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab Canonical.AppliedStress

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- Apply the real coefficients of `Lab.frameRow` to the operator entries. -/
def labSplitTensor (A : Index → Index → fifth x →ₗ[ℂ] x.H.E)
    (i j : Index) : fifth x →ₗ[ℂ] x.H.E :=
  let t := ∑ k : Axis, A k.succ k.succ
  Fin.cases (Fin.cases ((1 / 2 : ℝ) • (A 0 0 + t)) (fun k => A 0 k.succ))
    (fun k => Fin.cases (A 0 k.succ)
      (fun l => A k.succ l.succ + (kr k l / 2) • (A 0 0 - t))) i j

/-- The frame row is symmetric on the common graph when its operator entries are. -/
theorem labSplitTensor_symmetric (A : Index → Index → fifth x →ₗ[ℂ] x.H.E)
    (hA : ∀ k l (v u : fifth x), ⟪v.val, A k l u⟫_ℂ = ⟪A k l v, u.val⟫_ℂ)
    (i j : Index) (v u : fifth x) :
    ⟪v.val, labSplitTensor A i j u⟫_ℂ = ⟪labSplitTensor A i j v, u.val⟫_ℂ := by
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [labSplitTensor, Fin.cases_zero, Fin.cases_succ, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply,
      inner_smul_left_eq_smul, inner_smul_right_eq_smul, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, sum_inner, inner_sum, hA]

/-- The real diagonal uses the scalar frame row of the corresponding tensor. -/
theorem labSplitTensor_diagonal (A : Index → Index → fifth x →ₗ[ℂ] x.H.E)
    (v : fifth x) (B : Tensor) (hB : ∀ k l, (⟪v.val, A k l v⟫_ℂ).re = B k l)
    (i j : Index) :
    (⟪v.val, labSplitTensor A i j v⟫_ℂ).re = frameRow B i j := by
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [labSplitTensor, frameRow, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
      LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply,
      inner_smul_right_eq_smul, inner_add_right, inner_sub_right, inner_sum,
      Complex.smul_re, Complex.add_re, Complex.sub_re, Complex.re_sum, smul_eq_mul, hB] <;>
    ring

/-- Entrywise continuity of the graph action passes to the frame row. -/
theorem labSplitTensor_continuousOn
    (P : Mat3 × ℝ × Space3 → Index → Index → fifth x →ₗ[ℂ] x.H.E)
    (hP : ∀ k l (v : fifth x), ContinuousOn (fun p => P p k l v) {p | p.1.PosDef})
    (i j : Index) (v : fifth x) :
    ContinuousOn (fun p => labSplitTensor (P p) i j v) {p | p.1.PosDef} := by
  have ht : ContinuousOn (fun p => ∑ k : Axis, P p k.succ k.succ v) {p | p.1.PosDef} :=
    continuousOn_finsetSum _ (fun k _ => hP k.succ k.succ v)
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero =>
      simpa only [labSplitTensor, Fin.cases_zero, LinearMap.smul_apply, LinearMap.add_apply,
        LinearMap.sum_apply, Pi.add_def, Pi.smul_def] using ((hP 0 0 v).add ht).const_smul (1 / 2 : ℝ)
    | succ l => exact hP 0 l.succ v
  | succ k =>
    cases j using Fin.cases with
    | zero => exact hP 0 k.succ v
    | succ l =>
      simpa only [labSplitTensor, Fin.cases_succ, LinearMap.smul_apply, LinearMap.add_apply,
        LinearMap.sub_apply, LinearMap.sum_apply, Pi.add_def, Pi.sub_def, Pi.smul_def] using
        (hP k.succ l.succ v).add (((hP 0 0 v).sub ht).const_smul (kr k l / 2))

end QG.Scalar.Fields
