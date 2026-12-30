import QG.Scalar.Geometry.Spacetime.ADMGauss

/-! The three ADM projections suffice for the full Einstein–scalar equation. -/

noncomputable section
open Filter QG.ScalarModel Matrix
open scoped Classical Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.ADM

private theorem frameEntry (Q A : Tensor) (i j : Index) :
    (Qᵀ * A * Q) i j = (fun a => Q a i) ⬝ᵥ (A *ᵥ fun a => Q a j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mulVec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

private theorem frameColumn (V : Axis → Function4) (x : Four) (i : Index) :
    (fun a => admFrame V x a i) =
      Fin.cases (normalMultiple fun a => V a x) (fun b => Pi.single b.succ 1) i := by
  refine Fin.cases ?_ (fun b => ?_) i
  · funext a
    exact Fin.cases rfl (fun _ => rfl) a
  · funext a
    refine Fin.cases ?_ (fun k => ?_) a
    · simp [admFrame, shiftFrame, eq_comm (a := (0 : Index)), Fin.succ_ne_zero]
    · change (1 : Mat3) k b = (Pi.single b.succ 1 : Form4) k.succ
      simp [Matrix.one_apply, Pi.single_apply]

private theorem frameNormalSpatial (V : Axis → Function4) (x : Four) (A : Tensor)
    (j : Axis) :
    ((admFrame V x)ᵀ * A * admFrame V x) 0 j.succ =
      (normalMultiple (fun b => V b x) ᵥ* A) j.succ := by
  rw [frameEntry, frameColumn V x 0, frameColumn V x j.succ]
  rw [Fin.cases_zero, Fin.cases_succ, Matrix.mulVec_single_one]
  rfl

private theorem frameNormal (V : Axis → Function4) (x : Four) (A : Tensor) :
    ((admFrame V x)ᵀ * A * admFrame V x) 0 0 =
      normalMultiple (fun b => V b x) ⬝ᵥ (A *ᵥ normalMultiple (fun b => V b x)) := by
  rw [frameEntry, frameColumn V x 0, Fin.cases_zero]

private theorem traceAdjust_residual (c : Constants) (g : Metric4) (φ : Function4) (x : Four) :
    traceAdjust (g x) (ricciResidual c g φ x) = ein g x - (c.gamma / 2) • stress g φ x := by
  let R := ScalarModel.ricci g x
  let D := scalarDyad φ x
  have hct : contract (g x)⁻¹ (R - (c.gamma / 2) • D) =
      contract (g x)⁻¹ R - (c.gamma / 2) * contract (g x)⁻¹ D := by
    simp only [contract, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  change R - (c.gamma / 2) • D - (contract (g x)⁻¹ (R - (c.gamma / 2) • D) / 2) • g x =
    R - (contract (g x)⁻¹ R / 2) • g x -
      (c.gamma / 2) • (D - (contract (g x)⁻¹ D / 2) • g x)
  rw [hct, sub_div, sub_smul, smul_sub, smul_smul, ← mul_div_assoc]
  abel

theorem RegularADM.fieldEq_of_projections {h : Four → Mat3} {N φ : Function4}
    {V : Axis → Function4} {x : Four} (H : RegularADM h N V x) (c : Constants)
    (hSpace : let g := admMetric h N V
      ∀ i j : Axis, ScalarModel.ricci g x i.succ j.succ =
        (c.gamma / 2) * (d4 φ i.succ x * d4 φ j.succ x))
    (hMixed : let Q := admFrame V x
      let g := admMetric h N V
      ∀ j : Axis, (Qᵀ * ScalarModel.ricci g x * Q) 0 j.succ =
        (c.gamma / 2) * (normalD V φ x * d4 φ j.succ x))
    (hNormal : let Q := admFrame V x
      let g := admMetric h N V
      (Qᵀ * ein g x * Q) 0 0 =
        (c.gamma / 2) * (Qᵀ * stress g φ x * Q) 0 0)
    (hBox : box (admMetric h N V) φ x = 0) :
    fieldEq c (admMetric h N V) φ x = 0 := by
  let g := admMetric h N V
  let Q := admFrame V x
  let S := ricciResidual c g φ x
  let n := normalMultiple (fun b => V b x)
  have hD : (scalarDyad φ x).IsSymm := by
    ext i j
    simp [scalarDyad, mul_comm]
  have hS : S.IsSymm := H.ricci_symmetry.sub (hD.smul _)
  have hLeft (j : Axis) : (n ᵥ* S) j.succ = 0 := by
    rw [← frameNormalSpatial]
    change (Qᵀ * (ScalarModel.ricci g x - (c.gamma / 2) • scalarDyad φ x) * Q) 0 j.succ = 0
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hMixed, show Qᵀ * scalarDyad φ x * Q = _ from frameScalarDyad]
    exact sub_self _
  have hRight (i : Axis) : (S *ᵥ n) i.succ = 0 := by
    rw [← hS.eq, Matrix.mulVec_transpose]
    exact hLeft i
  apply fieldEq_of_ricciResidual _ hBox
  refine zero_of_einstein_projections H.positive.self_of_nhds.1 H.positive.self_of_nhds.2 S
    (fun i j => sub_eq_zero.mpr (hSpace i j)) hLeft hRight ?_
  change n ⬝ᵥ (traceAdjust (g x) S *ᵥ n) = 0
  rw [← frameNormal, traceAdjust_residual]
  change (Qᵀ * (ein g x - (c.gamma / 2) • stress g φ x) * Q) 0 0 = 0
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  exact sub_eq_zero.mpr hNormal

end QG.Scalar.Geometry.ADM
