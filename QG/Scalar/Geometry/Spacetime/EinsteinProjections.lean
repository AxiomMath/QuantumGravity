import QG.Scalar.Geometry.Spacetime.ADMAlgebra

/-! Algebraic sufficiency of the spatial Ricci and the normal Einstein projections. -/

noncomputable section
open QG.ScalarModel Matrix
open scoped Classical Matrix

namespace QG.Scalar.Geometry.ADM

/-- The coordinate components of the lapse times the future unit normal. -/
def normalMultiple (V : Axis → ℝ) : Form4 := Fin.cases 1 (-V)

def traceAdjust (G S : Tensor) : Tensor := S - (contract G⁻¹ S / 2) • G

def scalarDyad (φ : Function4) (x : Four) : Tensor :=
  Matrix.of fun i j => d4 φ i x * d4 φ j x

def ricciResidual (c : Constants) (g : Metric4) (φ : Function4) (x : Four) : Tensor :=
  ricci g x - (c.gamma / 2) • scalarDyad φ x

private theorem inv_assemble_time_time {h : Mat3} {N : ℝ} (V : Axis → ℝ)
    (hh : h.PosDef) (hn : 0 < N) : (assemble h N V)⁻¹ 0 0 = -(1 / N ^ 2) := by
  have he := congrFun (inv_assemble_mulVec h N V hh hn (Pi.single 0 1)) (0 : Index)
  simp only [mulVec_single_one, col_apply, Fin.cases_zero, Pi.single_eq_same,
    Pi.single_eq_of_ne (Fin.succ_ne_zero _), mul_zero, Finset.sum_const_zero, sub_zero] at he
  rw [he]
  ring

private theorem normalMultiple_norm {h : Mat3} (N : ℝ) (V : Axis → ℝ) (hh : h.IsSymm) :
    normalMultiple V ⬝ᵥ (assemble h N V *ᵥ normalMultiple V) = -(N ^ 2) := by
  have hz : (fun i : Axis => normalMultiple V i.succ + V i * normalMultiple V 0) = 0 := by
    funext i
    change -V i + V i * 1 = 0
    ring
  rw [assemble_mulVec h N V hh (normalMultiple V), hz, mulVec_zero, dotProduct, Fin.sum_univ_succ]
  simp [normalMultiple]

theorem zero_of_einstein_projections {h : Mat3} {N : ℝ} {V : Axis → ℝ}
    (hh : h.PosDef) (hn : 0 < N) (S : Tensor)
    (hspace : ∀ i j : Axis, S i.succ j.succ = 0)
    (hleft : ∀ j : Axis, (normalMultiple V ᵥ* S) j.succ = 0)
    (hright : ∀ i : Axis, (S *ᵥ normalMultiple V) i.succ = 0)
    (hnormal : normalMultiple V ⬝ᵥ (traceAdjust (assemble h N V) S *ᵥ normalMultiple V) = 0) :
    S = 0 := by
  have hl (j : Axis) : S 0 j.succ = 0 := by
    have hz := hleft j
    rw [vecMul, dotProduct, Fin.sum_univ_succ] at hz
    simpa only [normalMultiple, Fin.cases_zero, one_mul, hspace,
      mul_zero, Finset.sum_const_zero, add_zero] using hz
  have hr (i : Axis) : S i.succ 0 = 0 := by
    have hz := hright i
    rw [mulVec, dotProduct, Fin.sum_univ_succ] at hz
    simpa only [normalMultiple, Fin.cases_zero, mul_one, hspace,
      zero_mul, Finset.sum_const_zero, add_zero] using hz
  have htr : contract (assemble h N V)⁻¹ S = -(1 / N ^ 2) * S 0 0 := by
    have hs (i : Axis) : ∑ j : Index, (assemble h N V)⁻¹ i.succ j * S i.succ j = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [hr, hspace, mul_zero, Finset.sum_const_zero, add_zero]
    rw [contract, Fin.sum_univ_succ]
    simp only [hs, Finset.sum_const_zero, add_zero]
    rw [Fin.sum_univ_succ]
    simp only [hl, mul_zero, Finset.sum_const_zero, add_zero, inv_assemble_time_time V hh hn]
  have hnn : normalMultiple V ⬝ᵥ (S *ᵥ normalMultiple V) = S 0 0 := by
    rw [dotProduct, Fin.sum_univ_succ]
    simp only [normalMultiple, Fin.cases_zero, hright, mul_zero, Finset.sum_const_zero,
      add_zero, one_mul]
    rw [mulVec, dotProduct, Fin.sum_univ_succ]
    simp only [normalMultiple, Fin.cases_zero, hl, zero_mul, Finset.sum_const_zero, add_zero,
      mul_one]
  rw [traceAdjust, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    hnn, normalMultiple_norm N V (isHermitian_iff_isSymm.mp hh.1), htr, smul_eq_mul] at hnormal
  have ht : S 0 0 = 0 := by
    have he : S 0 0 - (-(1 / N ^ 2) * S 0 0 / 2) * -(N ^ 2) = S 0 0 / 2 := by
      field_simp [hn.ne']
      ring
    linarith only [hnormal, he]
  ext i j
  refine Fin.cases (Fin.cases ht hl j) (fun a => Fin.cases (hr a) (hspace a) j) i

theorem fieldEq_of_ricciResidual {c : Constants} {g : Metric4} {φ : Function4} {x : Four}
    (hRicci : ricciResidual c g φ x = 0) (hBox : box g φ x = 0) :
    fieldEq c g φ x = 0 := by
  have hr := sub_eq_zero.mp hRicci
  have hc : c.gamma ≠ 0 := (show 0 < c.gamma from by
    unfold Constants.gamma
    exact mul_pos (mul_pos (by norm_num) Real.pi_pos) c.gravity).ne'
  have hEin : ein g x = (c.gamma / 2) • stress g φ x := by
    unfold ein stress
    change _ = (c.gamma / 2) • (scalarDyad φ x -
      (contract (g x)⁻¹ (scalarDyad φ x) / 2) • g x)
    rw [hr, smul_sub, smul_smul]
    congr 2
    rw [← mul_div_assoc]
    congr 1
    simp only [contract, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [ScalarModel.fieldEq, hBox, hEin, smul_smul]
  have he : (-c.gamma⁻¹) * (c.gamma / 2) = -(2 : ℝ)⁻¹ := by
    field_simp
  rw [he, neg_smul, neg_add_cancel, raise, Matrix.mul_zero, Matrix.zero_mul]
  rfl

end QG.Scalar.Geometry.ADM
