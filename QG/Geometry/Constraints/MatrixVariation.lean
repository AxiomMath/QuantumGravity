import QG.Geometry.Constraints.FrameConstraints

/-! Matrix first variations in the real parameter, entry by entry.
The volume and inverse formulas require invertibility only at the
point of differentiation. -/

noncomputable section
open Matrix Filter
open scoped Topology
namespace QG.Geometry
open ScalarModel

def MatVariation (A : ℝ → Mat3) (D : Mat3) : Prop :=
  ∀ i j, HasDerivAt (fun t => A t i j) (D i j) 0

namespace MatVariation

variable {A B : ℝ → Mat3} {D F : Mat3}

theorem const (A : Mat3) : MatVariation (fun _ => A) 0 :=
  fun _ _ => hasDerivAt_const _ _

theorem mul (ha : MatVariation A D) (hb : MatVariation B F) :
    MatVariation (fun t => A t * B t) (D * B 0 + A 0 * F) := by
  intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (ha i k).mul (hb k j)

theorem dot (ha : MatVariation A D) (hb : MatVariation B F) :
    HasDerivAt (fun t => dot3 (A t) (B t))
      (dot3 D (B 0) + dot3 (A 0) F) 0 := by
  simp only [dot3, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => (ha i j).mul (hb i j)

private def determinant : ContinuousMultilinearMap ℝ (fun _ : Axis => Axis → ℝ) ℝ where
  toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap
  cont := continuous_id.matrix_det

private theorem det_rows (ha : MatVariation A D) :
    HasDerivAt (fun t => (A t).det)
      (∑ k, ((A 0).updateRow k (D k)).det) 0 := by
  have h : HasDerivAt (fun t i j => A t i j) (fun i j => D i j) 0 :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ha i j
  have hd := (determinant.hasFDerivAt _).comp_hasDerivAt 0 h
  rw [ContinuousMultilinearMap.linearDeriv_apply] at hd
  exact hd

private theorem det_row (M D : Mat3) (hu : IsUnit M.det) (k : Axis) :
    (M.updateRow k (D k)).det = (D * M⁻¹) k k * M.det := by
  have hp : D * M⁻¹ * M = D := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  have hr : D k = ∑ j, (D * M⁻¹) k j • M j := by
    funext i
    calc
      _ = (D * M⁻¹ * M) k i := congrArg (fun A : Mat3 => A k i) hp.symm
      _ = _ := by simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hr, Matrix.det_updateRow_sum, smul_eq_mul]

theorem det (ha : MatVariation A D) (hp : 0 < (A 0).det) :
    HasDerivAt (fun t => (A t).det) ((D * (A 0)⁻¹).trace * (A 0).det) 0 := by
  simpa only [det_row _ D (isUnit_iff_ne_zero.mpr hp.ne'), ← Finset.sum_mul, Matrix.trace,
    Matrix.diag_apply] using ha.det_rows

theorem volume (ha : MatVariation A D) (hs : (A 0).IsSymm) (hp : 0 < (A 0).det) :
    HasDerivAt (fun t => Real.sqrt (A t).det)
      (Real.sqrt (A 0).det * (dot3 (A 0)⁻¹ D / 2)) 0 := by
  have hd := (ha.det hp).sqrt hp.ne'
  convert hd using 1
  rw [dot3_trace, hs.inv.eq, Matrix.trace_mul_comm D]
  have hn := (Real.sqrt_pos.mpr hp).ne'
  field_simp
  rw [Real.sq_sqrt hp.le, mul_comm]

private theorem diff_det (hd : ∀ i j, DifferentiableAt ℝ (fun t => A t i j) 0) :
    DifferentiableAt ℝ (fun t => (A t).det) 0 := by
  let M : Mat3 := Matrix.of fun i j => deriv (fun t => A t i j) 0
  have hm : MatVariation A M := fun i j => (hd i j).hasDerivAt
  exact hm.det_rows.differentiableAt

private theorem diff_inv (ha : MatVariation A D) (hp : 0 < (A 0).det) (i j : Axis) :
    DifferentiableAt ℝ (fun t => (A t)⁻¹ i j) 0 := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((ha.det hp).differentiableAt.inv hp.ne').mul (diff_det ?_)
  intro a b
  by_cases he : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact differentiableAt_const _
  · simpa only [Matrix.updateRow_ne he] using (ha a b).differentiableAt

theorem inv (ha : MatVariation A D) (hp : 0 < (A 0).det) :
    MatVariation (fun t => (A t)⁻¹) (-((A 0)⁻¹ * D * (A 0)⁻¹)) := by
  let M : Mat3 := Matrix.of fun i j => deriv (fun t => (A t)⁻¹ i j) 0
  have hm : MatVariation (fun t => (A t)⁻¹) M := fun i j => (ha.diff_inv hp i j).hasDerivAt
  have he : ∀ᶠ t in 𝓝 0, A t * (A t)⁻¹ = 1 := by
    filter_upwards [(ha.det hp).continuousAt.eventually (lt_mem_nhds hp)] with t ht
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (ne_of_gt ht))
  have hz : D * (A 0)⁻¹ + A 0 * M = 0 := by
    ext i j
    exact ((ha.mul hm i j).congr_of_eventuallyEq
      (show (fun _ => (1 : Mat3) i j) =ᶠ[𝓝 0] _ from he.mono fun t h =>
        congrArg (fun B : Mat3 => B i j) h.symm)).unique (hasDerivAt_const _ _)
  have hM : M = -((A 0)⁻¹ * D * (A 0)⁻¹) := by
    have h := congrArg ((A 0)⁻¹ * ·) (eq_neg_of_add_eq_zero_right hz)
    rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hp.ne'),
      Matrix.one_mul, mul_neg, ← Matrix.mul_assoc] at h
  rwa [← hM]

theorem density (ha : MatVariation A D) (hs : (A 0).IsSymm) (hp : 0 < (A 0).det) :
    MatVariation (fun t => Real.sqrt (A t).det • (A t)⁻¹)
      (Real.sqrt (A 0).det • ((dot3 (A 0)⁻¹ D / 2) • (A 0)⁻¹ - (A 0)⁻¹ * D * (A 0)⁻¹)) := by
  intro i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  convert (ha.volume hs hp).mul (ha.inv hp i j) using 1
  simp only [Matrix.neg_apply]
  ring

end MatVariation
end QG.Geometry
