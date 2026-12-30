import QG.Scalar.Geometry.Spacetime.ADMRicci
import QG.Geometry.Constraints.LocalGenerator

/-! The Legendre relation between the covariant second fundamental form and
the contravariant ADM momentum density. -/

noncomputable section
open Filter QG.ScalarModel QG.Geometry Matrix
open scoped Classical Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.ADM

def canonicalSecondForm (γ : ℝ) (h P : Mat3) : Mat3 :=
  (γ / Real.sqrt h.det) • (h * P * h - (dot3 h P / 2) • h)

theorem RegularADM.secondForm_eq {h : ScalarModel.Four → Mat3} {N : Function4} {V : Axis → Function4}
    {t : ℝ} {r : Space3} (H : RegularADM h N V (t, r)) (γ : ℝ) (P : Mat3)
    (hRate : ∀ i j : Axis, HasDerivAt (fun s => h (s, r) i j)
      (N (t, r) * Hamiltonian.speed γ (h (t, r)) P i j +
        lieMetric (fun y => h (t, y)) (fun a y => V a (t, y)) i j r) t)
    (i j : Axis) :
    secondForm h N V (t, r) i j = canonicalSecondForm γ (h (t, r)) P i j := by
  let p : ScalarModel.Four := (t, r)
  have hn : N (t, r) ≠ 0 := H.positive.self_of_nhds.2.ne'
  have he : 0 < Real.sqrt (h p).det := Real.sqrt_pos.mpr H.positive.self_of_nhds.1.det_pos
  have hs : (h (t, r)).IsSymm := isHermitian_iff_isSymm.mp H.positive.self_of_nhds.1.1
  have htime := d4_time ((H.spatial i j).differentiableAt two_ne_zero)
  rw [(hRate i j).deriv] at htime
  have hspace (a : Axis) := d4_space ((H.spatial i j).differentiableAt two_ne_zero) a
  have hshift (a b : Axis) := d4_space ((H.shift a).differentiableAt two_ne_zero) b
  simp only [secondForm, lapseCurvature, normalD, shiftLower, htime, hspace, hshift, lieMetric,
    entryD, Finset.sum_add_distrib, sub_eq_add_neg, ← add_assoc,
    hs.apply j _, Hamiltonian.speed, canonicalSecondForm, Matrix.smul_apply, smul_eq_mul]
  field_simp [hn]
  ring

theorem canonicalSecondForm_mixed (γ : ℝ) {h P : Mat3} (hh : h.PosDef) :
    h⁻¹ * canonicalSecondForm γ h P =
      (γ / Real.sqrt h.det) • (P * h - (dot3 h P / 2) • (1 : Mat3)) := by
  unfold canonicalSecondForm
  have hunit : IsUnit h.det := isUnit_iff_ne_zero.mpr hh.det_pos.ne'
  rw [Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc h⁻¹ (h * P) h,
    ← Matrix.mul_assoc h⁻¹ h P, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]

theorem canonicalSecondForm_trace {h P : Mat3} (hh : h.PosDef) (hP : P.IsSymm) (γ u : ℝ) :
    let L := u • (h⁻¹ * canonicalSecondForm γ h P)
    L.trace ^ 2 - (L * L).trace =
      -(u * γ / Real.sqrt h.det) ^ 2 * Hamiltonian.square h P := by
  let b := u * γ / Real.sqrt h.det
  let A := P * h
  let a := A.trace / 2
  let I : Mat3 := 1
  have ht : dot3 h P = A.trace := by
    rw [dot3_trace, (isHermitian_iff_isSymm.mp hh.1).eq, Matrix.trace_mul_comm]
  have ht2 : dot3 P (h * P * h) = (A * A).trace := by
    rw [dot3_trace, hP.eq]
    simp only [A, Matrix.mul_assoc]
  have hi : I.trace = 3 := by simp [I]
  have hL : u • (h⁻¹ * canonicalSecondForm γ h P) = b • (A - a • I) := by
    rw [canonicalSecondForm_mixed γ hh, ht, smul_smul, ← mul_div_assoc]
  rw [hL]
  simp only [smul_smul, Matrix.trace_smul,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_sub, hi]
  rw [Hamiltonian.square, ht, ht2]
  simp only [smul_eq_mul, a, I, Matrix.mul_one, Matrix.one_mul, hi]
  norm_num
  ring

end QG.Scalar.Geometry.ADM
