import QG.Witness.Idle
import QG.ScalarModel.Realization

/-! Two-sided energy compression of a conjugated writer. -/

noncomputable section

open QG.ScalarModel QG.Recognition QG.Witness

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- If a unitary is close to the identity on the input cut, its
conjugation changes the compressed writer by at most twice that cost. -/
theorem stationWriterCut_norm_le {H : Hilbert} (P : Op H) (hP : IsStarProjection P)
    (U : Unitary H H) {r : ℝ} (hr : 0 ≤ r)
    (hbound : ∀ v, ‖U (P v) - P v‖ ≤ r * ‖v‖)
    (T : Between H (joint H ℕ)) (v : H.E) :
    ‖amplify ℕ P (amplify ℕ (unitaryOp U) (T (U.symm (P v)))) -
      amplify ℕ P (T (P v))‖ ≤ 2 * r * ‖T‖ * ‖v‖ := by
  have hPnorm := IsStarProjection.norm_le P hP
  have hsymm (z : H.E) : ‖U.symm (P z) - P z‖ ≤ r * ‖z‖ := by
    rw [← U.norm_map (U.symm (P z) - P z), map_sub, U.apply_symm_apply, norm_sub_rev]
    exact hbound z
  let D : Op H := (unitaryOp U.symm - 1).comp P
  have hD : ‖D‖ ≤ r := by
    apply D.opNorm_le_bound hr
    exact hsymm
  have hAdj : D.adjoint = P.comp (unitaryOp U - 1) := by
    have hU : (unitaryOp U.symm).adjoint = unitaryOp U := U.symm.adjoint_eq_symm
    have hP' : P.adjoint = P := hP.isSelfAdjoint
    change ((unitaryOp U.symm - 1).comp P).adjoint = _
    rw [ContinuousLinearMap.adjoint_comp, map_sub, ContinuousLinearMap.adjoint_one, hU, hP']
  have hLeft (z : H.E) : ‖P (U z) - P z‖ ≤ r * ‖z‖ := by
    have hDadj : ‖D.adjoint‖ ≤ r := by rw [ContinuousLinearMap.adjoint.norm_map]; exact hD
    have h := D.adjoint.le_of_opNorm_le hDadj z
    rw [hAdj] at h
    change ‖P (U z - z)‖ ≤ r * ‖z‖ at h
    simpa only [map_sub] using h
  let Q := amplify ℕ P
  let W := amplify ℕ (unitaryOp U)
  let w := P v
  have hQ (a : Idle H ℕ) : ‖Q a‖ ≤ ‖a‖ := by
    simpa only [one_mul] using Q.le_of_opNorm_le ((amplifyBound ℕ P).trans hPnorm) a
  have hw : ‖w‖ ≤ ‖v‖ := by
    simpa only [w, one_mul] using P.le_of_opNorm_le hPnorm v
  have hInput : ‖Q (W (T (U.symm w))) - Q (W (T w))‖ ≤ r * ‖T‖ * ‖v‖ := calc
    _ = ‖Q (W (T (U.symm w - w)))‖ := by rw [map_sub T, map_sub W, map_sub Q]
    _ ≤ ‖W (T (U.symm w - w))‖ := hQ _
    _ = ‖T (U.symm w - w)‖ := amplifyUnit U _
    _ ≤ ‖T‖ * ‖U.symm w - w‖ := T.le_opNorm _
    _ ≤ ‖T‖ * (r * ‖v‖) := mul_le_mul_of_nonneg_left (hsymm v) (norm_nonneg _)
    _ = _ := by ring
  have hOutput : ‖Q (W (T w)) - Q (T w)‖ ≤ r * ‖T‖ * ‖v‖ := calc
    _ ≤ r * ‖T w‖ := by
      apply idleBound hr
      intro j
      change ‖P (U ((T w) j)) - P ((T w) j)‖ ≤ r * ‖(T w) j‖
      exact hLeft _
    _ ≤ r * (‖T‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left ((T.le_opNorm w).trans
        (mul_le_mul_of_nonneg_left hw (norm_nonneg T))) hr
    _ = _ := by ring
  change ‖Q (W (T (U.symm w))) - Q (T w)‖ ≤ _
  calc
    _ ≤ ‖Q (W (T (U.symm w))) - Q (W (T w))‖ + ‖Q (W (T w)) - Q (T w)‖ := by
      simpa only [dist_eq_norm] using dist_triangle (Q (W (T (U.symm w)))) (Q (W (T w))) (Q (T w))
    _ ≤ r * ‖T‖ * ‖v‖ + r * ‖T‖ * ‖v‖ := add_le_add hInput hOutput
    _ = _ := by ring

end QG.Scalar.Measurements.Stations
