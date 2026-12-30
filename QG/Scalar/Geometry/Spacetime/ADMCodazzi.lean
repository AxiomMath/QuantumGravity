import QG.Scalar.Geometry.Spacetime.ADMDerivatives

/-! Codazzi's identity for the mixed Ricci projection in ADM coordinates. -/

noncomputable section
open Filter QG.ScalarModel Matrix
open scoped Classical Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.ADM

def secondForm (h : Four → Mat3) (N : Function4) (V : Axis → Function4) (x : Four)
    (i j : Axis) : ℝ := lapseCurvature h V x i j / N x

def mixedSecondForm (h : Four → Mat3) (N : Function4) (V : Axis → Function4) (x : Four)
    (i j : Axis) : ℝ := mixedLapseCurvature h V x i j / N x

namespace RegularADM

variable {h : Four → Mat3} {N : Function4} {V : Axis → Function4} {x : Four}
  (H : RegularADM h N V x)
include H

theorem mixedSecondForm_smooth (i j : Axis) :
    ContDiffAt ℝ 1 (fun p => mixedSecondForm h N V p i j) x :=
  (H.mixedLapseCurvature_smooth i j).div (H.lapse.of_le (by norm_num))
    H.positive.self_of_nhds.2.ne'

theorem secondForm_smooth (i j : Axis) :
    ContDiffAt ℝ 1 (fun p => secondForm h N V p i j) x :=
  (H.lapseCurvature_smooth i j).div (H.lapse.of_le (by norm_num))
    H.positive.self_of_nhds.2.ne'

private theorem frameCurvature_normal00 (i j : Index) :
    frameCurvature (admMetric h N V) (admFrame V) i j x 0 0 = 0 := by
  have he := congrArg (fun A : Tensor => A 0 0) (H.curvature_skew i j)
  rw [admFrame_metric x (isHermitian_iff_isSymm.mp H.positive.self_of_nhds.1.1)] at he
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Fin.sum_univ_succ (n := 3), Fin.cases_zero, Fin.cases_succ, Pi.zero_apply, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, Matrix.zero_apply] at he
  have hn : (N x)^2 ≠ 0 := pow_ne_zero _ H.positive.self_of_nhds.2.ne'
  have hz : (N x)^2 * frameCurvature (admMetric h N V) (admFrame V) i j x 0 0 = 0 := by
    linear_combination -he / 2
  exact (mul_eq_zero.mp hz).resolve_left hn

theorem frameCurvature_codazzi (a i j : Axis) :
    frameCurvature (admMetric h N V) (admFrame V) i.succ j.succ x a.succ 0 =
      N x * (d4 (fun p => mixedSecondForm h N V p a j) i.succ x -
        d4 (fun p => mixedSecondForm h N V p a i) j.succ x +
        ∑ b, (sliceConnection h x a i b * mixedSecondForm h N V x b j -
          sliceConnection h x a j b * mixedSecondForm h N V x b i)) := by
  let K := mixedSecondForm h N V
  let L := mixedLapseCurvature h V
  have hz (a b : Axis) : (fun p => L p a b) =ᶠ[𝓝 x] fun p => N p * K p a b :=
    H.positive.mono fun p hp => by
      change L p a b = N p * (L p a b / N p)
      field_simp [hp.2.ne']
  have he (a b : Axis) := (hz a b).eq_of_nhds
  have hd (a b i : Axis) :
      d4 (fun p => L p a b) i.succ x =
        d4 N i.succ x * K x a b + N x * d4 (fun p => K p a b) i.succ x :=
    (congrArg (fun M : Four →L[ℝ] ℝ => M (unit4 i.succ)) (hz a b).fderiv_eq).trans
      (Gauge.d4_mul (H.lapse.differentiableAt two_ne_zero)
        ((H.mixedSecondForm_smooth a b).differentiableAt one_ne_zero) i.succ)
  rw [frameCurvature_adm (x := x) H.connection_germ, admFrame_bracket_spatial]
  simp only [frameD_spatial, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, Fin.sum_univ_succ (n := 3)]
  simp only [admConnection, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, add_zero, sub_zero]
  change d4 (fun p => L p a j) i.succ x - d4 (fun p => L p a i) j.succ x +
    (L x a i * (d4 N j.succ x / N x) + ∑ b, sliceConnection h x a i b * L x b j -
      (L x a j * (d4 N i.succ x / N x) + ∑ b, sliceConnection h x a j b * L x b i)) = _
  rw [hd a j i, hd a i j, he a i, he a j]
  have hs (i j : Axis) :
      (∑ b, sliceConnection h x a i b * L x b j) =
        N x * ∑ b, sliceConnection h x a i b * K x b j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [he b j]; ring
  rw [hs i j, hs j i, Finset.sum_sub_distrib]
  change _ = N x * (d4 (fun p => K p a j) i.succ x -
    d4 (fun p => K p a i) j.succ x +
    ((∑ b, sliceConnection h x a i b * K x b j) -
      ∑ b, sliceConnection h x a j b * K x b i))
  field_simp [H.positive.self_of_nhds.2.ne']
  ring

theorem ricci_codazzi (j : Axis) :
    ((admFrame V x)ᵀ * ScalarModel.ricci (admMetric h N V) x * admFrame V x) 0 j.succ =
      N x * ∑ i : Axis, (d4 (fun p => mixedSecondForm h N V p i j) i.succ x -
        d4 (fun p => mixedSecondForm h N V p i i) j.succ x +
        ∑ b, (sliceConnection h x i i b * mixedSecondForm h N V x b j -
          sliceConnection h x i j b * mixedSecondForm h N V x b i)) := by
  rw [H.ricci 0 j.succ, Fin.sum_univ_succ (n := 3), H.frameCurvature_normal00, zero_add,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => H.frameCurvature_codazzi i i j

end RegularADM
end QG.Scalar.Geometry.ADM
