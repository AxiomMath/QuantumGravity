import QG.ScalarModel.NullProfiles
import QG.Geometry.Constraints.FluxLimit

/-! The mixed angular gradient integral vanishes by the divergence theorem. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Geometry

namespace QG.Scalar.Barriers

private def gradientCross (f g : Function3) : Vector3 :=
  ![fun x => partialD g 1 x * partialD f 2 x - partialD g 2 x * partialD f 1 x,
    fun x => partialD g 2 x * partialD f 0 x - partialD g 0 x * partialD f 2 x,
    fun x => partialD g 0 x * partialD f 1 x - partialD g 1 x * partialD f 0 x]

private theorem gradientCross_smooth {f g : Function3}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    Current (gradientCross f g) := by
  have hF := partialD_smooth (m := 1) hf
  have hG := partialD_smooth (m := 1) hg
  intro i
  fin_cases i
  · exact ((hG 1).mul (hF 2)).sub ((hG 2).mul (hF 1))
  · exact ((hG 2).mul (hF 0)).sub ((hG 0).mul (hF 2))
  · exact ((hG 0).mul (hF 1)).sub ((hG 1).mul (hF 0))

private theorem gradientCross_divergence {f g : Function3}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : Space3) :
    divergence (gradientCross f g) x = 0 := by
  have hF (i : Axis) : DifferentiableAt ℝ (partialD f i) x :=
    (partialD_smooth (m := 1) hf i).differentiable one_ne_zero x
  have hG (i : Axis) : DifferentiableAt ℝ (partialD g i) x :=
    (partialD_smooth (m := 1) hg i).differentiable one_ne_zero x
  have hdiff (i j k m n : Axis) :
      partialD (fun y => partialD g i y * partialD f j y -
        partialD g k y * partialD f m y) n x =
      (partialD g i x * partialD (partialD f j) n x +
        partialD f j x * partialD (partialD g i) n x) -
      (partialD g k x * partialD (partialD f m) n x +
        partialD f m x * partialD (partialD g k) n x) := by
    have he : partialD (fun y => partialD g i y * partialD f j y -
          partialD g k y * partialD f m y) n x =
        partialD (fun y => partialD g i y * partialD f j y) n x -
          partialD (fun y => partialD g k y * partialD f m y) n x := by
      have hd := fderiv_fun_sub
        (f := fun y => partialD g i y * partialD f j y)
        (g := fun y => partialD g k y * partialD f m y)
        ((hG i).mul (hF j)) ((hG k).mul (hF m))
      simpa only [partialD, sub_apply] using congrArg (fun D : Space3 →L[ℝ] ℝ => D (axis n)) hd
    rw [he, partialD_mul (hG i) (hF j), partialD_mul (hG k) (hF m)]
  simp [divergence, Fin.sum_univ_three, gradientCross]
  rw [hdiff, hdiff, hdiff]
  simp only [partialD_comm hf 1 0, partialD_comm hf 2 0, partialD_comm hf 2 1,
    partialD_comm hg 1 0, partialD_comm hg 2 0, partialD_comm hg 2 1]
  ring

theorem solid_cross_gradient_zero {f g : Function3}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    (∫ n : Angle, (∑ i, partialD f i n.val *
      ∑ j, crossMatrix n.val i j * partialD g j n.val) ∂solid) = 0 := by
  have h := divergence_ball_local (gradientCross_smooth hf hg) (r := 1) zero_lt_one
  simp only [gradientCross_divergence hf hg, integral_zero] at h
  rw [surfaceFlux, one_pow, one_mul] at h
  refine Eq.trans ?_ h.symm
  refine integral_congr_ae (.of_forall fun n => ?_)
  simp [normalComponent, Fin.sum_univ_three, gradientCross, crossMatrix, Matrix.of_apply]
  ring

end QG.Scalar.Barriers
