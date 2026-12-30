import QG.Geometry.Constraints.Kernel
import QG.Geometry.Constraints.Boundary

/-! A Green-current identity for the Euclidean longitudinal equation
with the value and divergence loads kept separate. -/

noncomputable section
open QG.ScalarModel QG.Geometry
open scoped ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

private def greenCoordinateFlux (G U : Vector3) (F : Axis → Vector3) (j i : Axis) : Function3 :=
  fun x => G j x * partialD (U j) i x - partialD (G j) i x * U j x + G j x * F j i x

private def greenDivergenceFlux (G U : Vector3) (i : Axis) : Function3 :=
  fun x => G i x * divergence U x - divergence G x * U i x

def vectorGreenCurrent (G U : Vector3) (F : Axis → Vector3) (i : Axis) : Function3 :=
  fun x => (∑ j, greenCoordinateFlux G U F j i x) + (1 / 3 : ℝ) * greenDivergenceFlux G U i x

private theorem partialD_add_smooth {f g : Function3} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (i : Axis) (x : Space3) :
    partialD (fun y => f y + g y) i x = partialD f i x + partialD g i x := by
  rw [partialD, fderiv_fun_add (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x), add_apply]
  rfl

private theorem partialD_sub_smooth {f g : Function3} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (i : Axis) (x : Space3) :
    partialD (fun y => f y - g y) i x = partialD f i x - partialD g i x := by
  rw [partialD, fderiv_fun_sub (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x), sub_apply]
  rfl

theorem vectorGreenCurrent_smooth {G U : Vector3} {F : Axis → Vector3}
    (hG : ∀ i, ContDiff ℝ 2 (G i)) (hU : ∀ i, ContDiff ℝ 2 (U i))
    (hF : ∀ j i, ContDiff ℝ 1 (F j i)) (i : Axis) :
    ContDiff ℝ 1 (vectorGreenCurrent G U F i) := by
  have hG₁ (j : Axis) : ContDiff ℝ 1 (G j) := (hG j).of_le (by decide)
  have hU₁ (j : Axis) : ContDiff ℝ 1 (U j) := (hU j).of_le (by decide)
  refine (ContDiff.sum fun j _ => ?_).add (contDiff_const.mul ?_)
  · exact (((hG₁ j).mul (partialD_smooth (m := 1) (hU j) i)).sub
      ((partialD_smooth (m := 1) (hG j) i).mul (hU₁ j))).add ((hG₁ j).mul (hF j i))
  · exact ((hG₁ i).mul (divergence_smooth hU)).sub ((divergence_smooth hG).mul (hU₁ i))

theorem vectorGreenCurrent_divergence {G U : Vector3} {F : Axis → Vector3}
    (hG : ∀ i, ContDiff ℝ 2 (G i)) (hU : ∀ i, ContDiff ℝ 2 (U i)) (hF : ∀ j i, ContDiff ℝ 1 (F j i))
    (x : Space3) :
    divergence (vectorGreenCurrent G U F) x =
      ∑ j : Axis, (G j x * (vectorLap U j x + divergence (F j) x) -
        vectorLap G j x * U j x + ∑ i : Axis, partialD (G j) i x * F j i x) := by
  have hG₁ (j : Axis) : ContDiff ℝ 1 (G j) := (hG j).of_le (by decide)
  have hU₁ (j : Axis) : ContDiff ℝ 1 (U j) := (hU j).of_le (by decide)
  have dG (j i : Axis) := partialD_smooth (m := 1) (hG j) i
  have dU (j i : Axis) := partialD_smooth (m := 1) (hU j) i
  have hc (j i : Axis) : ContDiff ℝ 1 (greenCoordinateFlux G U F j i) :=
    (((hG₁ j).mul (dU j i)).sub ((dG j i).mul (hU₁ j))).add ((hG₁ j).mul (hF j i))
  have hd (i : Axis) : ContDiff ℝ 1 (greenDivergenceFlux G U i) :=
    ((hG₁ i).mul (divergence_smooth hU)).sub ((divergence_smooth hG).mul (hU₁ i))
  have d (p : Function3) (hp : ContDiff ℝ 1 p) : DifferentiableAt ℝ p x := hp.differentiable one_ne_zero x
  have hp (i : Axis) :
      partialD (vectorGreenCurrent G U F i) i x =
        (∑ j, partialD (greenCoordinateFlux G U F j i) i x) +
          (1 / 3 : ℝ) * partialD (greenDivergenceFlux G U i) i x := by
    change partialD (fun y => (∑ j, greenCoordinateFlux G U F j i y) +
      (1 / 3 : ℝ) * greenDivergenceFlux G U i y) i x = _
    rw [partialD_add_smooth (ContDiff.sum fun j _ => hc j i) (contDiff_const.mul (hd i)),
      partialD_sum _ (fun j _ => d _ (hc j i)) i, partialD_scale]
  have hc' (j i : Axis) :
      partialD (greenCoordinateFlux G U F j i) i x =
        G j x * (partialD (partialD (U j) i) i x + partialD (F j i) i x) -
          partialD (partialD (G j) i) i x * U j x + partialD (G j) i x * F j i x := by
    change partialD (fun y => G j y * partialD (U j) i y -
      partialD (G j) i y * U j y + G j y * F j i y) i x = _
    rw [partialD_add_smooth (((hG₁ j).mul (dU j i)).sub ((dG j i).mul (hU₁ j)))
      ((hG₁ j).mul (hF j i)), partialD_sub_smooth ((hG₁ j).mul (dU j i)) ((dG j i).mul (hU₁ j)),
      partialD_mul (d _ (hG₁ j)) (d _ (dU j i)),
      partialD_mul (d _ (dG j i)) (d _ (hU₁ j)),
      partialD_mul (d _ (hG₁ j)) (d _ (hF j i))]
    ring
  have hd' (i : Axis) :
      partialD (greenDivergenceFlux G U i) i x =
        partialD (G i) i x * divergence U x + G i x * partialD (divergence U) i x -
          (partialD (divergence G) i x * U i x + divergence G x * partialD (U i) i x) := by
    change partialD (fun y => G i y * divergence U y - divergence G y * U i y) i x = _
    rw [partialD_sub_smooth ((hG₁ i).mul (divergence_smooth hU)) ((divergence_smooth hG).mul (hU₁ i)),
      partialD_mul (d _ (hG₁ i)) (d _ (divergence_smooth hU)),
      partialD_mul (d _ (divergence_smooth hG)) (d _ (hU₁ i))]
    ring
  simp only [divergence, hp, hc', hd', vectorLap, grad2, Fin.sum_univ_three]
  ring

end QG.Scalar.Geometry.AuxiliaryPrice
