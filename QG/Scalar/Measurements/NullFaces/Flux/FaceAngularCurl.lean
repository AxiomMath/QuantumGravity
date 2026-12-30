import QG.Scalar.Measurements.NullFaces.Flux.FaceAngularDecay
import QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTensor

/-! The adjoint curl gives uniform decay for either odd slot of the raw cut. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Classical ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {d : ℝ} {f : ℝ × Space3 → ℝ}

open private crossMatrix_smooth from QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTensor

private theorem angular_curl_adjoint (n : Angle) (Z : Axis → ℝ) (Y : Function3) :
    -(∑ j, (∑ i, Z i * crossMatrix n.val i j) * flatFaceSpherePartial Y j n.val) =
      ∑ i, Z i * oddCurl Y n.val i := by
  have hn := mem_sphere_zero_iff_norm.mp n.property
  simp only [flatFaceSpherePartial_eq_gradient Y _ hn,Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change -(∑ j, Z i * (crossMatrix n.val i j * sphereGradient Y n.val j)) =
    Z i * ∑ j, (-crossMatrix n.val) i j * sphereGradient Y n.val j
  simp only [Matrix.neg_apply,neg_mul,Finset.sum_neg_distrib,mul_neg,Finset.mul_sum]

theorem faceAngular_curl {Z : ℝ × Space3 → Axis → ℝ}
    (h : ∀ r ∈ Icc 0 d, ∀ n : Angle, ∀ m : ℕ, ContDiffAt ℝ m Z (r,n.val)) :
    ∃ g, FaceAngularSmooth d g ∧ ∀ (H : Harmonics) (j : ModeIndex) (r : ℝ), r ∈ Icc 0 d →
      faceAngularCoefficient H g j r =
        ∫ n : Angle, ∑ i, Z (r,n.val) i * oddCurl (H.atMode j) n.val i ∂solid := by
  let v (j : Axis) (p : ℝ × Space3) := ∑ i, Z p i * crossMatrix p.2 i j
  have hv (j) : FaceAngularSmooth d (v j) := by
    intro r hr n m
    refine ContDiffAt.sum fun i _ => ((contDiffAt_pi.mp (h r hr n m)) i).mul ?_
    exact (((crossMatrix_smooth i j).of_le (m := (m : ℕ∞ω)) (by simp)).contDiffAt).comp
      (r,n.val) contDiffAt_snd
  refine ⟨_,faceAngular_div hv,?_⟩
  intro H j r hr
  obtain ⟨U,hU,hS,hf⟩ := faceAngular_neighbourhood (v := fun i n => v i (r,n)) 1
    (fun i n => (hv i r hr n 1).comp (f := fun y : Space3 => (r,y))
      n.val (contDiffAt_const.prodMk contDiffAt_id))
  refine (flatFaceSphereDiv_adjoint (v := fun i n => v i (r,n)) (f := H.atMode j)
    hU hS hf (H.smooth j.degree j.component 1).contDiffOn).trans ?_
  rw [← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun n =>
    angular_curl_adjoint n (Z (r,n.val)) (H.atMode j))

end QG.Scalar.Measurements.Stations
