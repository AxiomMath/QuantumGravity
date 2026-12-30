import QG.Scalar.Laboratory.Dials.LabRotationFactor
import QG.Scalar.Laboratory.Dials.LabRotationFrame
import QG.Scalar.Laboratory.Dials.LabRotationGenerators

/-! A fixed neighborhood on which the angles cost one power of position error. -/

noncomputable section
open Filter
open scoped Topology BigOperators Matrix.Norms.Elementwise
namespace QG.Scalar.Laboratory.LabTriangle.RotationPlanes

open QG.ScalarModel QG.ScalarModel.Lab QG.Boson QG.Spectral

/-- Geometric data of the same local estimate for all reached columns and position packets. -/
structure LocalBound where
  radius : ℝ
  radius_pos : 0 < radius
  constant : ℝ
  constant_nonneg : 0 ≤ constant
  factors (X : Forty) (hX : X ∈ Metric.ball centres radius) :
    let a := angles (frame X)
    triangle.pose X = composeBoost (planePose 0 (a 0))
      (composeBoost (planePose 1 (a 1)) (planePose 2 (a 2)))
  angle_le (X : Forty) (hX : X ∈ Metric.ball centres radius) (i : Axis) :
    |angles (frame X) i| ≤ constant * ‖X - centres‖

theorem localBound_nonempty : Nonempty LocalBound := by
  have hd : DifferentiableAt ℝ (fun X => angles (frame X)) centres :=
    (frame_centres ▸ angles_differentiable).comp centres frame_differentiable
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hd.isBigO_sub
  have hnorm : ∀ᶠ X in 𝓝 centres, ‖angles (frame X)‖ ≤ max C 0 * ‖X - centres‖ := by
    filter_upwards [hC] with X hX
    rw [frame_centres, angles_one, sub_zero] at hX
    exact hX.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hnear := pose_factored_near_centres.and hnorm
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨⟨r, hr, max C 0, le_max_right _ _, fun X hX => (hball hX).1, ?_⟩⟩
  intro X hX i
  exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm (angles (frame X)) i).trans (hball hX).2

variable {c : Constants} (x : Realized c)

/-- The position loss multiplies the sum of the three physical generator norms. -/
theorem localRotation_le (B : LocalBound) {X : Forty} (hX : X ∈ Metric.ball centres B.radius)
    {v : x.H.E} {w : Axis → x.H.E}
    (hw : ∀ i, Graph (rotationSpectrum x i).operator v (w i)) :
    ‖x.F.boost (triangle.pose X) v - v‖ ≤
      ‖X - centres‖ * (B.constant * ∑ i, ‖w i‖) := by
  calc
    _ ≤ ∑ i, |angles (frame X) i| * ‖w i‖ := factored_rotation_le x (B.factors X hX) hw
    _ ≤ ∑ i, (B.constant * ‖X - centres‖) * ‖w i‖ :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (B.angle_le X hX i) (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, mul_comm B.constant, mul_assoc]

end QG.Scalar.Laboratory.LabTriangle.RotationPlanes
