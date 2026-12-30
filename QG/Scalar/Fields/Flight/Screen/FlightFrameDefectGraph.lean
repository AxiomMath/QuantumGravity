import QG.Scalar.Geometry.Dirichlet.SpatialSpeed
import QG.Scalar.Geometry.Flow.ScaleLinearization
import QG.Scalar.Geometry.Flow.TangentLaws

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

theorem flight_frame_defect_graph {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B) :
    ∃ δ > (0:ℝ), ∃ K ≥ (1:ℝ), ∀ {y v W : Amp}, inBall G.radius y →
    SmoothEnergy y → xNorm 4 y ≤ δ → SmoothEnergy v → SmoothEnergy W →
      xNorm 2 (vectorField (W - vectorField (G.linearization y v))) +
        xNorm 3 (W - vectorField (G.linearization y v)) ≤
        K * (xNorm 4 W + xNorm 4 v) := by
  let D := fderiv ℝ (G.gradScale 2)
  have hzero : scaleDrop 2 (0 : Phase) ∈ Metric.ball (0 : Phase) G.radius := by
    rw [map_zero]
    exact Metric.mem_ball_self G.positive
  have hD : ContinuousAt D (0 : Phase) :=
    (G.gradScale_analyticAt 2 hzero).fderiv.continuousAt
  have hnorm : Continuous (fun A : Phase →L[ℝ] Phase => ‖A‖) :=
    @continuous_norm (Phase →L[ℝ] Phase) inferInstance
  let M := ‖D 0‖ + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hnear : ∀ᶠ p in 𝓝 (0 : Phase), ‖D p‖ < M :=
    (hnorm.continuousAt.comp hD).eventually_lt continuousAt_const
      (lt_add_of_pos_right _ zero_lt_one)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let C := Real.sqrt (Fintype.card Component) * M
  let d : ℝ := Fintype.card Axis
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hfield (m : ℕ) {a : Amp} (ha : X (m + 1) a) :
      X m (vectorField a) ∧ xNorm m (vectorField a) ≤ d * xNorm (m + 1) a := by
    obtain ⟨hx, hb⟩ := vectorField_bound_of_spatial m
      (fun j => (spatialAxis_bound m j ha).1)
    refine ⟨hx, hb.trans ?_⟩
    calc
      _ ≤ ∑ _ : Axis, xNorm (m + 1) a :=
        Finset.sum_le_sum (fun j _ => (spatialAxis_bound m j ha).2)
      _ = _ := by simp [d]
  let K := max 1 (max (d+1) ((d+1) * d * C))
  have hdK : d+1 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hCK : (d+1) * d * C ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨r / 2, half_pos hr, K, le_max_left _ _, ?_⟩
  intro y v W hy hs hsmall hv hW
  have hyball : coordinates 4 y ∈ Metric.ball (0 : Phase) r := by
    rw [Metric.mem_ball, dist_zero_right]
    exact ((coordinates_norm_le_xNorm (hs 4)).trans hsmall).trans_lt (half_lt_self hr)
  have hDy : ‖D (coordinates 4 y)‖ ≤ M := (hball hyball).le
  have hlinX := G.linearization_smoothEnergy hy hs hv 4
  have hcoordinates : coordinates 4 (G.linearization y v) =
      D (coordinates 4 y) (coordinates 4 v) :=
    G.linearization_coordinates_succ 2 hy hs hv
  have hlin : xNorm 4 (G.linearization y v) ≤ C * xNorm 4 v := by
    calc
      _ ≤ Real.sqrt (Fintype.card Component) * ‖coordinates 4 (G.linearization y v)‖ :=
        xNorm_le_coordinates hlinX
      _ = Real.sqrt (Fintype.card Component) * ‖D (coordinates 4 y) (coordinates 4 v)‖ := by
        rw [hcoordinates]
      _ ≤ C * xNorm 4 v := by
        dsimp only [C]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (((D (coordinates 4 y)).le_opNorm _).trans
            (mul_le_mul hDy (coordinates_norm_le_xNorm (hv 4)) (norm_nonneg _) hM))
          (Real.sqrt_nonneg _)
  let a := vectorField (G.linearization y v)
  have ha : X 3 a ∧ xNorm 3 a ≤ d * xNorm 4 (G.linearization y v) := hfield 3 hlinX
  have hW3 := lower_X (n := 3) (by decide) (hW 4)
  have hneg : X 3 (-a) := by
    simpa only [neg_one_smul] using x_smul (-1 : ℝ) ha.1
  have hnegNorm : xNorm 3 (-a) = xNorm 3 a := by
    simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using xNorm_smul (-1 : ℝ) ha.1
  have hsub : xNorm 3 (W - a) ≤ xNorm 3 W + xNorm 3 a := by
    rw [sub_eq_add_neg, ← hnegNorm]
    exact xNorm_add_le hW3.1 hneg
  calc
    _ ≤ d * xNorm 3 (W - a) + xNorm 3 (W - a) :=
      add_le_add (hfield 2 (x_sub hW3.1 ha.1)).2 le_rfl
    _ = (d+1) * xNorm 3 (W - a) := by ring
    _ ≤ (d+1) * (xNorm 4 W + d * (C * xNorm 4 v)) :=
      mul_le_mul_of_nonneg_left
        (hsub.trans (add_le_add hW3.2 (ha.2.trans (mul_le_mul_of_nonneg_left hlin hd)))) (by positivity)
    _ = (d+1) * xNorm 4 W + ((d+1) * d * C) * xNorm 4 v := by ring
    _ ≤ K * xNorm 4 W + K * xNorm 4 v :=
      add_le_add (mul_le_mul_of_nonneg_right hdK (xNorm_nonneg _ _))
        (mul_le_mul_of_nonneg_right hCK (xNorm_nonneg _ _))
    _ = _ := (mul_add _ _ _).symm

end QG.Scalar.Fields
