import QG.Scalar.Measurements.NullFaces.Curvature.SeedKomarGraphCuts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Spherical disintegration of the punctured Cartesian graph integral. -/

noncomputable section

open MeasureTheory Metric Set QG.ScalarModel
open scoped ContDiff Interval

namespace QG.Scalar.Laboratory

open private seedKomar_norm_on_sphere from QG.Scalar.Measurements.NullFaces.Curvature.SeedKomarGraphCuts

set_option autoImplicit false
set_option maxHeartbeats 1700000

private theorem seedFluxRadius_annulus {δ b : ℝ} (hδ : 0 < δ) (hδb : δ ≤ b)
    {f : Function3} (hf : ContinuousOn f (closedBall (0 : Space3) b \ ball 0 δ)) :
    let F (r : ℝ) := r ^ 2 * ∫ n : Angle, f (r • n.val) ∂solid
    ContinuousOn F (Icc δ b) ∧
      (∫ x in ball (0 : Space3) b \ ball 0 δ, f x) = ∫ r in δ..b, F r := by
  intro F
  let K := closedBall (0 : Space3) b \ ball 0 δ
  let A := ball (0 : Space3) b \ ball 0 δ
  refine ⟨?_, ?_⟩
  · let : CompactSpace Angle :=
      isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
    let : CompactSpace (Icc δ b) := isCompact_iff_compactSpace.mp isCompact_Icc
    let : IsFiniteMeasure solid := by unfold solid; infer_instance
    let p (w : Icc δ b × Angle) : Space3 := w.1.val • w.2.val
    have hp : Continuous p := continuous_fst.subtype_val.smul continuous_snd.subtype_val
    have hMem (w : Icc δ b × Angle) : p w ∈ K := by
      have hn : ‖p w‖ = w.1.val := seedKomar_norm_on_sphere _ (hδ.trans_le w.1.property.1) w.2
      exact ⟨mem_closedBall_zero_iff.mpr (hn.trans_le w.1.property.2), fun h =>
        w.1.property.1.not_gt (by simpa only [mem_ball, dist_zero_right, hn] using h)⟩
    have hCont : Continuous (fun w => f (p w)) := hf.comp_continuous hp hMem
    have hInt := continuous_parametric_integral_of_continuous (μ := solid)
      (f := fun (r : Icc δ b) (n : Angle) => f (r.val • n.val)) hCont isCompact_univ
    have hAvg : ContinuousOn (fun r : ℝ => ∫ n : Angle, f (r • n.val) ∂solid) (Icc δ b) := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      change Continuous (fun r : Icc δ b => ∫ n : Angle, f (r.val • n.val) ∂solid)
      simpa only [setIntegral_univ] using hInt
    exact (continuous_id.pow 2).continuousOn.mul hAvg
  · have hA : MeasurableSet A := measurableSet_ball.diff measurableSet_ball
    have hInt : Integrable (A.indicator f) :=
      (integrable_indicator_iff hA).mpr ((hf.integrableOn_compact
        ((isCompact_closedBall (0 : Space3) b).diff isOpen_ball)).mono_set
          fun _ hx => ⟨ball_subset_closedBall hx.1, hx.2⟩)
    change (∫ x in A, f x) = _
    rw [← integral_indicator hA, QG.Geometry.polar_integral hInt,
      intervalIntegral.integral_of_le hδb, ← integral_Ico_eq_integral_Ioc]
    have hSub : Ico δ b ⊆ Ioi (0 : ℝ) := fun _ hr => hδ.trans_le hr.1
    calc
      _ = ∫ r in Ioi (0 : ℝ), (Ico δ b).indicator F r := by
        refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        have hMem (n : Angle) : r • n.val ∈ A ↔ r ∈ Ico δ b := by
          simp only [A, mem_sdiff, mem_ball, dist_zero_right, seedKomar_norm_on_sphere r hr n,
            not_lt, mem_Ico]
          exact and_comm
        by_cases h : r ∈ Ico δ b
        · rw [indicator_of_mem h]
          have hEq : (fun n : Angle => A.indicator f (r • n.val)) = fun n => f (r • n.val) :=
            funext fun n => indicator_of_mem ((hMem n).mpr h) f
          rw [hEq]
          rfl
        · rw [indicator_of_notMem h]
          have hEq : (fun n : Angle => A.indicator f (r • n.val)) = 0 :=
            funext fun n => indicator_of_notMem (mt (hMem n).mp h) f
          rw [hEq]
          simp
      _ = _ := by rw [setIntegral_indicator measurableSet_Ico, inter_eq_right.mpr hSub]

/-- The density of a radial date graph, integrated on its Cartesian annulus,
has the exact spherical disintegration in the original coordinate radius. -/
theorem seedFluxRadius_graph {S : Set Four} {V : Set ℝ} (hV : IsOpen V)
    {T : ℝ → ℝ} (hT : ContDiffOn ℝ 2 T V) {δ b : ℝ} (hδ : 0 < δ) (hδb : δ ≤ b)
    (hI : Icc δ b ⊆ V) {j : Index → Function4} (hj : ∀ i, ContinuousOn (j i) S)
    (hBand : ∀ x ∈ closedBall (0 : Space3) b \ ball 0 δ, (T ‖x‖,x) ∈ S) :
    let F (r : ℝ) := r ^ 2 * ∫ n : Angle, seedKomarGraphDensity (fun x => T ‖x‖) j (r • n.val) ∂solid
    ContinuousOn F (Icc δ b) ∧
      (∫ x in ball (0 : Space3) b \ ball 0 δ, seedKomarGraphDensity (fun x => T ‖x‖) j x) =
        ∫ r in δ..b, F r := by
  let f : Function3 := fun x => T ‖x‖
  let K := closedBall (0 : Space3) b \ ball 0 δ
  let O := {x : Space3 | x ≠ 0} ∩ (fun x : Space3 => ‖x‖) ⁻¹' V
  have hO : IsOpen O := isOpen_ne.inter (hV.preimage continuous_norm)
  have hf : ContDiffOn ℝ 2 f O := fun x hx =>
    ((hT.contDiffAt (hV.mem_nhds hx.2)).comp x (contDiffAt_norm ℝ hx.1)).contDiffWithinAt
  have hK : K ⊆ O := by
    intro x hx
    have hxLow : δ ≤ ‖x‖ := le_of_not_gt fun h =>
      hx.2 (by simpa only [mem_ball, dist_zero_right] using h)
    exact ⟨(norm_pos_iff.mp (hδ.trans_le hxLow)), hI ⟨hxLow,mem_closedBall_zero_iff.mp hx.1⟩⟩
  have hCurrent (i : Index) : ContinuousOn (fun x => j i (f x,x)) K :=
    (hj i).comp ((hf.continuousOn.mono hK).prodMk continuous_id.continuousOn) hBand
  have hPartial (i : Axis) : ContinuousOn (partialD f i) K :=
    (((hf.fderiv_of_isOpen hO (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).clm_apply
      (g := fun _ => axis i) contDiffOn_const).continuousOn).mono hK
  exact seedFluxRadius_annulus hδ hδb
    ((hCurrent 0).sub (continuousOn_finsetSum _ fun i _ => (hPartial i).mul (hCurrent i.succ)))

end QG.Scalar.Laboratory
