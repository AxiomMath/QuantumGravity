import QG.Geometry.Constraints.Momentum
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! Lebesgue disintegration on ℝ³. The Euclidean area of a sphere of
radius r uses r² times the angular measure of the unit sphere. -/

noncomputable section
open MeasureTheory Filter Metric Set
open scoped Topology
namespace QG.Geometry
open ScalarModel

abbrev UnitSphere := ↥(sphere (0 : Space3) 1)

def angular : Measure UnitSphere := (volume : Measure Space3).toSphere

instance : IsFiniteMeasure angular := by unfold angular; infer_instance

theorem polar_integral {f : Function3} (hf : Integrable f) :
    (∫ x, f x) = ∫ r in Ioi (0 : ℝ), r ^ 2 * ∫ n, f (r • n.val) ∂angular := by
  have hm := MeasurePreserving.symm (homeomorphUnitSphereProd Space3).toMeasurableEquiv
    (volume : Measure Space3).measurePreserving_homeomorphUnitSphereProd
  have hd : Module.finrank ℝ Space3 - 1 = 2 := by simp [Space3]
  rw [hd] at hm
  let F := fun z : UnitSphere × Ioi (0 : ℝ) => f (z.2.val • z.1.val)
  have hi : Integrable F (angular.prod (Measure.volumeIoiPow 2)) := by
    have hsub := (integrableOn_iff_comap_subtypeVal
      (measurableSet_singleton (0 : Space3)).compl).mp hf.integrableOn
    exact (hm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)
      (g := f ∘ Subtype.val)).mpr hsub
  have he : (∫ z, F z ∂angular.prod (Measure.volumeIoiPow 2)) = ∫ x, f x := by
    have eq := hm.integral_comp' (fun x => f x.val)
    rw [integral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton] at eq
    exact eq
  rw [← he, integral_prod_symm _ hi]
  unfold F
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul
    ((measurable_subtype_coe.pow_const _).real_toNNReal),
    integral_subtype_comap measurableSet_Ioi
      (fun r : ℝ => Real.toNNReal (r ^ 2) • ∫ n, f (r • n.val) ∂angular)]
  simp [NNReal.smul_def, max_eq_left (sq_nonneg _)]

def normalComponent (v : Vector3) (r : ℝ) (n : UnitSphere) : ℝ :=
  ∑ i, n.val i * v i (r • n.val)

def surfaceFlux (v : Vector3) (r : ℝ) : ℝ :=
  r ^ 2 * ∫ n, normalComponent v r n ∂angular

theorem continuous_surfaceFlux {v : Vector3} (hv : ∀ i, Continuous (v i)) :
    Continuous (surfaceFlux v) := by
  have h : Continuous (Function.uncurry (normalComponent v)) := by
    unfold Function.uncurry normalComponent
    refine continuous_finsetSum _ fun i _ => ?_
    exact (by fun_prop : Continuous (fun z : ℝ × UnitSphere => z.2.val i)).mul
      ((hv i).comp (continuous_fst.smul continuous_snd.subtype_val))
  have hc := continuous_parametric_integral_of_continuous (μ := angular) h isCompact_univ
  simp only [setIntegral_univ] at hc
  exact (continuous_id.pow _).mul hc

theorem continuous_ball_integral {f : Function3} (hf : Integrable f) :
    Continuous (fun r : ℝ => ∫ x in ball 0 r, f x) := by
  simp_rw [← integral_indicator measurableSet_ball]
  apply continuous_iff_continuousAt.mpr
  intro r
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖) _ _ hf.norm
  · filter_upwards [ae_iff.mpr (show volume {x : Space3 | ¬x ∉ sphere 0 r} = 0 by
      simpa only [not_not, ofPred_mem_eq] using (volume : Measure Space3).addHaar_sphere 0 r)] with x hx
    have hn : dist x 0 ≠ r := hx
    apply tendsto_const_nhds.congr'
    rcases hn.lt_or_gt with h | h
    · filter_upwards [lt_mem_nhds h] with t ht
      rw [indicator_of_mem (mem_ball.mpr h), indicator_of_mem (mem_ball.mpr ht)]
    · filter_upwards [gt_mem_nhds h] with t ht
      rw [indicator_of_notMem (mt mem_ball.mp h.not_gt),
        indicator_of_notMem (mt mem_ball.mp (not_lt_of_ge (le_of_lt ht)))]
  · exact Eventually.of_forall fun _ => hf.aestronglyMeasurable.indicator measurableSet_ball
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
      norm_indicator_le_norm_self _ _

theorem ball_integral_limit {f : Function3} (hf : Integrable f) :
    Tendsto (fun r : ℝ => ∫ x in ball 0 r, f x) atTop (𝓝 (∫ x, f x)) := by
  have hu : (⋃ r : ℝ, ball (0 : Space3) r) = univ := by
    exact iUnion_eq_univ_iff.mpr fun x => ⟨dist x 0 + 1, mem_ball.mpr (by simp)⟩
  have ht := tendsto_setIntegral_of_monotone (s := fun r => ball 0 r)
    (fun _ => measurableSet_ball) (fun _ _ h => ball_subset_ball h) hf.integrableOn
  rwa [hu, setIntegral_univ] at ht

end QG.Geometry
