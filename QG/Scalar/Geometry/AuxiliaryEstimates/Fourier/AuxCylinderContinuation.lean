import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderGalerkin
import Mathlib.Analysis.Calculus.MeanValue

/-! Strong endpoint limits for bounded-derivative cylindrical orbits. -/

noncomputable section
open Filter Metric Set
open scoped Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- A bounded cylindrical velocity gives a strong limit at either finite
endpoint of a signed interval. -/
theorem exists_cylinderFlow_endpoint_limit {ι : Type*} [Fintype ι]
    (u u' : ℝ → ι → CylinderL2) {T C b : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (hb : b ∈ Icc (-T) T)
    (hu : ∀ t ∈ Ioo (-T) T, HasDerivAt u (u' t) t)
    (hbound : ∀ t ∈ Ioo (-T) T, ‖u' t‖ ≤ C) :
    ∃ w : ι → CylinderL2, Tendsto u (𝓝[Ioo (-T) T] b) (𝓝 w) := by
  let S := Ioo (-T) T
  have hcl : b ∈ closure S := by
    rw [show closure S = Icc (-T) T from closure_Ioo (ne_of_lt (by linarith))]
    exact hb
  have : NeBot (𝓝[S] b) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
  let δ := ε / (2 * (C + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨u '' (S ∩ ball b δ), ?_, ?_⟩
  · change u ⁻¹' (u '' (S ∩ ball b δ)) ∈ 𝓝[S] b
    exact mem_of_superset (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ))) (subset_preimage_image u _)
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have huv : dist (u x) (u y) ≤ C * dist x y := by
      simpa only [dist_eq_norm] using (convex_Ioo (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z hz => (hu z hz).hasDerivWithinAt) hbound hy.1 hx.1
    have hdist : dist x y ≤ 2 * δ := (dist_triangle_right x y b).trans (by
      have hx' := Metric.mem_ball.mp hx.2
      have hy' := Metric.mem_ball.mp hy.2
      linarith)
    have heq : (C + 1) * (2 * δ) = ε := by
      dsimp [δ]
      field_simp
    exact huv.trans_lt ((mul_le_mul_of_nonneg_left hdist hC).trans_lt
      (by nlinarith only [heq, hδ]))

end QG.Scalar.Geometry.AuxiliaryPrice
