import QG.Scalar.Geometry.Flow.JointFlowRegularity
import QG.Scalar.Geometry.Spacetime.EinsteinScalar

/-! Joint regularity supplies the analytic part of the canonical buffer
on the same signed slab as the reconstructed fields. -/

noncomputable section
open Set
namespace QG.Scalar.Geometry.EinsteinFlow
open ScalarModel Canonical Canonical.BH.RegularFlow Dirichlet QG.Geometry

variable {c : Constants} (F : EinsteinFlow c)

/-- On the selected flow, reconstruction on the closed public slab is
the only geometric premise needed for its finite-plane tangent buffer. -/
theorem tangent_buffer_of_reconstructs_below {cap : ℝ} (hcap : 0 < cap)
    (hR : ∀ y δ, SmoothEnergy y → xNorm 6 y ≤ δ → δ ∈ Ioc 0 cap →
      RegularSlices.Reconstructs c F.base.lift (F.flow y) (F.time / δ)) :
    ∃ d > 0, d ≤ F.size ∧ ∃ τ > 0, τ ≤ F.time ∧
      TangentBuffer.Flow c F.radius d τ F.gradient.grad F.base.lift F.flow := by
  obtain ⟨d,hd,hdF,τ,hτ,hτF,h⟩ := F.family_smooth_buffered_below hcap
  refine ⟨d,hd,hdF,τ,hτ,hτF,⟨?_⟩⟩
  intro n z O p δ hO hp hz hsize hδ
  obtain ⟨ρ,hρ,hsub,T,hT,ε,hε,hεF,hTF,hsol,hsmooth,_⟩ := h hO hp hz hsize hδ
  refine ⟨⟨Metric.ball p ρ, Metric.isOpen_ball, Metric.mem_ball_self hρ, hsub,
    ε, hε, T, hT, ?_, hsmooth⟩⟩
  intro q hq
  obtain ⟨hs,hqsize,hEq⟩ := hsol q hq
  obtain ⟨⟨I,hI,hsubI,hfields⟩, hvel⟩ := hR (z q) ε hs hqsize hεF
  have hsubT : Icc (-T) T ⊆ Icc (-(F.time / ε)) (F.time / ε) :=
    Icc_subset_Icc (neg_le_neg hTF) hTF
  exact ⟨hs,hqsize,hEq,⟨⟨I,hI,hsubT.trans hsubI,hfields⟩,
    fun t ht => hvel t (hsubT ht)⟩⟩

theorem tangent_buffer_of_reconstructs
    (hR : ∀ y δ, SmoothEnergy y → xNorm 6 y ≤ δ → δ ∈ Ioc 0 F.size →
      RegularSlices.Reconstructs c F.base.lift (F.flow y) (F.time / δ)) :
    ∃ d > 0, d ≤ F.size ∧ ∃ τ > 0, τ ≤ F.time ∧
      TangentBuffer.Flow c F.radius d τ F.gradient.grad F.base.lift F.flow :=
  F.tangent_buffer_of_reconstructs_below F.sizes.1 hR

end QG.Scalar.Geometry.EinsteinFlow
