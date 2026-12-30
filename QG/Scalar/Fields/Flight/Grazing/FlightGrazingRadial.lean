import QG.Scalar.Measurements.Survey.Rim.PilotGrazingRayDerivative

/-! The TT scale and its inverse on the same spherical ADM family as
the original cone frequency. -/

noncomputable section

namespace QG.Scalar.Fields

open Filter Set Metric ScalarModel ScalarModel.Null Canonical.Stations
open QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations
open Geometry.Dirichlet (StationaryEnergy)
open scoped InnerProductSpace ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} {H : Harmonics}

open private radial_metric_reads from QG.Scalar.Measurements.Survey.Rim.PilotUniformRayCoefficients

/-- In spherical coordinates the metric component at the first axis
is the fourth power of the conformal scale. -/
theorem flight_grazing_radial (B : SeedBox e hχ b τ center)
    (hτ : 0 < τ)
    {C : ℝ} (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C)
    {I : Band} (hI : I.B ≤ 7*b/8)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius) :
    let U := (B.V ∩ {θ : Param | 0 < θ.1}) ×ˢ (Ioo (-τ) τ ×ˢ Ioi (0 : ℝ))
    let lam := fun q : Param × Param => ((B.A q.1).ψ q.2)^4
    ContDiffOn ℝ ∞ lam U ∧ ∀ q ∈ U, 0 < lam q := by
  intro U lam
  let sample (q : Param × Param) : Param × Four := (q.1,q.2.1,q.2.2 • axis 0)
  let f (q : Param × Param) := (B.D q.1).g (sample q).2 1 1
  have hSample : ContDiff ℝ ∞ sample := by unfold sample; fun_prop
  have hf : ContDiffOn ℝ ∞ f U := by
    intro q hq
    have ht : (sample q).2.1 ∈ (B.D q.1).slab := (B.slab q.1).symm ▸ hq.2.1
    have h := (seed_fields_contDiffAt_joint (P := B.prior hτ V I hI) E hLift hRadius
      (B.opened.inter (isOpen_lt continuous_const continuous_fst))
      (fun _ h => h.2) (fun θ h => B.label θ h.1) hq.1 ht).2 1 1
    exact (h.comp q hSample.contDiffAt).contDiffWithinAt
  have hReg (q : Param × Param) (hq : q ∈ U) : q.2 ∈ (B.A q.1).region := by
    rw [B.pilot_region]
    exact ⟨hq.2.1,mem_univ _⟩
  refine ⟨hf.congr ?_,fun q hq => pow_pos ((B.A q.1).ψ_pos _ (hReg q hq)) _⟩
  intro q hq
  have hr : 0 < q.2.2 := hq.2.2
  have hn : ‖q.2.2 • axis 0‖ = q.2.2 := by
    simp [norm_smul, Real.norm_of_nonneg hr.le, axis]
  have hu : grazingUnitRadius (q.2.2 • axis 0) = axis 0 := by
    rw [grazingUnitRadius,hn,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  have h := (B.A q.1).metric q.2.1 (q.2.2 • axis 0)
    (by rw [hn]; exact hReg q hq) (by rwa [hn])
  rw [hn,hu] at h
  simpa only [lam,f,sample,h] using
    (radial_metric_reads (ψ := (B.A q.1).ψ q.2)
      (α := (B.A q.1).lapse q.2) (V := (B.A q.1).shift q.2)).1.symm

end QG.Scalar.Fields
