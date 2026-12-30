import QG.Scalar.Measurements.NullFaces.MasterFields.SeedTraceAngular
import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRowNormalization

/-! Smooth physical odd rows on the signed seed chart, including its vertex. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint polarFrame radialMap)
open QG.Canonical.Null (tangentMix tangentBlock)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedBondi_tensor_smooth_at from QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiNormalizedLie
open private flatRicci_metricPair_contDiffAt from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRowNormalization

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- Green regularity gives smooth signed continuations of the original mixed and angular rows. -/
theorem SeedDiamondRawInputs.oddEnergy_smoothRows (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ p : FlatFaceRayPoint, p.1 ∈ P.U ×ˢ P.S → ∀ m : ℕ,
      (∀ v i, ContDiffAt ℝ m (fun q => tangentMix D (A-R).1 q.1 q.2 v i) p) ∧
      ∀ i k, ContDiffAt ℝ m (fun q => tangentBlock D (A-R).1 q.1 q.2 i k) p := by
  intro D J R A hR hA p hp m
  let F := seedBondiLift P.q
  let O : Set Four := Prod.fst ⁻¹' D.slab
  have hF : F p ∈ O := P.date _ hp
  have hO := D.regular.1.preimage (continuous_fst (X := ℝ) (Y := Space3))
  let W : FlatFaceRayPoint → Tensor := (A-R).1 ∘ F
  have hNear : seedAxis_region P.U P.S ∈ 𝓝 p :=
    (seedAxis_region_open P.open_u P.open_s).mem_nhds ⟨hp,mem_univ _⟩
  have hLift := (P.bondiLift_smooth m).contDiffAt hNear
  have hW : ContDiffAt ℝ m W p :=
    (((hA.1 m).1.sub (hR.1 m).1).contDiffAt (hO.mem_nhds hF)).comp p hLift
  have hE := seedBondi_tensor_smooth_at.mp hW
  have hRad (v : QuotientPoint) : ContDiffAt ℝ m
      (fun q : FlatFaceRayPoint => polarFrame P.q q.1 q.2 v 0) p := by
    simp_rw [P.bondiRayTangent_eq]
    exact (P.bondiRayTangent_smooth v m).contDiffAt hNear
  have hAng (i : Axis) : ContDiffAt ℝ m
      (fun q : FlatFaceRayPoint => polarFrame P.q q.1 q.2 0 (axis i)) p := by
    have hS := (P.bondiScreen_smooth (axis i) m).contDiffAt hNear
    have hRadius : ContDiffAt ℝ m (fun q : FlatFaceRayPoint => q.1.2) p :=
      contDiffAt_snd.comp p contDiffAt_fst
    apply (hRadius.smul hS).congr_of_eventuallyEq
    filter_upwards [hNear] with q hq
    exact P.bondiScreen_eq hq.1 q.2 (axis i)
  exact ⟨fun v i => flatRicci_metricPair_contDiffAt hE (hRad v) (hAng i),
    fun i k => flatRicci_metricPair_contDiffAt hE (hAng i) (hAng k)⟩

end QG.Scalar.Laboratory
