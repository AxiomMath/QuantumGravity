import QG.Scalar.Measurements.NullFaces.Flux.SeedKillingVacuumRay
import QG.Scalar.Measurements.NullFaces.Charts.SeedVacuumFace
import QG.Scalar.Geometry.Spacetime.ADMAlgebra

/-! Exterior Killing germ rigidity for the registered vacuum seed diamond. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology Matrix

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory (SeedDiamondRawInputs seedVacuum_waitFields)
open QG.Scalar.Laboratory.NativePilotAdmission (grazingUnitRadius grazingUnitRadius_norm grazingUnitRadius_scale)
open QG.Scalar.Geometry.ADM (assemble_symm det_assemble)
open QG.Scalar.Geometry.Gauge (coordinate coordinate_apply unit_expansion)
open private vacuumTensor from QG.Scalar.Measurements.Area.VacuumArea

set_option autoImplicit false
set_option maxHeartbeats 1300000

/-- For the registered vacuum diamond, a smooth displacement that decays on
the equator and is Killing near each exterior equatorial point has zero
spacetime germ at every such point. -/
theorem station_seed_vacuum_killing_germ {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {τ b : ℝ} (P : SeedDiamondRawInputs e 0 τ b)
    {χ : Test} {θ : Param} (hχ : Completion χ) (hz : Seed c χ θ 0)
    {a : ℝ} (ha : 0 < a) {X : Four → Four} :
    let D := P.realize hχ hz
    ContDiffOn ℝ ∞ X (Prod.fst ⁻¹' D.slab) →
    Tendsto (fun y : Space3 => X (0,y)) (Bornology.cobounded Space3) (𝓝 0) →
    (∀ y : Space3, a < ‖y‖ → lie D.g X =ᶠ[𝓝 ((0,y) : Four)] 0) →
    ∀ y : Space3, a < ‖y‖ → X =ᶠ[𝓝 ((0,y) : Four)] 0 := by
  intro D hX hDecay hLie
  let Z : Set Four := {p | lie D.g X p = 0}
  let U : Set Four := _root_.interior Z ∩ (Prod.fst ⁻¹' D.slab)
  have hU : IsOpen U := isOpen_interior.inter (D.regular.1.preimage continuous_fst)
  have hZeroSlab : (0 : ℝ) ∈ D.slab :=
    D.regular.2.1 ⟨D.regular.2.2.1.le, D.regular.2.2.2.1.le⟩
  have hUEquator (y : Space3) (hy : a < ‖y‖) : (0,y) ∈ U :=
    ⟨mem_interior_iff_mem_nhds.mpr (hLie y hy), hZeroSlab⟩
  have hLieU (p : Four) (hp : p ∈ U) : lie D.g X p = 0 :=
    show p ∈ Z from interior_subset hp.1
  have hXU : ContDiffOn ℝ ∞ X U := hX.mono inter_subset_right
  have hMetric : D.g = fun _ => vacuumTensor := (seedVacuum_waitFields (e := e)).1
  have hSymm : vacuumTensor.IsSymm := assemble_symm 1 1 0 Matrix.isSymm_one
  have hDet : vacuumTensor.det = -1 := by
    change (assemble 1 1 0).det = -1
    rw [det_assemble _ _ _ Matrix.isSymm_one]
    norm_num
  have hHessian := station_killing_constant_second hU
    (fun p _ => congrFun hMetric p) hSymm (by rw [hDet]; norm_num) hXU hLieU
  have hRayZero (n : Space3) (hn : ‖n‖ = 1) (i : Index) :
      ∀ r > a, at4 (X (0,r • n)) i = 0 := by
    have hNorm (r : ℝ) (hr : 0 ≤ r) : ‖r • n‖ = r := by
      rw [norm_smul, hn, mul_one, Real.norm_of_nonneg hr]
    have hRayU (r : ℝ) (hr : a < r) : (0,r • n) ∈ U :=
      hUEquator _ (by rwa [hNorm r (ha.trans hr).le])
    have hRayInf : Tendsto (fun r : ℝ => r • n) atTop (Bornology.cobounded Space3) :=
      tendsto_norm_atTop_iff_cobounded.mp
        (tendsto_id.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun r hr => (hNorm r hr).symm))
    have hCoord : Tendsto (coordinate i) (𝓝 (0 : Four)) (𝓝 (coordinate i 0)) :=
      (coordinate i).continuous.continuousAt
    refine seedKillingVacuum_scalar_ray_zero (f := fun p => at4 (X p) i) ?_
      (fun r hr => hHessian _ (hRayU r hr) i) ?_
    · intro r hr
      have hAt : ContDiffAt ℝ 2 X (0,r • n) :=
        (hXU.contDiffAt (hU.mem_nhds (hRayU r hr))).of_le (by simp)
      simpa only [Function.comp_def, coordinate_apply] using
        (coordinate i).contDiff.contDiffAt.comp (0,r • n) hAt
    · simpa only [Function.comp_def, coordinate_apply, map_zero] using
        hCoord.comp (hDecay.comp hRayInf)
  have hEquatorZero (y : Space3) (hy : a < ‖y‖) : X (0,y) = 0 := by
    have hy₀ : y ≠ 0 := norm_pos_iff.mp (ha.trans hy)
    have hComponent (i : Index) : at4 (X (0,y)) i = 0 := by
      simpa only [grazingUnitRadius_scale hy₀] using
        hRayZero _ (grazingUnitRadius_norm hy₀) i ‖y‖ hy
    rw [← unit_expansion (X (0,y))]
    simp only [hComponent, zero_smul, Finset.sum_const_zero]
  have hSmoothMetric (i j : Index) : ContDiffOn ℝ ∞ (fun p => D.g p i j) U := by
    rw [hMetric]
    exact contDiffOn_const
  have hSymmU (p : Four) (_hp : p ∈ U) : (D.g p).IsSymm := by
    rw [hMetric]
    exact hSymm
  have hDetU (p : Four) (_hp : p ∈ U) : (D.g p).det < 0 := by
    simpa only [hMetric, hDet] using (neg_one_lt_zero : (-1 : ℝ) < 0)
  intro y hy
  have hNear : ∀ᶠ z in 𝓝 y, z ∈ {z : Space3 | a < ‖z‖} :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds hy
  exact station_killing_germ hU hSmoothMetric hSymmU hDetU hXU hLieU
    (hUEquator y hy) (hNear.mono fun z hz' => hEquatorZero z hz')

end QG.Scalar.Measurements.Stations
