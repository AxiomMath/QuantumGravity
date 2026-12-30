import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimMomentum
import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimProfile
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterTrace

/-! High even endpoint cancellation on the original signed affine read. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param Duo Harmonics ModeIndex angular radialMap movePoints)
open QG.Canonical.Null (Bondi completeIn polarGauge polarProfile rawEven NullData)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedPhysicalAffineRead_eval from QG.Scalar.Measurements.NullFaces.MasterFields.SeedPhysicalPolarRead

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The given high-mode profile has zero marked endpoint whenever it uses
the original raw even read of the common signed Bondi displacement. -/
theorem SeedDiamondRawInputs.signedGreen_rimProfile
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    FacePolarCertified D →
    ∀ {J R A : Source}, completeIn D J → Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ (H : Harmonics) (j : ModeIndex), 2 ≤ j.degree →
      ∀ {Y : ℝ → Duo}, ContinuousAt Y 0 →
        (∀ r ∈ Ioc 0 D.rim, Y r = rawEven D H v j r) →
        ∀ {F : ℝ → ℝ}, polarProfile D H v j F → F D.B = 0 := by
  intro D hD J R A hJ hR hA ξ v hGauge hBondi H j hj Y hY hYEq F hF
  have hj' : (2 : ℝ) ≤ j.degree := by exact_mod_cast hj
  have ha : 2 < angular j := by
    unfold angular
    nlinarith [mul_nonneg (sub_nonneg.mpr hj') (show 0 ≤ (j.degree : ℝ)+3 by positivity)]
  obtain ⟨hN0,hN⟩ := P.projectedMomentum_vertex hχ hz hGauge H j hY hYEq
  exact seedPolarRim_profile_of_orbit D H j v hD hj P.rim_pos hF hN0 hN
    (fun r hr => P.signedGreen_projectedMomentum hχ hz hR hA hGauge hBondi H j ha hr)
    (P.signedGreen_rimOrbit hχ hz hJ hR hA hGauge hBondi H j ha)

/-- The existing signed affine read vanishes at the marked rim for every
even mode of degree at least two, on the same move and raw even data. -/
theorem SeedDiamondRawInputs.signedGreen_physicalAffineRead_rim_of_move
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    FacePolarCertified D →
    ∀ {J R A : Source}, completeIn D J → Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ (V : SeedMasterMove P hχ hz (A-R)) (H : Harmonics),
        let Y := seedTraceRawEven P V.K V.E H
        let F := V.read H
        NullData D H true (A-R) F ∧
        (∀ j t, t ∉ Ioc 0 D.B → F j t = 0) ∧
        (∀ j : ModeIndex, j.type ≠ .odd → 2 ≤ j.degree → F j D.B = 0) ∧
        ∀ j : ModeIndex, ∀ r ∈ Icc 0 P.rim, ∀ m : ℕ,
          ContDiffAt ℝ m (Y j) r ∧
          ContDiffAt ℝ m (seedPolarFirstCore D (angular j) (Y j)) r ∧
          ContDiffAt ℝ m (seedPolarMomentum D (angular j) (Y j)) r := by
  intro D hD J R A hJ hR hA V H Y F
  have hRead := P.physicalAffineRead_of_bondiMove hχ hz V.gauge V.bondi V.metricSmooth
    V.metric V.onCut V.scalar
  obtain ⟨hData,hOff,hSmooth⟩ := hRead H
  refine ⟨hData,hOff,?_,hSmooth⟩
  intro j hj hdeg
  let v := movePoints D.g D.field (A-R) V.ξ
  have hY (r : ℝ) (hr : r ∈ Icc 0 D.rim) (m : ℕ) : ContDiffAt ℝ m (Y j) r :=
    (hSmooth j r hr m).1
  have hAgree (r : ℝ) (hr : r ∈ Ioc 0 D.rim) : Y j =ᶠ[𝓝 r] rawEven D H v j :=
    P.traceRawEven_agrees hχ hz v V.K V.E V.metric V.scalar H j hr
  have hProfile : polarProfile D H v j (F j) := by
    obtain ⟨_,_,hZero,hCont,hODE⟩ := P.physicalPolarMomentum hχ hz (angular j) (Y j) hY
    refine ⟨seedPolarMomentum D (angular j) (Y j),hZero,hCont,?_⟩
    intro r hr
    refine ⟨?_,?_⟩
    · rw [← (hAgree r hr).deriv_eq]
      exact hODE r hr
    · change seedPhysicalAffineRead D H (A-R) v Y j (D.affine r) = _
      rw [seedPhysicalAffineRead_eval D H (A-R) v Y j hr,ite_eq_right hj,ite_eq_left hdeg,
        (hAgree r hr).eq_of_nhds]
  exact P.signedGreen_rimProfile hχ hz hD hJ hR hA V.gauge V.bondi H j hdeg
    (hY 0 ⟨le_rfl,P.rim_pos.le⟩ 0).continuousAt (fun r hr => (hAgree r hr).eq_of_nhds) hProfile

/-- The existing signed affine read vanishes at the marked rim for every
even mode of degree at least two, on the same move and raw even data. -/
theorem SeedDiamondRawInputs.signedGreen_physicalAffineRead_rim
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    FacePolarCertified D →
    ∀ {J R A : Source}, completeIn D J → Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∃ (ξ : Four → Four) (K : FlatFaceRayPoint → Tensor) (E : FlatFaceRayPoint → ℝ),
        let h := A-R
        let v := movePoints D.g D.field h ξ
        polarGauge D.q D.patch ξ v ∧ Bondi D v.1 ∧
        (∀ a ∈ P.U ×ˢ P.S, 0 ≤ a.2 → ∀ n : Space3, ∀ m : ℕ, ContDiffAt ℝ m K (a,n)) ∧
        (∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 → v.1 (radialMap D.q a n) = a.2^2 • K (a,n)) ∧
        (∀ r ∈ Icc 0 P.rim, ∀ n : Angle, ∀ m : ℕ, ContDiffAt ℝ m E ((0,r),n.val)) ∧
        (∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 → E (a,n) = v.2 (radialMap D.q a n)) ∧
        ∀ H : Harmonics,
          let Y := fun j => seedTraceRawEven P K E H j
          let F := seedPhysicalAffineRead D H h v Y
          NullData D H true h F ∧
          (∀ j t, t ∉ Ioc 0 D.B → F j t = 0) ∧
          (∀ j : ModeIndex, j.type ≠ .odd → 2 ≤ j.degree → F j D.B = 0) ∧
          ∀ j : ModeIndex, ∀ r ∈ Icc 0 P.rim, ∀ m : ℕ,
            ContDiffAt ℝ m (Y j) r ∧
            ContDiffAt ℝ m (seedPolarFirstCore D (angular j) (Y j)) r ∧
            ContDiffAt ℝ m (seedPolarMomentum D (angular j) (Y j)) r := by
  intro D hD J R A hJ hR hA
  obtain ⟨V⟩ := P.signedGreen_masterMove hχ hz hR hA
  exact ⟨V.ξ,V.K,V.E,V.gauge,V.bondi,V.metricSmooth,V.metric,V.onCut,V.scalar,
    P.signedGreen_physicalAffineRead_rim_of_move hχ hz hD hJ hR hA V⟩

end QG.Scalar.Laboratory
