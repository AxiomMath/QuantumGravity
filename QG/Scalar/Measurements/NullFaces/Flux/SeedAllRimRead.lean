import QG.Scalar.Measurements.NullFaces.Flux.SeedLowRimRead
import QG.Scalar.Measurements.NullFaces.Flux.SeedOddRim
import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimRead

/-! All endpoints of the original curved affine read on one signed move. -/

noncomputable section

open Filter Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param Harmonics ModeIndex angular movePoints radialMap)
open QG.Canonical.Null (Bondi completeIn polarGauge rawEven NullData Strict)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedPhysicalAffineRead_eval from QG.Scalar.Measurements.NullFaces.MasterFields.SeedPhysicalPolarRead

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b B : ℝ} {χ : Test} {θ : Param}

/-- The all-mode affine read of one actual signed Bondi move vanishes off
the open marked interval, including the upper endpoint. -/
theorem SeedDiamondRawInputs.signedGreen_physicalAffineRead_zero_off_open_of_move
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    FacePolarCertified D → Strict D B true →
    ∀ {J R A : Source}, completeIn D J → Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ (V : SeedMasterMove P hχ hz (A-R)) (H : Harmonics),
        let Y := seedTraceRawEven P V.K V.E H
        let F := V.read H
        NullData D H true (A-R) F ∧
        (∀ j t, t ∉ Ioo 0 D.B → F j t = 0) ∧
        ∀ j : ModeIndex, ∀ r ∈ Icc 0 P.rim, ∀ m : ℕ,
          ContDiffAt ℝ m (Y j) r ∧
          ContDiffAt ℝ m (seedPolarFirstCore D (angular j) (Y j)) r ∧
          ContDiffAt ℝ m (seedPolarMomentum D (angular j) (Y j)) r := by
  intro D hD hStrict J R A hJ hR hA V H Y F
  have hRead := P.signedGreen_physicalAffineRead_rim_of_move hχ hz hD hJ hR hA V
  obtain ⟨hData,hOff,hHigh,hSmooth⟩ := hRead H
  let v := movePoints D.g D.field (A-R) V.ξ
  have hRim : D.rim ∈ Ioc 0 D.rim := ⟨P.rim_pos,le_rfl⟩
  have hRimRead (j : ModeIndex) : F j D.B = 0 := by
    have hF : F j D.B = seedPhysicalAffineRead D H (A-R) v Y j (D.affine D.rim) := by
      rw [D.ends.2.1]
      rfl
    by_cases ho : j.type = .odd
    · have hOdd := (P.signedGreen_oddRim hχ hz hJ hR hA).self_of_nhds H j
      rw [hF,seedPhysicalAffineRead_eval D H (A-R) v Y j hRim,ite_eq_left ho]
      exact hOdd
    by_cases hdeg : 2 ≤ j.degree
    · exact hHigh j ho hdeg
    rw [hF,seedPhysicalAffineRead_eval D H (A-R) v Y j hRim,ite_eq_right ho,ite_eq_right hdeg]
    exact P.signedGreen_lowRimRead hχ hz hStrict hJ hR hA V.gauge V.bondi H j (Nat.lt_of_not_ge hdeg)
      (fun r hr m => (hSmooth j r hr m).1)
      (fun r hr => P.traceRawEven_agrees hχ hz v V.K V.E V.metric V.scalar H j hr)
  refine ⟨hData,?_,hSmooth⟩
  intro j t ht
  by_cases htB : t = D.B
  · subst t
    exact hRimRead j
  · exact hOff j t fun ht' => ht ⟨ht'.1,lt_of_le_of_ne ht'.2 htB⟩

/-- The all-mode affine read of one actual signed Bondi move vanishes off
the open marked interval, including the upper endpoint. -/
theorem SeedDiamondRawInputs.signedGreen_physicalAffineRead_zero_off_open
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    FacePolarCertified D → Strict D B true →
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
          (∀ j t, t ∉ Ioo 0 D.B → F j t = 0) ∧
          ∀ j : ModeIndex, ∀ r ∈ Icc 0 P.rim, ∀ m : ℕ,
            ContDiffAt ℝ m (Y j) r ∧
            ContDiffAt ℝ m (seedPolarFirstCore D (angular j) (Y j)) r ∧
            ContDiffAt ℝ m (seedPolarMomentum D (angular j) (Y j)) r := by
  intro D hD hStrict J R A hJ hR hA
  obtain ⟨V⟩ := P.signedGreen_masterMove hχ hz hR hA
  exact ⟨V.ξ,V.K,V.E,V.gauge,V.bondi,V.metricSmooth,V.metric,V.onCut,V.scalar,
    P.signedGreen_physicalAffineRead_zero_off_open_of_move hχ hz hD hStrict hJ hR hA V⟩

end QG.Scalar.Laboratory
