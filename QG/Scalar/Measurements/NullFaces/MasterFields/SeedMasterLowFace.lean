import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterFaceRead
import QG.Scalar.Measurements.NullFaces.Flux.SeedLowRimRead

/-! Restriction of the low signed master fields to the literal affine reads. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param Duo Harmonics ModeIndex angular movePoints Dlow)
open QG.Canonical.Null (Bondi Strict polarGauge polarB polarM rawEven φu c₁ lowW)
open scoped ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private seedMaster_faceRawEven_all seedMaster_faceMatrices
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterFaceRead
open private seedPhysicalAffineRead_eval from QG.Scalar.Measurements.NullFaces.MasterFields.SeedPhysicalPolarRead

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b B : ℝ} {χ : Test} {θ : Param}

/-- On every positive cut of a strict seed face, the monopole uses the
scalar orbit correction and the dipole uses the second transformed component. -/
theorem SeedDiamondRawInputs.signedGreen_seedMasterLowFaceRead
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    Strict D B true →
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ (H : Harmonics) (j : ModeIndex), j.degree < 2 →
      ∀ (Y : ModeIndex → ℝ → Duo),
      (∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m (Y j) r) →
      (∀ r ∈ Ioc 0 D.rim, Y j =ᶠ[𝓝 r] rawEven D H v j) →
      ∀ {r : ℝ}, r ∈ Ioc 0 D.rim →
      let a := angular j
      let s := seedMasterReadShear D H j v.1
      let ψ := seedMasterReadScalar D H j v.2
      let U := seedMasterReadShift D H j v.1
      let ℓ := seedMasterReadLapse D H j v.1
      let w := seedMasterReadClock D H j v.1
      let Hraw := seedMasterReducedH c a s ψ
      let n := seedMasterReducedMomentum P a s ψ U ℓ w
      seedPhysicalAffineRead D H (A-R) v Y j (D.affine r) =
        (if j.degree = 0 then Hraw (0,r) 1 - n (0,r) 1 / (r*φu D r)
          else seedMasterTransform P a Hraw n (0,r) 1) / Real.sqrt c.hbar := by
  intro D hStrict J R A hR hA ξ v hGauge hBondi H j hj Y hY hGerm r hr a s ψ U ℓ w Hraw n
  have hEven : j.type ≠ .odd := by
    intro ho
    exact (Nat.not_le_of_lt hj) (j.high (by simp [ho]))
  have hPrimitive := P.signedGreen_lowMomentum_eq_primitive hχ hz hR hA hGauge hBondi
    H j hj hY hGerm hr
  have hMom : n (0,r) = seedProjectedMomentum D H j v r :=
    P.signedGreen_seedMasterFaceMomentum hχ hz hR hA hGauge H j hr
  have hN : seedPolarMomentum D (angular j) (Y j) r = n (0,r) := (hMom.trans hPrimitive).symm
  have hRaw : Hraw (0,r) = rawEven D H v j r := seedMaster_faceRawEven_all D H v j hr.1
  have hRead := P.lowFace_read_eq_primitive hχ hz hStrict H v j hj hY hGerm hr
  rw [seedPhysicalAffineRead_eval D H (A-R) v Y j hr,ite_eq_right hEven,
    ite_eq_right (Nat.not_le_of_lt hj),hRead,hN,← hRaw]
  by_cases hMono : j.degree = 0
  · simp only [ite_eq_left hMono]
    rfl
  · simp only [ite_eq_right hMono]
    obtain ⟨hM,hB⟩ := seedMaster_faceMatrices P hχ hz a r
    rw [seedMasterTransform,seedMasterOrbit,hM,hB]

end QG.Scalar.Laboratory
