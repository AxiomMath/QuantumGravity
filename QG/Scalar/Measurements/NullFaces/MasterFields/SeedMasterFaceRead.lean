import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterPolarVariables
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterEven
import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarLocal
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedPhysicalPolarRead

/-! Restriction of the signed polar master field to the literal affine read. -/

noncomputable section

open Filter Matrix Metric Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param Duo Harmonics ModeIndex angular movePoints polarA dot2)
open QG.Canonical.Null (Bondi Diamond polarGauge polarB polarM polarC polarG polarW rawEven φr φu)
open scoped ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleG from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private polarEntries polarColumns from QG.Scalar.Measurements.NullFaces.Charts.SeedPolarMomentumDerivative
open private seedHighPolarX seedHighPolarY seedHighPolarW seedHighPolarM seedHighPolarB
  from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private seedMasterReducedP₀ from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedConstraints
open private seedMasterEven_angular_ge from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterEven
open private seedPhysicalAffineRead_eval from QG.Scalar.Measurements.NullFaces.MasterFields.SeedPhysicalPolarRead

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem seedMaster_faceMatrices (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (a r : ℝ) :
    let D := P.realize hχ hz
    seedHighPolarM P a (0,r) = polarM D a r ∧ seedHighPolarB P a (0,r) = polarB D a r := by
  intro D
  have hF : radialSliceDeriv P.fields.φ (0,r) = φr D r := rfl
  have hU : angularSliceDeriv P.fields.φ (0,r) = φu D r := rfl
  have hk : P.fields.k (0,r) = D.k (0,r) := rfl
  have hV : P.fields.V (0,r) = D.V (0,r) := rfl
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [seedHighPolarM,polarEntries,seedHighPolarX,seedHighPolarY,seedHighPolarW,monopoleG,
        hF,hU,hk,hV,polarM,polarC,polarG,polarW,dot2,Fin.sum_univ_two,pow_two,mul_assoc]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [seedHighPolarB,polarColumns,seedHighPolarX,seedHighPolarY,monopoleG,hF,hU,
        polarB,polarC,polarG]

/-- The signed shape and scalar pair restricts to the original raw even
read on the initial leaf for every positive radius and high mode. -/
theorem seedMaster_faceRawEven (D : Diamond e b z) (H : Harmonics) (v : Source)
    (j : ModeIndex) (hdeg : 2 ≤ j.degree) {r : ℝ} (hr : 0 < r) :
    seedMasterReducedH c (angular j) (seedMasterReadShear D H j v.1)
      (seedMasterReadScalar D H j v.2) (0,r) = rawEven D H v j r := by
  have ha : 2 < angular j := by linarith [seedMasterEven_angular_ge hdeg]
  have hA : 0 < polarA c (angular j) := Real.sqrt_pos.2
    (div_pos (mul_pos (by linarith) (sub_pos.2 ha)) (QG.Geometry.gamma_pos c))
  ext i
  fin_cases i
  · change polarA c (angular j) * (r * seedMasterReadShear D H j v.1 (0,r)) = rawEven D H v j r 0
    rw [seedMasterReadShear_zero D H j v hr hdeg,seedProjectedShear,← mul_assoc,← mul_div_assoc,
      mul_div_cancel_left₀ _ (mul_ne_zero hA.ne' hr.ne')]
  · rfl

private theorem seedMaster_faceRawEven_all (D : Diamond e b z) (H : Harmonics) (v : Source)
    (j : ModeIndex) {r : ℝ} (hr : 0 < r) :
    seedMasterReducedH c (angular j) (seedMasterReadShear D H j v.1)
      (seedMasterReadScalar D H j v.2) (0,r) = rawEven D H v j r := by
  by_cases hdeg : 2 ≤ j.degree
  · exact seedMaster_faceRawEven D H v j hdeg hr
  have hd : j.degree = 0 ∨ j.degree = 1 := by omega
  have hA : polarA c (angular j) = 0 := by
    rcases hd with hd | hd <;> norm_num [polarA,angular,hd]
  ext i
  fin_cases i
  · change polarA c (angular j) * (r * seedMasterReadShear D H j v.1 (0,r)) =
      polarA c (angular j) * r * _
    simp only [hA,zero_mul]
  · rfl

/-- The two local momenta of the reduced pair restrict to the projected
momentum on the same positive cut of the original signed displacement. -/
theorem SeedDiamondRawInputs.signedGreen_seedMasterFaceMomentum
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → ∀ (H : Harmonics) (j : ModeIndex),
      ∀ {r : ℝ}, r ∈ Ioc 0 D.rim →
      seedMasterReducedMomentum P (angular j) (seedMasterReadShear D H j v.1)
        (seedMasterReadScalar D H j v.2) (seedMasterReadShift D H j v.1)
        (seedMasterReadLapse D H j v.1) (seedMasterReadClock D H j v.1) (0,r) =
      seedProjectedMomentum D H j v r := by
  intro D J R A hR hA ξ v hGauge H j r hr
  have hp : ((0 : ℝ),r) ∈ D.patch := D.chart.2.1 hr
  have hk : D.k (0,r) ≠ 0 := (D.chart.2.2.2 (0,r) hp).1.ne'
  have hFields (n : Angle) := seedSphere_fields_contDiffAt D v.1 (p := ((0,r),n.val)) hp
    (P.seedSphere_signed_regular hχ hz hR hA hGauge (0,r) hp n.val
      (mem_sphere_zero_iff_norm.mp n.property) 1).1
    (P.seedSphere_V_contDiffAt hχ hz (0,r) hp 1)
  have hClock := seedMasterReadClock_zero D H j v.1 hr.1.ne' hk
    (fun n => (hFields n).1.continuousAt.comp (f := fun s : Space3 => ((0,r),s))
      (continuousAt_const.prodMk continuousAt_id))
    (fun n => (hFields n).2.1.continuousAt.comp (f := fun s : Space3 => ((0,r),s))
      (continuousAt_const.prodMk continuousAt_id))
  have hShift : (fun s => seedMasterReadShift D H j v.1 (0,s)) = seedProjectedShift D H j v.1 :=
    funext (seedMasterReadShift_zero D H j v.1)
  have hShift' : radialSliceDeriv (seedMasterReadShift D H j v.1) (0,r) =
      deriv (seedProjectedShift D H j v.1) r :=
    congrArg (fun f : ℝ → ℝ => deriv f r) hShift
  have hF : radialSliceDeriv P.fields.φ (0,r) = φr D r := rfl
  have hG : monopoleG P (0,r) = r * φu D r := rfl
  have hk' : P.fields.k (0,r) = D.k (0,r) := rfl
  have hV : P.fields.V (0,r) = D.V (0,r) := rfl
  simp only [seedMasterReducedMomentum,seedMasterReducedQ,seedMasterReducedP₀,seedProjectedMomentum,
    seedMaster_faceRawEven_all D H v j hr.1,seedMasterReadLapse_zero,seedMasterReadShift_zero,
    hClock,hShift',hF,hG,hk',hV,mul_assoc]

/-- The literal affine read of a nonodd high mode is the corresponding
component of the signed polar master field in action units. -/
theorem SeedDiamondRawInputs.signedGreen_seedMasterFaceRead
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ (H : Harmonics) (j : ModeIndex), j.type ≠ .odd → 2 ≤ j.degree →
      ∀ (Y : ModeIndex → ℝ → Duo),
      (∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m (Y j) r) →
      (∀ r ∈ Ioc 0 D.rim, Y j =ᶠ[𝓝 r] rawEven D H v j) →
      ∀ {r : ℝ}, r ∈ Ioc 0 D.rim →
      let s := seedMasterReadShear D H j v.1
      let ψ := seedMasterReadScalar D H j v.2
      let U := seedMasterReadShift D H j v.1
      let ℓ := seedMasterReadLapse D H j v.1
      let w := seedMasterReadClock D H j v.1
      let Hraw := seedMasterReducedH c (angular j) s ψ
      let n := seedMasterReducedMomentum P (angular j) s ψ U ℓ w
      seedPhysicalAffineRead D H (A-R) v Y j (D.affine r) =
        seedMasterTransform P (angular j) Hraw n (0,r) (if j.type = .polar then 0 else 1) /
          Real.sqrt c.hbar := by
  intro D J R A hR hA ξ v hGauge hBondi H j hj hdeg Y hY hGerm r hr s ψ U ℓ w Hraw n
  have ha : 2 < angular j := by linarith [seedMasterEven_angular_ge hdeg]
  have hClosed := Ioc_subset_Icc_self hr
  have hPrimitive := P.signedGreen_projectedMomentum_eq_primitive hχ hz hR hA hGauge hBondi
    H j ha hY hGerm hClosed
  have hExt := seedPolarMomentum_eqOn D (angular j) (fun t ht => (hGerm t ht).deriv_eq) hClosed
  have hMom : n (0,r) = seedProjectedMomentum D H j v r :=
    P.signedGreen_seedMasterFaceMomentum hχ hz hR hA hGauge H j hr
  have hN : seedPolarMomentum D (angular j) (Y j) r = n (0,r) :=
    hExt.trans (hPrimitive.symm.trans hMom.symm)
  have hRaw : Hraw (0,r) = rawEven D H v j r := seedMaster_faceRawEven D H v j hdeg hr.1
  obtain ⟨hM,hB⟩ := seedMaster_faceMatrices P hχ hz (angular j) r
  rw [seedPhysicalAffineRead_eval D H (A-R) v Y j hr,ite_eq_right hj,ite_eq_left hdeg,
    (hGerm r hr).eq_of_nhds,hN,seedMasterTransform,seedMasterOrbit,hM,hB,hRaw]

end QG.Scalar.Laboratory
