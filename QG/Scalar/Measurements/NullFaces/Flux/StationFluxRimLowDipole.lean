import QG.Scalar.Measurements.NullFaces.Flux.StationFluxLowRead
import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxRimHighWeight

/-! The first low scalar pivot expressed using the actual dipole displacement. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param Duo ModeIndex angular dot2 polarA Dlow movePoints)
open QG.Canonical.Null (Diamond Bondi Strict completeIn polarGauge rawEven φr φu c₁ lowW
  polarB polarC polarG polarJ polarM polarW)
open QG.Scalar.Barriers (modes)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private stationFluxLow_raw_rep from QG.Scalar.Measurements.NullFaces.Flux.StationFluxLowRead
open private lowRim_read_eq SeedDiamondRawInputs.lowRim_scalarCoefficients from
  QG.Scalar.Measurements.NullFaces.Flux.SeedLowRimRead
open private SeedDiamondRawInputs.lowFace_coefficients from QG.Scalar.Measurements.NullFaces.Charts.SeedLowFaceInverse

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b B : ℝ} {χ : Test} {θ : Param}

private theorem stationFluxRimLow_weight_dipole (D : Diamond e b z) (hr : 0 < D.rim) :
    seedFluxRimWeight D 2 = lowW D D.rim / D.rim := by
  unfold seedFluxRimWeight lowW polarW c₁
  dsimp only
  field_simp [hr.ne', (QG.Geometry.gamma_pos c).ne']
  ring

private theorem SeedDiamondRawInputs.signedGreen_stationFluxRimLow_dipole
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    Strict D B true →
    ∀ {J R A : Source}, completeIn D J → Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ (j : ModeIndex), j.degree = 1 →
      let y (r : ℝ) := rawEven D modes v j r 1
      let p : QG.ScalarModel.Null.QuotientPoint := (0,D.rim)
      let X := P.polarLieCoordinate ξ
      let β := seedPolarLieBeta modes j X p
      let α := seedPolarLieAlpha modes j X p
      y D.rim = (c₁ D D.rim / D.rim) * β + (D.rim * φu D D.rim) * α ∧
        Dlow (c₁ D) y D.rim = -(lowW D D.rim / c₁ D D.rim) * α := by
  intro D hStrict J R A hJ hR hA ξ v hGauge hBondi j hj y p X β α
  let r := D.rim
  let C := c₁ D
  let G (s : ℝ) := s * φu D s
  let δ := seedPolarLieY modes j X p
  have hr : r ∈ Ioc 0 D.rim := ⟨P.rim_pos,le_rfl⟩
  have hj' : j.degree < 2 := by omega
  have ha : angular j = 2 := by norm_num [angular,hj]
  have hC : C r ≠ 0 := (SeedDiamondRawInputs.lowFace_coefficients P hχ hz hStrict r hr).2.1.2
  obtain ⟨Y,_,hYC,hAgree⟩ := stationFluxLow_raw_rep P hχ hz hR hA hGauge modes j hj'
  let Z (s : ℝ) := Y s 1
  let N (s : ℝ) := seedPolarMomentum D (angular j) Y s 0
  obtain ⟨_,hNs,hN0,_,hNd⟩ := P.physicalPolarMomentum hχ hz (angular j) Y hYC
  have hZ (s : ℝ) (hs : s ∈ Icc 0 D.rim) : ContDiffAt ℝ 2 Z s :=
    (contDiffAt_pi.mp (hYC s hs 2)) 1
  have hYZ : EqOn y Z (Ioc 0 D.rim) := fun s hs =>
    congrFun (hAgree s hs).eq_of_nhds.symm 1
  have hNC : ContinuousOn N (Icc 0 D.rim) := fun s hs =>
    ((contDiffAt_pi.mp (hNs s hs 0)) 0).continuousAt.continuousWithinAt
  have hN (s : ℝ) (hs : s ∈ Ioc 0 D.rim) : HasDerivAt N (2 * (C s * deriv Z s)) s := by
    have h := hasDerivAt_pi.mp (hNd s hs) (0 : Fin 2)
    have hZs : deriv Y s 1 = deriv Z s :=
      ((hasDerivAt_pi.mp (hYC s (Ioc_subset_Icc_self hs) 1).differentiableAt_one.hasDerivAt) 1).deriv.symm
    apply h.congr_deriv
    change (2 : ℝ) * ((polarB D (angular j) s).transpose.mulVec (deriv Y s)) 0 -
      ((polarJ D s).transpose.mulVec (seedPolarMomentum D (angular j) Y s)) 0 = _
    norm_num [ha,polarB,polarG,polarC,polarJ,polarA,Matrix.mulVec,dotProduct,
      Fin.sum_univ_two,hZs,C,c₁]
    exact Or.inl (by ring)
  have hCC : ContinuousOn C (Icc 0 D.rim) := fun s hs =>
    ((contDiffAt_id.pow 2).mul (SeedDiamondRawInputs.lowRim_scalarCoefficients P hχ hz s hs).1).continuousAt.continuousWithinAt
  have hPrimitive := P.signedGreen_lowMomentum_eq_primitive hχ hz hR hA hGauge hBondi
    modes j hj' hYC hAgree hr
  obtain ⟨hRaw,hLocal⟩ := P.signedGreen_lowRimOrbit_explicit hχ hz hJ hR hA hGauge hBondi modes j hj'
  have hRimRaw : y r = C r * δ + G r * α := by
    have h := congrFun hRaw (1 : Fin 2)
    simpa [ha,polarB,polarC,polarG,Matrix.mulVec,dotProduct,Fin.sum_univ_two,C,c₁,G,
      y,r,p,X,δ,α,mul_assoc] using h
  have hRimN : N r = (C r)^2 * δ + (lowW D r + C r * G r) * α := by
    have h := congrFun (hPrimitive.symm.trans hLocal) (0 : Fin 2)
    change N r = _ at h
    rw [ha] at h
    simp only [polarM,Matrix.mulVec,dotProduct,Fin.sum_univ_two,dot2,polarC,polarG,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.of_apply] at h
    rw [h]
    simp [C,c₁,G,lowW,polarA,r,p,X,δ,α]
    ring
  have hβ : β = r * δ := by
    have h := (P.signedGreen_lowRimProjectedGauge hχ hz hJ hR hA hGauge hBondi modes j).self_of_nhds.2.2.2
    rw [ha] at h
    change β = (2 : ℝ) * r * δ / 2 at h
    linarith
  constructor
  · change y r = C r / r * β + G r * α
    rw [hRimRaw,hβ]
    field_simp [hr.1.ne']
  · change Dlow C y r = -(lowW D r / C r) * α
    rw [lowRim_read_eq hr hCC hZ hYZ (congrFun hN0 0) hNC hN, ← hYZ hr, hRimRaw,hRimN]
    field_simp [hC]
    ring

end QG.Scalar.Laboratory
