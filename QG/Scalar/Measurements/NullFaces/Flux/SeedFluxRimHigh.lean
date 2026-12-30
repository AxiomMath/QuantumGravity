import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxEven
import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxRimHighWeight
import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimMomentum

/-! The even Green boundary expression at the marked rim. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Duo Harmonics ModeIndex Param QuotientPoint Seed angular dot2 movePoints)
open QG.Canonical.Null (Bondi Diamond completeIn polarGauge polarB polarC polarG polarM polarW rawEven)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private highEnergy_a from QG.Scalar.Measurements.NullFaces.Flux.SeedHighEnergyCoefficients
open private seedFluxEven_det_pos from QG.Scalar.Measurements.NullFaces.Flux.SeedFluxEven

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem seedFluxRimHigh_of_orbits (D : Diamond e b z) (a : ℝ)
    (hr : 0 < D.rim) (hM : IsUnit (polarM D a D.rim).det)
    (Y Z : ℝ → Duo) (y₁ α₁ y₂ α₂ : ℝ)
    (hY : Y D.rim = (polarB D a D.rim).mulVec ![y₁,α₁])
    (hZ : Z D.rim = (polarB D a D.rim).mulVec ![y₂,α₂])
    (hN : seedPolarMomentum D a Y D.rim = (polarM D a D.rim).mulVec ![y₁,α₁])
    (hT : seedPolarMomentum D a Z D.rim = (polarM D a D.rim).mulVec ![y₂,α₂]) :
    seedFluxEvenBoundary D a Y Z D.rim =
      seedFluxRimWeight D a * (a * D.rim * y₁ / 2 * α₂ - α₁ * (a * D.rim * y₂ / 2)) := by
  have hShiftY : seedFluxEvenShift D a Y D.rim = ![y₁,α₁] := by
    rw [seedFluxEvenShift,hN,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hM,Matrix.one_mulVec]
  have hShiftZ : seedFluxEvenShift D a Z D.rim = ![y₂,α₂] := by
    rw [seedFluxEvenShift,hT,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hM,Matrix.one_mulVec]
  simp only [seedFluxEvenBoundary,seedFluxEvenRead,hShiftY,hShiftZ,hY,hZ,sub_self]
  norm_num [dot2,polarM,polarB,polarC,polarG,polarW,seedFluxRimWeight,
    Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.mul_apply,Matrix.transpose_apply]
  field_simp [hr.ne',(QG.Geometry.gamma_pos c).ne']
  ring

/-- The marked high even boundary is the rim weight times the skew product
of the two actual projected Bondi displacements. -/
theorem SeedDiamondRawInputs.signedGreen_fluxEvenBoundary_rim
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    FacePolarCertified D →
    ∀ {J₁ R₁ A₁ J₂ R₂ A₂ : Source}, completeIn D J₁ →
      Green c D.g D.field D.slab J₁ R₁ true → Green c D.g D.field D.slab J₁ A₁ false →
      completeIn D J₂ →
      Green c D.g D.field D.slab J₂ R₂ true → Green c D.g D.field D.slab J₂ A₂ false →
      ∀ {ξ₁ ξ₂ : Four → Four},
      let v₁ := movePoints D.g D.field (A₁-R₁) ξ₁
      let v₂ := movePoints D.g D.field (A₂-R₂) ξ₂
      polarGauge D.q D.patch ξ₁ v₁ → Bondi D v₁.1 →
      polarGauge D.q D.patch ξ₂ v₂ → Bondi D v₂.1 →
      ∀ (H : Harmonics) (j : ModeIndex), 2 ≤ j.degree →
      ∀ {Y Z : ℝ → Duo},
      (∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m Y r) →
      (∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m Z r) →
      (∀ r ∈ Ioc 0 D.rim, Y =ᶠ[𝓝 r] rawEven D H v₁ j) →
      (∀ r ∈ Ioc 0 D.rim, Z =ᶠ[𝓝 r] rawEven D H v₂ j) →
      let p : QuotientPoint := (0,D.rim)
      let X₁ := P.polarLieCoordinate ξ₁
      let X₂ := P.polarLieCoordinate ξ₂
      seedFluxEvenBoundary D (angular j) Y Z D.rim = seedFluxRimWeight D (angular j) *
        (seedPolarLieBeta H j X₁ p * seedPolarLieAlpha H j X₂ p -
          seedPolarLieAlpha H j X₁ p * seedPolarLieBeta H j X₂ p) := by
  intro D hD J₁ R₁ A₁ J₂ R₂ A₂ hJ₁ hR₁ hA₁ hJ₂ hR₂ hA₂ ξ₁ ξ₂ v₁ v₂
    hGauge₁ hBondi₁ hGauge₂ hBondi₂ H j hj Y Z hY hZ hYG hZG p X₁ X₂
  let r := D.rim
  let a := angular j
  have hr : r ∈ Ioc 0 D.rim := ⟨P.rim_pos,le_rfl⟩
  have hr' : r ∈ Icc 0 D.rim := ⟨hr.1.le,hr.2⟩
  have ha : 2 < a := by linarith [highEnergy_a j hj]
  have hM : IsUnit (polarM D a r).det :=
    isUnit_iff_ne_zero.mpr (seedFluxEven_det_pos P hχ hz hD j hj hr).ne'
  obtain ⟨hRaw₁,hMomentum₁⟩ := P.signedGreen_rimOrbit_explicit hχ hz
    hJ₁ hR₁ hA₁ hGauge₁ hBondi₁ H j ha
  obtain ⟨hRaw₂,hMomentum₂⟩ := P.signedGreen_rimOrbit_explicit hχ hz
    hJ₂ hR₂ hA₂ hGauge₂ hBondi₂ H j ha
  have hβ₁ : seedPolarLieBeta H j X₁ p = a * r * seedPolarLieY H j X₁ p / 2 :=
    (P.signedGreen_rimProjectedGauge hχ hz hJ₁ hR₁ hA₁ hGauge₁ hBondi₁ H j ha).self_of_nhds.2.2.2
  have hβ₂ : seedPolarLieBeta H j X₂ p = a * r * seedPolarLieY H j X₂ p / 2 :=
    (P.signedGreen_rimProjectedGauge hχ hz hJ₂ hR₂ hA₂ hGauge₂ hBondi₂ H j ha).self_of_nhds.2.2.2
  have hPrimitive₁ := P.signedGreen_projectedMomentum_eq_primitive hχ hz
    hR₁ hA₁ hGauge₁ hBondi₁ H j ha hY hYG hr'
  have hPrimitive₂ := P.signedGreen_projectedMomentum_eq_primitive hχ hz
    hR₂ hA₂ hGauge₂ hBondi₂ H j ha hZ hZG hr'
  have hExt₁ := seedPolarMomentum_eqOn D a (fun s hs => (hYG s hs).deriv_eq) hr'
  have hExt₂ := seedPolarMomentum_eqOn D a (fun s hs => (hZG s hs).deriv_eq) hr'
  rw [hβ₁,hβ₂]
  exact seedFluxRimHigh_of_orbits D a hr.1 hM Y Z
    (seedPolarLieY H j X₁ p) (seedPolarLieAlpha H j X₁ p)
    (seedPolarLieY H j X₂ p) (seedPolarLieAlpha H j X₂ p)
    ((hYG r hr).eq_of_nhds.trans hRaw₁)
    ((hZG r hr).eq_of_nhds.trans hRaw₂)
    (hExt₁.trans (hPrimitive₁.symm.trans hMomentum₁))
    (hExt₂.trans (hPrimitive₂.symm.trans hMomentum₂))

end QG.Scalar.Laboratory
