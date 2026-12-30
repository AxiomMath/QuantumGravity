import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterPolarJets

/-! Recover the original radial shape and momentum laws from the polar orbit. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleD from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedHighPolarM seedHighPolarB seedHighPolarB₁ seedHighPolarJ
  from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private seedHighPolarS from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarConstraintJets
open private polarHasDerivAt_mulVec from QG.Scalar.Measurements.NullFaces.Charts.FacePolarRadialRead
open private seedMaster_orbitSliceR seedMaster_orbit_value seedMaster_orbit_mulVec_contDiffAt
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOrbitJetsRadial

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The triangular orbit recovers the shape jet and the original momentum
equation. The literal read recovers the vanishing polar defect. -/
theorem SeedDiamondRawInputs.seedMaster_backPolarOrbit
    (E : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {a : ℝ} (ha : 2 ≤ a) {U : Set QuotientPoint} (hU : IsOpen U)
    (hPatch : U ⊆ (E.realize hχ hz).patch)
    (hDet : ∀ q ∈ U, IsUnit (seedHighPolarM E a q).det)
    (H n R₀ : QuotientPoint → Duo) (hH : ContDiffOn ℝ 2 H U) (hn : ContDiffOn ℝ 2 n U)
    (hPolar : ∀ q ∈ U, seedMasterPolarAt E a H n R₀ q) :
    let t := seedMasterOrbit E a n
    let T := seedMasterTransform E a H n
    ∀ p ∈ U,
      radialSliceDeriv H p = seedMasterO E a p *ᵥ radialSliceDeriv T p +
        seedHighPolarB₁ E a p *ᵥ t p ∧
      radialSliceDeriv n p + (seedHighPolarJ E p)ᵀ *ᵥ n p =
        (2 : ℝ) • ((seedHighPolarB E a p)ᵀ *ᵥ radialSliceDeriv H p) ∧
      seedMasterPolarDefect E a H n R₀ p = 0 := by
  intro t T p hp
  let M := seedHighPolarM E a
  let B := seedHighPolarB E a
  let B₁ := seedHighPolarB₁ E a p
  let P := seedMasterP E a p
  let O := seedMasterO E a p
  let J := seedHighPolarJ E p
  let Br := radialSliceDeriv B p
  let D := monopoleD E p
  let C := seedHighPolarC₁ E a p
  let Y := radialSliceDeriv T p
  have hNear : ∀ᶠ q in 𝓝 p, q ∈ U := hU.mem_nhds hp
  have hp' : p ∈ E.U ×ˢ E.S := ⟨(hPatch hp).1,(hPatch hp).2.1⟩
  have hr : 0 < p.2 := (hPatch hp).2.2
  have hM : IsUnit (M p).det := hDet p hp
  have hInv := (E.seedMaster_inverse_contDiffAt a hp' hM 2).1
  have htC : ContDiffAt ℝ 2 t p := seedMaster_orbit_mulVec_contDiffAt hInv (hn.contDiffAt hNear)
  have hBR := seedMaster_orbitSliceR
    ((E.seedMaster_momentumColumns_contDiffAt a hp' 2).2.differentiableAt two_ne_zero)
  have htR := seedMaster_orbitSliceR (htC.differentiableAt two_ne_zero)
  have hHR := seedMaster_orbitSliceR ((hH.contDiffAt hNear).differentiableAt two_ne_zero)
  obtain ⟨_,_,htr,hRead,_⟩ := hPolar p hp
  change radialSliceDeriv t p = J *ᵥ t p + P *ᵥ Y at htr
  have hTr : Y = radialSliceDeriv H p - (Br *ᵥ t p + B p *ᵥ radialSliceDeriv t p) :=
    (hHR.sub (polarHasDerivAt_mulVec hBR htR)).deriv
  have hHr : radialSliceDeriv H p = O *ᵥ Y + B₁ *ᵥ t p := by
    calc
      _ = Y + (Br *ᵥ t p + B p *ᵥ radialSliceDeriv t p) := by rw [hTr,sub_add_cancel]
      _ = _ := by
        rw [htr,show O = 1 + B p * P from rfl,show B₁ = Br + B p * J from rfl]
        simp only [add_mulVec,one_mulVec,← mulVec_mulVec,mulVec_add]
        abel
  have hnVal : n p = M p *ᵥ t p := seedMaster_orbit_value E a n p hM
  have hnNear : n =ᶠ[𝓝 p] fun q => M q *ᵥ t q :=
    hNear.mono fun q hq => seedMaster_orbit_value E a n q (hDet q hq)
  have hPath : Tendsto (fun r : ℝ => (p.1,r)) (𝓝 p.2) (𝓝 p) :=
    continuousAt_const.prodMk continuousAt_id
  let Mr := (2 : ℝ) • ((B p)ᵀ * B₁) - Jᵀ * M p - M p * J
  have hMR : HasDerivAt (fun r => M (p.1,r)) Mr p.2 :=
    E.highPolar_momentum_derivative hχ hz hp' hr ha
  have hnR : radialSliceDeriv n p = Mr *ᵥ t p + M p *ᵥ radialSliceDeriv t p :=
    ((polarHasDerivAt_mulVec hMR htR).congr_of_eventuallyEq (hnNear.comp_tendsto hPath)).deriv
  have hMP := (E.seedMaster_O_data a p hM).2.1
  rw [two_nsmul] at hMP
  have hMr : Mr + M p * J = (B p)ᵀ * B₁ + (B p)ᵀ * B₁ - Jᵀ * M p := by
    dsimp only [Mr]
    rw [two_smul,sub_add_cancel]
  have hMom : radialSliceDeriv n p + Jᵀ *ᵥ n p = (2 : ℝ) • ((B p)ᵀ *ᵥ radialSliceDeriv H p) := by
    rw [hnR,htr,facePolar_reconstruct_moment (t := t p) (Y := Y) hMP hMr,← hHr,← hnVal,
      sub_add_cancel,two_smul]
  change R₀ p = angularSliceDeriv t p + seedHighPolarS E a p *ᵥ t p -
    (D/2) • (P *ᵥ Y) + ((M p)⁻¹ * C) *ᵥ T p at hRead
  have hW : seedMasterRemainder E a H n R₀ p = ((M p)⁻¹ * C) *ᵥ T p := by
    change R₀ p - angularSliceDeriv t p - seedHighPolarS E a p *ᵥ t p +
      (D/2) • (P *ᵥ Y) = _
    rw [hRead]
    abel
  refine ⟨hHr,hMom,?_⟩
  change M p *ᵥ seedMasterRemainder E a H n R₀ p - C *ᵥ T p = 0
  rw [hW,mulVec_mulVec,← mul_assoc,mul_nonsing_inv _ hM,one_mul,sub_self]

end QG.Scalar.Laboratory
