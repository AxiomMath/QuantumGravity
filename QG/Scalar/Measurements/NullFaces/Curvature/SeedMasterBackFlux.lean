import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackPolarOrbit
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterCoefficientsTemporal

/-! The temporal derivative of the original polar momentum after reconstruction. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleD from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedHighPolarM seedHighPolarB seedHighPolarB₁ from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private polarColumns polarEntries from QG.Scalar.Measurements.NullFaces.Charts.SeedPolarMomentumDerivative
open private seedHighPolarD₁ seedHighPolarS from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarConstraintJets
open private polarHasDerivAt_mulVec from QG.Scalar.Measurements.NullFaces.Charts.FacePolarRadialRead
open private seedMaster_orbitSliceU seedMaster_orbit_value
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOrbitJetsRadial

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem seedMaster_backFlux_half {F : Type*} [AddCommGroup F] [Module ℝ F]
    (D : ℝ) (v : F) : (D/2) • (v + v) = D • v := by
  rw [← two_smul ℝ v,smul_smul,div_mul_cancel₀ _ two_ne_zero]

private theorem seedMaster_backFlux_coefficient
    (E : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {p : QuotientPoint} (hp : p ∈ E.U ×ˢ E.S) (hr : 0 < p.2) (a : ℝ) :
    let M := seedHighPolarM E a p
    let Mu := angularSliceDeriv (seedHighPolarM E a) p
    let B := seedHighPolarB E a p
    let B₁ := seedHighPolarB₁ E a p
    let S := seedHighPolarS E a p
    let G₁ := (seedHighPolarD₁ E p * B - S)ᵀ
    seedHighPolarC₁ E a p * B + Mu - M * S - monopoleD E p • (Bᵀ * B₁) = -(G₁ * M) := by
  intro M Mu B B₁ S G₁
  let D := monopoleD E p
  let Bu := angularSliceDeriv (seedHighPolarB E a) p
  let C₀ := M * seedHighPolarD₁ E p - (Buᵀ + Buᵀ) + D • B₁ᵀ
  have hC : seedHighPolarC₁ E a p = C₀ - G₁ * Bᵀ - G₁ * Bᵀ := by
    change M * seedHighPolarD₁ E p - Buᵀ - Buᵀ + D • B₁ᵀ - G₁ * Bᵀ - G₁ * Bᵀ = _
    dsimp only [C₀]
    abel
  have hTemporal : C₀ * B + Mu - M * S - D • (Bᵀ * B₁) = G₁ * Mᵀ := by
    have h := E.seedMaster_temporal_matrix hχ hz hp hr a
    dsimp only at h
    rw [seedMaster_backFlux_half,seedMaster_backFlux_half] at h
    exact h
  have hGram : M + Mᵀ = Bᵀ * B + Bᵀ * B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M,B,seedHighPolarM,seedHighPolarB,polarEntries,polarColumns,Matrix.mul_apply,Fin.sum_univ_two]
    all_goals ring
  calc
    _ = (C₀ * B + Mu - M * S - D • (Bᵀ * B₁)) - G₁ * (Bᵀ * B + Bᵀ * B) := by
      rw [hC]
      noncomm_ring
    _ = _ := by rw [hTemporal,← hGram]; noncomm_ring

/-- The reconstructed polar fields satisfy the temporal momentum identity
on the same open patch as the literal master and back-substitution equations. -/
theorem SeedDiamondRawInputs.seedMaster_backFlux
    (E : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {a : ℝ} (ha : 2 ≤ a) {U : Set QuotientPoint} (hU : IsOpen U)
    (hPatch : U ⊆ (E.realize hχ hz).patch)
    (hDet : ∀ q ∈ U, IsUnit (seedHighPolarM E a q).det)
    (H n R₀ : QuotientPoint → Duo) (hH : ContDiffOn ℝ 2 H U) (hn : ContDiffOn ℝ 2 n U)
    (hPolar : ∀ q ∈ U, seedMasterPolarAt E a H n R₀ q) :
    ∀ p ∈ U,
      let M := seedHighPolarM E a p
      let B := seedHighPolarB E a p
      let G₁ := (seedHighPolarD₁ E p * B - seedHighPolarS E a p)ᵀ
      angularSliceDeriv n p = M *ᵥ R₀ p + monopoleD E p • (Bᵀ *ᵥ radialSliceDeriv H p) -
        seedHighPolarC₁ E a p *ᵥ H p - G₁ *ᵥ n p := by
  intro p hp _Mₚ B G₁
  let M := seedHighPolarM E a
  let Mu := angularSliceDeriv M p
  let B₁ := seedHighPolarB₁ E a p
  let S := seedHighPolarS E a p
  let D := monopoleD E p
  let C := seedHighPolarC₁ E a p
  let t := seedMasterOrbit E a n
  let T := seedMasterTransform E a H n
  let W := seedMasterRemainder E a H n R₀ p
  let P := seedMasterP E a p
  let Y := radialSliceDeriv T p
  have hM : IsUnit (M p).det := hDet p hp
  have hp' : p ∈ E.U ×ˢ E.S := ⟨(hPatch hp).1,(hPatch hp).2.1⟩
  have hNear : ∀ᶠ q in 𝓝 p, q ∈ U := hU.mem_nhds hp
  have hPath : Tendsto (fun u : ℝ => (u,p.2)) (𝓝 p.1) (𝓝 p) :=
    continuousAt_id.prodMk continuousAt_const
  have hnNear : n =ᶠ[𝓝 p] fun q => M q *ᵥ t q :=
    hNear.mono fun q hq => seedMaster_orbit_value E a n q (hDet q hq)
  have hnVal : n p = M p *ᵥ t p := seedMaster_orbit_value E a n p hM
  have ht : ContDiffAt ℝ 2 t p := (hPolar p hp).1
  have hMu := seedMaster_orbitSliceU ((E.seedMaster_momentumColumns_contDiffAt a hp' 1).1.differentiableAt_one)
  have htu := seedMaster_orbitSliceU (ht.differentiableAt two_ne_zero)
  have hnU : angularSliceDeriv n p = Mu *ᵥ t p + M p *ᵥ angularSliceDeriv t p :=
    ((polarHasDerivAt_mulVec hMu htu).congr_of_eventuallyEq (hnNear.comp_tendsto hPath)).deriv
  obtain ⟨hHr,_,hDefect⟩ := E.seedMaster_backPolarOrbit hχ hz ha hU hPatch hDet H n R₀ hH hn hPolar p hp
  change radialSliceDeriv H p = seedMasterO E a p *ᵥ Y + B₁ *ᵥ t p at hHr
  have hDef : M p *ᵥ W = C *ᵥ (H p - B *ᵥ t p) := sub_eq_zero.mp hDefect
  have hMP := (E.seedMaster_O_data a p hM).2.1
  rw [two_nsmul] at hMP
  change M p * P = Bᵀ * seedMasterO E a p + Bᵀ * seedMasterO E a p at hMP
  have hFlux : (D/2) • (M p *ᵥ (P *ᵥ Y)) =
      D • (Bᵀ *ᵥ radialSliceDeriv H p) - D • ((Bᵀ * B₁) *ᵥ t p) := by
    rw [mulVec_mulVec,hMP,add_mulVec,seedMaster_backFlux_half,hHr,mulVec_add,smul_add]
    simp only [← mulVec_mulVec,add_sub_cancel_right]
  have hRead : M p *ᵥ angularSliceDeriv t p =
      M p *ᵥ R₀ p + (D/2) • (M p *ᵥ (P *ᵥ Y)) - C *ᵥ H p + (C * B - M p * S) *ᵥ t p := by
    calc
      _ = M p *ᵥ R₀ p - M p *ᵥ (S *ᵥ t p) + (D/2) • (M p *ᵥ (P *ᵥ Y)) - M p *ᵥ W := by
        dsimp only [W,seedMasterRemainder]
        simp only [mulVec_add,mulVec_sub,mulVec_smul]
        abel
      _ = _ := by rw [hDef]; simp only [sub_mulVec,mulVec_sub,mulVec_mulVec]; abel
  have hCoefficient : C * B + Mu - M p * S - D • (Bᵀ * B₁) = -(G₁ * M p) :=
    seedMaster_backFlux_coefficient E hχ hz hp' (hPatch hp).2.2 a
  change angularSliceDeriv n p = M p *ᵥ R₀ p + D • (Bᵀ *ᵥ radialSliceDeriv H p) - C *ᵥ H p - G₁ *ᵥ n p
  calc
    _ = M p *ᵥ R₀ p + D • (Bᵀ *ᵥ radialSliceDeriv H p) - C *ᵥ H p +
        (C * B + Mu - M p * S - D • (Bᵀ * B₁)) *ᵥ t p := by
      rw [hnU,hRead,hFlux]
      simp only [add_mulVec,sub_mulVec,smul_mulVec]
      abel
    _ = _ := by rw [hCoefficient,neg_mulVec,← mulVec_mulVec,← hnVal]; exact (sub_eq_add_neg _ _).symm

end QG.Scalar.Laboratory
