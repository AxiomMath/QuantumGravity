import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterPolarAlgebra
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterPolarJets
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterRadialZero

/-! Transport of the polar defect and recovery of the master wave from the two constraints. -/

noncomputable section

open Filter Set Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_contDiffAt
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleD from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedHighPolarM seedHighPolarB seedHighPolarB₁ seedHighPolarJ
  from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private seedHighPolarD₁ seedHighPolarS from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarConstraintJets
open private seedHighPolarK seedHighPolarN seedHighPolarE seedHighPolarF₀
  from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarReducedGauge
open private polarHasDerivAt_mulVec from QG.Scalar.Measurements.NullFaces.Charts.FacePolarRadialRead
open private seedMaster_orbitSliceR from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOrbitJetsRadial
open private seedMaster_wave_cancel seedMaster_remainder_cancel seedMaster_defect_cancel
  seedMaster_wave_orthogonal from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterPolarAlgebra
open private seedMaster_flux_radial SeedDiamondRawInputs.seedMaster_remainder_radial
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterPolarJets

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The actual coefficients give a triangular transport law wherever M
is invertible. A vanishing defect at the point gives both original orbit
equations and the closed master equation there. -/
theorem SeedDiamondRawInputs.seedMaster_polarTransport
    (E : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {a : ℝ} (ha : 2 ≤ a) (H n R₀ : QuotientPoint → Duo)
    (hRows : ∀ q ∈ (E.realize hχ hz).patch, ContDiffAt ℝ 2 H q ∧ ContDiffAt ℝ 2 n q ∧
      ContDiffAt ℝ 2 R₀ q ∧ seedMasterReducedAt E a H n R₀ q)
    {p : QuotientPoint} (hp : p ∈ (E.realize hχ hz).patch)
    (hM : IsUnit (seedHighPolarM E a p).det) :
    let F := seedMasterPolarDefect E a H n R₀
    HasDerivAt (fun s => F (p.1,s)) (-((seedHighPolarJ E p)ᵀ *ᵥ F p)) p.2 ∧
      (F p = 0 → seedMasterPolarAt E a H n R₀ p) := by
  intro F
  let D := monopoleD E
  let t := seedMasterOrbit E a n
  let T := seedMasterTransform E a H n
  let W := seedMasterRemainder E a H n R₀
  let Y := radialSliceDeriv T p
  let Yu := radialSliceDeriv (angularSliceDeriv T) p
  let Yr := radialSliceDeriv (radialSliceDeriv T) p
  let O := seedMasterO E a
  let P := seedMasterP E a
  let B := seedHighPolarB E a
  let B₁ := seedHighPolarB₁ E a
  let K := seedHighPolarK E a
  let S := seedHighPolarS E a
  let M := seedHighPolarM E a
  let J := seedHighPolarJ E
  have hp' : p ∈ E.U ×ˢ E.S := ⟨hp.1,hp.2.1⟩
  have hr : 0 < p.2 := hp.2.2
  obtain ⟨hH,_,hR,hEvol,hConstr,_⟩ := hRows p hp
  obtain ⟨ht,hT,hn,htr,hHr,hHru,hHrr,htur⟩ := E.seedMaster_orbitJets hχ hz ha H n
    (fun q hq => (hRows q hq).1.contDiffWithinAt)
    (fun q hq => (hRows q hq).2.1.contDiffWithinAt)
    (fun q hq => (hRows q hq).2.2.2.2.2) hp hM
  have hD : HasDerivAt (fun r => D (p.1,r)) (radialSliceDeriv D p) p.2 :=
    (E.highPolar_coefficient_derivatives hχ hz hp' hr).1.differentiableAt.hasDerivAt
  have hSplit : H p = T p + B p *ᵥ t p := (sub_add_cancel (H p) (B p *ᵥ t p)).symm
  obtain ⟨hG₁,hG₂⟩ := E.highPolar_reducedGauge hχ hz hp' hr ha
  have hWave :
      O p *ᵥ Yu + O p *ᵥ Yu =
        radialSliceDeriv D p • (O p *ᵥ Y) +
          D p • (radialSliceDeriv O p *ᵥ Y + O p *ᵥ Yr) -
          (angularSliceDeriv O p *ᵥ Y + angularSliceDeriv O p *ᵥ Y) +
          K p *ᵥ T p + B₁ p *ᵥ W p + B₁ p *ᵥ W p := by
    apply seedMaster_wave_cancel (P := P p) (t := t p) (tu := angularSliceDeriv t p)
      (R := R₀ p) hG₁
    rw [seedMaster_flux_radial hD hH,hHru,hHrr,hHr,htr,hSplit,hn] at hEvol
    exact hEvol
  obtain ⟨_,hMP,hO⟩ := E.seedMaster_O_data a p hM
  rw [two_nsmul] at hMP
  refine ⟨?_,fun hF => ?_⟩
  · have hWr := SeedDiamondRawInputs.seedMaster_remainder_radial E hχ hz hp' hr hM H n R₀ hR ht hT
    dsimp only at hWr
    rw [hConstr,htur,htr,hHr,hSplit,hn] at hWr
    have hCancel := seedMaster_remainder_cancel (D := D p) (Dr := radialSliceDeriv D p)
      (P := P p) (Pu := angularSliceDeriv P p) (Pr := radialSliceDeriv P p) (O := O p)
      (t := t p) (tu := angularSliceDeriv t p) (T := T p) (Y := Y) (Yu := Yu) (Yr := Yr)
      (R := R₀ p) hG₂
    have hMr := E.highPolar_momentum_derivative hχ hz hp' hr ha
    have hCr := E.highPolar_C₁_derivative hχ hz hp' hr ha
    have hTr := seedMaster_orbitSliceR (f := T) (hT.differentiableAt two_ne_zero)
    have hFirst := E.seedMaster_reconstruct_radial_first hχ hz hp' hr ha hM
    have hResult := (polarHasDerivAt_mulVec hMr (hWr.congr_deriv hCancel)).sub
      (polarHasDerivAt_mulVec hCr hTr)
    exact hResult.congr_deriv (seedMaster_defect_cancel (E := seedHighPolarE E a p)
      hMP hFirst hWave)
  · obtain ⟨hW,hTWave⟩ := seedMaster_wave_orthogonal hO hM hF hWave
    refine ⟨ht,hT,htr,?_,?_⟩
    · change R₀ p = angularSliceDeriv t p + S p *ᵥ t p - (D p/2) • (P p *ᵥ Y) +
        ((M p)⁻¹ * seedHighPolarC₁ E a p) *ᵥ T p
      rw [← hW]
      change R₀ p = angularSliceDeriv t p + S p *ᵥ t p - (D p/2) • (P p *ᵥ Y) +
        (R₀ p - angularSliceDeriv t p - S p *ᵥ t p + (D p/2) • (P p *ᵥ Y))
      abel
    · rw [seedMaster_flux_radial hD hT]
      exact hTWave

/-- The master and orbit equations on a complete radial interval, with the
two integration constants determined by the single right limit. -/
theorem SeedDiamondRawInputs.seedMaster_polarCut
    (E : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {a : ℝ} (ha : 2 ≤ a) (H n R₀ : QuotientPoint → Duo)
    (hRows : ∀ q ∈ (E.realize hχ hz).patch, ContDiffAt ℝ 2 H q ∧ ContDiffAt ℝ 2 n q ∧
      ContDiffAt ℝ 2 R₀ q ∧ seedMasterReducedAt E a H n R₀ q)
    {u R : ℝ} (hPatch : ∀ r ∈ Ioc 0 R, (u,r) ∈ (E.realize hχ hz).patch)
    (hM : ∀ r ∈ Ioc 0 R, IsUnit (seedHighPolarM E a (u,r)).det)
    (hF : Tendsto (fun r => seedMasterPolarDefect E a H n R₀ (u,r)) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∀ r ∈ Ioc 0 R, seedMasterPolarDefect E a H n R₀ (u,r) = 0 ∧
      seedMasterPolarAt E a H n R₀ (u,r) := by
  have hTr (r : ℝ) (hr : r ∈ Ioc 0 R) :=
    E.seedMaster_polarTransport hχ hz ha H n R₀ hRows (hPatch r hr) (hM r hr)
  have hZ := E.seedMaster_cut_defect_zero (u := u) (R := R)
    (F := fun r => seedMasterPolarDefect E a H n R₀ (u,r)) (fun r hr => (hTr r hr).1) hF
  exact fun r hr => ⟨hZ r hr,(hTr r hr).2 (hZ r hr)⟩

end QG.Scalar.Laboratory
