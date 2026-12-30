import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterPolarJets

/-! The exact radial derivative of the signed connection coefficient. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private seedHighPolarM seedHighPolarB seedHighPolarB₁ seedHighPolarJ
  from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private seedHighPolarK seedHighPolarE
  from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarReducedGauge

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

open private radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedMaster_orbitSliceR seedMaster_orbit_invertible_near
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOrbitJetsRadial

/-- The differentiated zero-order reconstruction yields the radial connection identity. -/
theorem SeedDiamondRawInputs.seedMaster_connectionRadial
    (E : SeedDiamondRawInputs e z τ b) {χ : Test} {θ : Param}
    (hχ : Completion χ) (hz : Seed c χ θ z) {p : QuotientPoint}
    (hp : p ∈ E.U ×ˢ E.S) (hr : 0 < p.2) {a : ℝ} (ha : 2 ≤ a)
    (hM : IsUnit (seedHighPolarM E a p).det) :
    let W := fun q => seedHighPolarB E a q * ((seedHighPolarM E a q)⁻¹ * seedHighPolarC₁ E a q)
    let Y := (2 : ℝ) • (seedHighPolarB E a p * seedHighPolarE E a p) - seedHighPolarK E a p
    HasDerivAt (fun s => (2:ℝ) • W (p.1,s)) (Y + seedMasterPolarPotential E a p) p.2 := by
  intro W Y
  let M := seedHighPolarM E a
  let B := seedHighPolarB E a
  let C := seedHighPolarC₁ E a
  let X := fun q => (M q)⁻¹ * C q
  let Xr := radialSliceDeriv X p
  let J := seedHighPolarJ E p
  let B₁ := seedHighPolarB₁ E a p
  let K := seedHighPolarK E a p
  let E₁ := seedHighPolarE E a p
  let P := seedMasterP E a p
  let O := seedMasterO E a p
  let Mr := (2 : ℝ) • ((B p)ᵀ * B₁) - Jᵀ * M p - M p * J
  let Cr := M p * E₁ - (B p)ᵀ * K - Jᵀ * C p
  obtain ⟨hMc,hBc⟩ := E.seedMaster_momentumColumns_contDiffAt a hp 1
  have hInv := (E.seedMaster_inverse_contDiffAt a hp hM 1).1
  have hMder : HasDerivAt (fun s => M (p.1,s)) Mr p.2 :=
    E.highPolar_momentum_derivative hχ hz hp hr ha
  have hCder : HasDerivAt (fun s => C (p.1,s)) Cr p.2 :=
    E.highPolar_C₁_derivative hχ hz hp hr ha
  have hInvDer := seedMaster_orbitSliceR (f := fun q => (M q)⁻¹) hInv.differentiableAt_one
  have hXdiff : DifferentiableAt ℝ (fun s => X (p.1,s)) p.2 :=
    (hInvDer.fun_mul hCder).differentiableAt
  have hXder : HasDerivAt (fun s => X (p.1,s)) Xr p.2 := hXdiff.hasDerivAt
  have hPath : Tendsto (fun s : ℝ => (p.1,s)) (𝓝 p.2) (𝓝 p) :=
    continuousAt_const.prodMk continuousAt_id
  have hX (q : QuotientPoint) (hq : IsUnit (M q).det) : M q * X q = C q := by
    dsimp only [X]
    rw [← mul_assoc, mul_nonsing_inv _ hq, one_mul]
  have hXNear : (fun q => M q * X q) =ᶠ[𝓝 p] C :=
    (seedMaster_orbit_invertible_near hMc.continuousAt hM).mono hX
  have hXrow : Mr * X p + M p * Xr = Cr :=
    ((hMder.fun_mul hXder).congr_of_eventuallyEq
      (hXNear.comp_tendsto hPath).symm).unique hCder
  have hMr : Mr + M p * J = (B p)ᵀ * B₁ + (B p)ᵀ * B₁ - Jᵀ * M p := by
    dsimp only [Mr]
    rw [two_smul, sub_add_cancel]
  have hCr : Cr + Jᵀ * C p = M p * E₁ - (B p)ᵀ * K := sub_add_cancel _ _
  let Xr' := Xr - J * X p
  let R := K + B₁ * X p + B₁ * X p
  have hRow : M p * Xr' + (B p)ᵀ * R = M p * E₁ :=
    facePolar_reconstruct_radial_zero (hX p hM) hXrow hMr hCr
  have hLeft : Pᵀ * M p = -(B p + B p) := by
    have h := congrArg (fun H : Block2 => Hᵀ) (E.seedMaster_O_data a p hM).1
    simpa only [two_nsmul, transpose_mul, transpose_transpose, transpose_add, transpose_neg] using h
  have hO : Oᵀ = 1 + Pᵀ * (B p)ᵀ := by
    rw [show O = 1 + B p * P from rfl, transpose_add, transpose_mul, transpose_one]
  have hFit : (2 : ℝ) • (B p * Xr') =
      (2 : ℝ) • (B p * E₁) + Pᵀ * (B p)ᵀ * R := by
    have h := congrArg (fun H : Block2 => Pᵀ * H) hRow
    change Pᵀ * (M p * Xr' + (B p)ᵀ * R) = Pᵀ * (M p * E₁) at h
    simp only [mul_add, ← mul_assoc, hLeft, neg_mul, add_mul] at h
    rw [two_smul, two_smul]
    calc
      _ = Pᵀ * (B p)ᵀ * R - (-(B p * Xr' + B p * Xr') + Pᵀ * (B p)ᵀ * R) := by abel
      _ = Pᵀ * (B p)ᵀ * R + (B p * E₁ + B p * E₁) := by rw [h, sub_neg_eq_add]
      _ = _ := by abel
  have hBder : HasDerivAt (fun s => B (p.1,s)) (B₁ - B p * J) p.2 :=
    (seedMaster_orbitSliceR (f := B) hBc.differentiableAt_one).congr_deriv
      (add_sub_cancel_right (radialSliceDeriv B p) (B p * J)).symm
  refine ((hBder.fun_mul hXder).const_smul (2:ℝ)).congr_deriv ?_
  change (2 : ℝ) • ((B₁ - B p * J) * X p + B p * Xr) =
    (2 : ℝ) • (B p * E₁) - K + Oᵀ * (K + (2 : ℝ) • (B₁ * X p))
  calc
    _ = (2 : ℝ) • (B₁ * X p) + (2 : ℝ) • (B p * Xr') := by
      simp only [Xr', sub_mul, mul_sub, mul_assoc, smul_add, smul_sub]
      abel
    _ = _ := by
      rw [hFit, hO]
      simp only [R, two_smul, add_mul, mul_add, one_mul]
      abel

end QG.Scalar.Laboratory
