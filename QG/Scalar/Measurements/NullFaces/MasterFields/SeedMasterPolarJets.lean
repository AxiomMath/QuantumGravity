import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOrbitJets
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterCoefficientsReconstruction

/-! The connection and potential of the signed master system and the derivative of W₀. -/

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
open private seedMaster_orbitSliceR from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOrbitJetsRadial
open private polarHasDerivAt_mulVec from QG.Scalar.Measurements.NullFaces.Charts.FacePolarRadialRead

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The skew connection in the original real field coordinates. -/
def seedMasterPolarConnection (E : SeedDiamondRawInputs e z τ b) (a : ℝ)
    (p : QuotientPoint) : Block2 :=
  let O := seedMasterO E a
  (O p)ᵀ * (angularSliceDeriv O p - (monopoleD E p/2) • radialSliceDeriv O p)

/-- The potential before removal of the centrifugal term. -/
def seedMasterPolarPotential (E : SeedDiamondRawInputs e z τ b) (a : ℝ)
    (p : QuotientPoint) : Block2 :=
  let X := (seedHighPolarM E a p)⁻¹ * seedHighPolarC₁ E a p
  (seedMasterO E a p)ᵀ * (seedHighPolarK E a p + (2 : ℝ) • (seedHighPolarB₁ E a p * X))

/-- `sp:III:char-actualpolar` and `sp:III:char-backpolar` for the orbit and invariant field
of the original shape and moment pair. -/
def seedMasterPolarAt (E : SeedDiamondRawInputs e z τ b) (a : ℝ)
    (H n R₀ : QuotientPoint → Duo) (p : QuotientPoint) : Prop :=
  let t := seedMasterOrbit E a n
  let T := seedMasterTransform E a H n
  let D := monopoleD E
  let Y := radialSliceDeriv T
  let P := seedMasterP E a p
  let A := seedMasterPolarConnection E a p
  let Z := seedMasterPolarPotential E a p
  let X := (seedHighPolarM E a p)⁻¹ * seedHighPolarC₁ E a p
  ContDiffAt ℝ 2 t p ∧ ContDiffAt ℝ 2 T p ∧
  radialSliceDeriv t p = seedHighPolarJ E p *ᵥ t p + P *ᵥ Y p ∧
  R₀ p = angularSliceDeriv t p + seedHighPolarS E a p *ᵥ t p -
    (D p/2) • (P *ᵥ Y p) + X *ᵥ T p ∧
  (2 : ℝ) • (radialSliceDeriv (angularSliceDeriv T) p + A *ᵥ Y p) =
    radialSliceDeriv (fun q => D q • Y q) p + Z *ᵥ T p

private theorem seedMaster_flux_radial {D : QuotientPoint → ℝ} {H : QuotientPoint → Duo}
    {p : QuotientPoint}
    (hD : HasDerivAt (fun r => D (p.1,r)) (radialSliceDeriv D p) p.2)
    (hH : ContDiffAt ℝ 2 H p) :
    radialSliceDeriv (fun q => D q • radialSliceDeriv H q) p =
      radialSliceDeriv D p • radialSliceDeriv H p +
        D p • radialSliceDeriv (radialSliceDeriv H) p :=
  (hD.smul (seedMaster_orbitSliceR
    (radialSliceDeriv_contDiffAt (m := 1) hH).differentiableAt_one)).deriv.trans (add_comm _ _)

private theorem seedMaster_angular_differentiable {t : QuotientPoint → Duo} {p : QuotientPoint}
    (ht : ContDiffAt ℝ 2 t p) : DifferentiableAt ℝ (angularSliceDeriv t) p := by
  have hD : ContDiffAt ℝ 1 (fderiv ℝ t) p := ht.fderiv_right (by norm_num)
  apply ContDiffAt.differentiableAt_one
  apply (hD.clm_apply (contDiffAt_const (c := ((1,0) : QuotientPoint)))).congr_of_eventuallyEq
  exact (ht.eventually (by simp)).mono fun _ hq => angularSliceDeriv_eq
    (hq.differentiableAt two_ne_zero)

private theorem SeedDiamondRawInputs.seedMaster_remainder_radial
    (E : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {p : QuotientPoint} (hp : p ∈ E.U ×ˢ E.S) (hr : 0 < p.2) {a : ℝ}
    (hM : IsUnit (seedHighPolarM E a p).det)
    (H n R₀ : QuotientPoint → Duo)
    (hR : ContDiffAt ℝ 2 R₀ p)
    (ht : ContDiffAt ℝ 2 (seedMasterOrbit E a n) p)
    (hT : ContDiffAt ℝ 2 (seedMasterTransform E a H n) p) :
    let D := monopoleD E
    let S := seedHighPolarS E a
    let P := seedMasterP E a
    let t := seedMasterOrbit E a n
    let T := seedMasterTransform E a H n
    let Y := radialSliceDeriv T
    HasDerivAt (fun r => seedMasterRemainder E a H n R₀ (p.1,r))
      (radialSliceDeriv R₀ p - radialSliceDeriv (angularSliceDeriv t) p -
        (radialSliceDeriv S p *ᵥ t p + S p *ᵥ radialSliceDeriv t p) +
        ((radialSliceDeriv D p/2) • (P p *ᵥ Y p) +
          (D p/2) • (radialSliceDeriv P p *ᵥ Y p + P p *ᵥ radialSliceDeriv Y p))) p.2 := by
  intro D S P t T Y
  have hD : HasDerivAt (fun r => D (p.1,r)) (radialSliceDeriv D p) p.2 :=
    (E.highPolar_coefficient_derivatives hχ hz hp hr).1.differentiableAt.hasDerivAt
  have hS : HasDerivAt (fun r => S (p.1,r)) (radialSliceDeriv S p) p.2 :=
    (E.highPolar_shift_derivative hχ hz hp hr a).differentiableAt.hasDerivAt
  have hP := (E.seedMaster_inverse_contDiffAt a hp hM 1).2.1
  have hSt := polarHasDerivAt_mulVec hS
    (seedMaster_orbitSliceR (f := t) (ht.differentiableAt two_ne_zero))
  have hPY := polarHasDerivAt_mulVec
    (seedMaster_orbitSliceR (f := P) hP.differentiableAt_one)
    (seedMaster_orbitSliceR (f := Y) (radialSliceDeriv_contDiffAt (m := 1) hT).differentiableAt_one)
  have hRr := seedMaster_orbitSliceR (hR.differentiableAt two_ne_zero)
  have htUr := seedMaster_orbitSliceR (seedMaster_angular_differentiable ht)
  exact ((hRr.sub htUr).sub hSt).add (((hD.div_const 2).smul hPY).congr_deriv (add_comm _ _))

end QG.Scalar.Laboratory
