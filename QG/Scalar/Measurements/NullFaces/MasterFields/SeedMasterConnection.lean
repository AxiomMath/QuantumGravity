import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterPolarJets
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterDet

/-! The signed polar connection is skew and vanishes at dipole degree. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleD monopoleG from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedHighPolarM seedHighPolarX seedHighPolarY seedHighPolarW
  from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private polarColumns polarEntries from QG.Scalar.Measurements.NullFaces.Charts.SeedPolarMomentumDerivative
open private polarTranspose_hasDerivAt from QG.Scalar.Measurements.NullFaces.Charts.FacePolarMasterRadialRead
open private seedMaster_polar_det from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterDet
open private seedMaster_orbitSliceU seedMaster_orbitSliceR seedMaster_orbit_invertible_near
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOrbitJetsRadial

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

private theorem seedMaster_orthogonal_slice {O : ℝ → Block2} {O' : Block2} {s : ℝ}
    (hO : HasDerivAt O O' s)
    (hOrthogonal : (fun t => (O t)ᵀ * O t) =ᶠ[𝓝 s] fun _ => (1 : Block2)) :
    O'ᵀ * O s = -((O s)ᵀ * O') := by
  have hProd := (polarTranspose_hasDerivAt hO).mul hO
  have hConst := (hasDerivAt_const s (1 : Block2)).congr_of_eventuallyEq hOrthogonal
  exact add_eq_zero_iff_eq_neg.mp (hProd.unique hConst)

/-- Orthogonality of the literal principal matrix makes its connection skew. -/
theorem SeedDiamondRawInputs.seedMaster_connection_skew
    (E : SeedDiamondRawInputs e z τ b) (a : ℝ) {p : QuotientPoint}
    (hp : p ∈ E.U ×ˢ E.S) (hM : IsUnit (seedHighPolarM E a p).det) :
    (seedMasterPolarConnection E a p)ᵀ = -seedMasterPolarConnection E a p := by
  let O := seedMasterO E a
  have hO : DifferentiableAt ℝ O p :=
    (E.seedMaster_inverse_contDiffAt a hp hM 1).2.2.differentiableAt_one
  have hNear := seedMaster_orbit_invertible_near
    (E.seedMaster_momentumColumns_contDiffAt a hp 0).1.continuousAt hM
  have hEq : (fun q => (O q)ᵀ * O q) =ᶠ[𝓝 p] fun _ => (1 : Block2) :=
    hNear.mono fun q hq => (E.seedMaster_O_data a q hq).2.2
  have hPathU : Tendsto (fun u : ℝ => (u,p.2)) (𝓝 p.1) (𝓝 p) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto
  have hPathR : Tendsto (fun r : ℝ => (p.1,r)) (𝓝 p.2) (𝓝 p) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  have hU := seedMaster_orthogonal_slice (seedMaster_orbitSliceU hO) (hEq.comp_tendsto hPathU)
  have hR := seedMaster_orthogonal_slice (seedMaster_orbitSliceR hO) (hEq.comp_tendsto hPathR)
  change (angularSliceDeriv O p)ᵀ * O p = -((O p)ᵀ * angularSliceDeriv O p) at hU
  change (radialSliceDeriv O p)ᵀ * O p = -((O p)ᵀ * radialSliceDeriv O p) at hR
  change ((O p)ᵀ * (angularSliceDeriv O p - (monopoleD E p/2) • radialSliceDeriv O p))ᵀ =
    -((O p)ᵀ * (angularSliceDeriv O p - (monopoleD E p/2) • radialSliceDeriv O p))
  simp only [transpose_mul,transpose_sub,transpose_smul,transpose_transpose,
    mul_sub,mul_smul_comm,hU,hR,smul_neg]
  abel

/-- The exact rotation in terms of the antisymmetric part of the
momentum matrix and the product of the diagonal gauge entries. -/
theorem SeedDiamondRawInputs.seedMaster_O_formula (E : SeedDiamondRawInputs e z τ b)
    (a : ℝ) (p : QuotientPoint) (hM : IsUnit (seedHighPolarM E a p).det) :
    let s := seedHighPolarX E a p * monopoleG E p
    let d := seedHighPolarW E a p - seedHighPolarY E a p * monopoleG E p
    seedMasterO E a p = (s^2 + d^2)⁻¹ • !![d^2-s^2,-2*s*d;2*s*d,d^2-s^2] := by
  intro s d
  let X := seedHighPolarX E a p
  let Y := seedHighPolarY E a p
  let g := monopoleG E p
  let W := seedHighPolarW E a p
  have hDet : (polarEntries X Y g W).det = s^2 + d^2 := by
    rw [seedMaster_polar_det]
    change X^2 * g^2 + (W-Y*g)^2 = (X*g)^2 + (W-Y*g)^2
    rw [mul_pow]
  have hNon : s^2 + d^2 ≠ 0 := hDet ▸ (isUnit_iff_ne_zero.mp hM)
  change facePolarO (polarEntries X Y g W) (polarColumns X Y g) = _
  rw [facePolarO,facePolarP,two_nsmul,Matrix.inv_def,det_transpose,hDet,Ring.inverse_eq_inv,
    Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp only [polarEntries,polarColumns,Matrix.add_apply,Matrix.neg_apply,Matrix.mul_apply,
      Matrix.smul_apply,Matrix.transpose_apply,Matrix.one_apply,Fin.sum_univ_two,Matrix.of_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one,smul_eq_mul]
    norm_num
    field_simp [hNon]
    dsimp only [s,d,X,Y,g,W]
    ring

private theorem seedMaster_dipole_principal (E : SeedDiamondRawInputs e z τ b)
    {p : QuotientPoint} (hM : IsUnit (seedHighPolarM E 2 p).det) :
    seedMasterO E 2 p = 1 := by
  let d := seedHighPolarW E 2 p - seedHighPolarY E 2 p * monopoleG E p
  have hX : seedHighPolarX E 2 p = 0 := by simp [seedHighPolarX,polarA]
  have hNon : d^2 ≠ 0 := by
    have h := isUnit_iff_ne_zero.mp hM
    rw [seedHighPolarM,seedMaster_polar_det,hX] at h
    simpa [d] using h
  have h : seedMasterO E 2 p = (d^2)⁻¹ • (!![d^2,0;0,d^2] : Block2) := by
    simpa only [hX,zero_mul,mul_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_add,sub_zero]
      using E.seedMaster_O_formula 2 p hM
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [smul_eq_mul,hNon]

/-- At dipole degree the literal principal matrix is locally constant
and its connection is zero wherever the momentum matrix is invertible. -/
theorem SeedDiamondRawInputs.seedMaster_dipoleConnection
    (E : SeedDiamondRawInputs e z τ b) {p : QuotientPoint}
    (hp : p ∈ E.U ×ˢ E.S) (hM : IsUnit (seedHighPolarM E 2 p).det) :
    seedMasterO E 2 p = 1 ∧ seedMasterPolarConnection E 2 p = 0 := by
  let O := seedMasterO E 2
  have hNear := seedMaster_orbit_invertible_near
    (E.seedMaster_momentumColumns_contDiffAt 2 hp 0).1.continuousAt hM
  have hEq : O =ᶠ[𝓝 p] fun _ => (1 : Block2) :=
    hNear.mono fun _ hq => seedMaster_dipole_principal E hq
  have hPathU : Tendsto (fun u : ℝ => (u,p.2)) (𝓝 p.1) (𝓝 p) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto
  have hPathR : Tendsto (fun r : ℝ => (p.1,r)) (𝓝 p.2) (𝓝 p) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  have hU := hEq.comp_tendsto hPathU
  have hR := hEq.comp_tendsto hPathR
  have hDu : angularSliceDeriv O p = 0 :=
    ((hasDerivAt_const p.1 (1 : Block2)).congr_of_eventuallyEq hU).deriv
  have hDr : radialSliceDeriv O p = 0 :=
    ((hasDerivAt_const p.2 (1 : Block2)).congr_of_eventuallyEq hR).deriv
  refine ⟨seedMaster_dipole_principal E hM,?_⟩
  change (O p)ᵀ * (angularSliceDeriv O p - (monopoleD E p/2) • radialSliceDeriv O p) = 0
  simp [hDu,hDr]

end QG.Scalar.Laboratory
