import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterConnection
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterConnectionProduct
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterConnectionRadial

/-! Formal symmetry of the high polar operator on the original signed patch. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  radialSliceDeriv_contDiffAt from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleD from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private polarColumns from QG.Scalar.Measurements.NullFaces.Charts.SeedPolarMomentumDerivative
open private seedHighPolarM seedHighPolarB seedHighPolarB₁ seedHighPolarJ seedHighPolarY
  from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private seedHighPolarD₁ seedHighPolarS
  from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarConstraintJets
open private seedHighPolarK seedHighPolarE
  from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarReducedGauge
open private seedMaster_orbitSliceU seedMaster_orbitSliceR
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOrbitJetsRadial
open private polarTranspose_hasDerivAt from QG.Scalar.Measurements.NullFaces.Charts.FacePolarMasterRadialRead

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem seedMaster_connectionProduct_at (E : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) {a : ℝ} (ha : 2 < a)
    {p : QuotientPoint} (hp : p ∈ (E.realize hχ hz).patch) :
    let W := seedHighPolarB E a p * ((seedHighPolarM E a p)⁻¹ * seedHighPolarC₁ E a p)
    seedMasterPolarConnection E a p = Wᵀ - W := by
  intro W
  have hp' : p ∈ E.U ×ˢ E.S := ⟨hp.1,hp.2.1⟩
  have hM := isUnit_iff_ne_zero.mpr (E.seedMaster_det_pos hχ hz ha hp).ne'
  let B := seedHighPolarB E a
  let M := seedHighPolarM E a p
  let P := seedMasterP E a
  let O := seedMasterO E a
  let B₁ := seedHighPolarB₁ E a p
  let J := seedHighPolarJ E p
  let D₁ := seedHighPolarD₁ E p
  let S := seedHighPolarS E a p
  let X := M⁻¹ * seedHighPolarC₁ E a p
  have hB : DifferentiableAt ℝ B p :=
    (E.seedMaster_momentumColumns_contDiffAt a hp' 1).2.differentiableAt_one
  have hP : DifferentiableAt ℝ P p :=
    (E.seedMaster_inverse_contDiffAt a hp' hM 1).2.1.differentiableAt_one
  have hOu : angularSliceDeriv O p =
      angularSliceDeriv B p * P p + B p * angularSliceDeriv P p := by
    have h := ((seedMaster_orbitSliceU hB).fun_mul (seedMaster_orbitSliceU hP)).const_add (1 : Block2)
    exact h.deriv
  have hOr : radialSliceDeriv O p =
      radialSliceDeriv B p * P p + B p * radialSliceDeriv P p := by
    have h := ((seedMaster_orbitSliceR hB).fun_mul (seedMaster_orbitSliceR hP)).const_add (1 : Block2)
    exact h.deriv
  have hBr : radialSliceDeriv B p = B₁-B p*J := (add_sub_cancel_right _ _).symm
  have hC : seedHighPolarC₁ E a p = M*D₁-(angularSliceDeriv B p)ᵀ-(angularSliceDeriv B p)ᵀ+
      (monopoleD E p/2) • (B₁ᵀ+B₁ᵀ)-(D₁*B p-S)ᵀ*(B p)ᵀ-(D₁*B p-S)ᵀ*(B p)ᵀ := by
    rw [← two_smul ℝ B₁ᵀ,smul_smul,div_mul_cancel₀ _ two_ne_zero]
    rfl
  have hX : M*X = seedHighPolarC₁ E a p := by
    dsimp only [X]
    rw [← Matrix.mul_assoc,mul_nonsing_inv _ hM,one_mul]
  obtain ⟨hMtP,hMP,hOO⟩ := E.seedMaster_O_data a p hM
  simp only [two_nsmul] at hMtP hMP
  have hBD : (B p*D₁)ᵀ = B p*D₁ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B,D₁,seedHighPolarB,seedHighPolarD₁,polarColumns,Matrix.mul_apply,Fin.sum_univ_two]
  have h := seedMaster_connectionProduct hM (show O p = 1+B p*P p from rfl) hOO hMP hMtP
    hOu hOr hBr hC hX (E.seedMaster_reconstruct_radial_first hχ hz hp' hp.2.2 ha.le hM)
  rw [hBD,sub_self,zero_add] at h
  exact h

private theorem seedMaster_symmetric_remainder (E : SeedDiamondRawInputs e z τ b)
    {a : ℝ} (ha : 2 < a) {p : QuotientPoint} (hr : 0 < p.2) :
    let Y := (2 : ℝ) • (seedHighPolarB E a p * seedHighPolarE E a p) - seedHighPolarK E a p
    Yᵀ = Y := by
  intro Y
  have ha₀ : 0 < a := by linarith
  have hCross : Y 1 0 = Y 0 1 := by
    simp [Y,seedHighPolarB,polarColumns,seedHighPolarY,seedHighPolarE,seedHighPolarK]
    field_simp
    ring
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · exact hCross
  · exact hCross.symm
  · rfl

private theorem seedMaster_angular_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {O : QuotientPoint → F} {p : QuotientPoint} (hO : ContDiffAt ℝ 2 O p) :
    ContDiffAt ℝ 1 (angularSliceDeriv O) p := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ O) p := hO.fderiv_right (by norm_num)
  apply (hd.clm_apply (contDiffAt_const (c := ((1,0) : QuotientPoint)))).congr_of_eventuallyEq
  exact (hO.eventually (by simp)).mono fun _ hq => angularSliceDeriv_eq
    (hq.differentiableAt two_ne_zero)

private theorem seedMaster_connection_differentiable (E : SeedDiamondRawInputs e z τ b)
    {a : ℝ} {p : QuotientPoint} (hp : p ∈ E.U ×ˢ E.S) (hr : 0 < p.2)
    (hM : IsUnit (seedHighPolarM E a p).det) :
    DifferentiableAt ℝ (seedMasterPolarConnection E a) p := by
  let O := seedMasterO E a
  have hO : ContDiffAt ℝ 2 O p := (E.seedMaster_inverse_contDiffAt a hp hM 2).2.2
  have hU := seedMaster_angular_smooth hO
  have hR := radialSliceDeriv_contDiffAt (m := 1) hO
  have hD : ContDiffAt ℝ ∞ (monopoleD E) p :=
    (E.fields.smooth.2.1.contDiffAt ((E.open_u.prod E.open_s).mem_nhds hp)).div
      contDiffAt_snd hr.ne'
  let tr : Block2 ≃L[ℝ] Block2 :=
    (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ).toContinuousLinearEquiv
  have ht : DifferentiableAt ℝ (fun q => (O q)ᵀ) p :=
    tr.differentiableAt.comp p (hO.differentiableAt two_ne_zero)
  exact ht.mul (hU.differentiableAt_one.sub
    (((hD.div_const 2).differentiableAt (by simp)).smul hR.differentiableAt_one))

/-- `sp:III:char-formal` on the signed seed. The first reconstructed coefficient gives A =
Wᵀ − W and the zeroth gives (2W)′ = Z plus a symmetric matrix. -/
theorem SeedDiamondRawInputs.seedMaster_formal (E : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) {a : ℝ} (ha : 2 < a)
    {p : QuotientPoint} (hp : p ∈ (E.realize hχ hz).patch) :
    let A := seedMasterPolarConnection E a
    let Z := seedMasterPolarPotential E a p
    DifferentiableAt ℝ A p ∧ (A p)ᵀ = -A p ∧
      Z - Zᵀ = (-2 : ℝ) • fderiv ℝ A p (0,1) := by
  intro A Z
  have hp' : p ∈ E.U ×ˢ E.S := ⟨hp.1,hp.2.1⟩
  have hM := isUnit_iff_ne_zero.mpr (E.seedMaster_det_pos hχ hz ha hp).ne'
  have hA := seedMaster_connection_differentiable E hp' hp.2.2 hM
  refine ⟨hA,E.seedMaster_connection_skew a hp' hM,?_⟩
  let W := fun q => seedHighPolarB E a q * ((seedHighPolarM E a q)⁻¹ * seedHighPolarC₁ E a q)
  let Y := (2 : ℝ) • (seedHighPolarB E a p * seedHighPolarE E a p) - seedHighPolarK E a p
  have hY : Yᵀ = Y := seedMaster_symmetric_remainder E ha hp.2.2
  have hW : HasDerivAt (fun s => (2:ℝ) • W (p.1,s)) (Y + Z) p.2 :=
    E.seedMaster_connectionRadial hχ hz hp' hp.2.2 ha.le hM
  have hPath : Tendsto (fun s : ℝ => (p.1,s)) (𝓝 p.2) (𝓝 p) :=
    continuousAt_const.prodMk continuousAt_id
  have hEq : (fun s => (-2 : ℝ) • A (p.1,s)) =ᶠ[𝓝 p.2]
      fun s => (2:ℝ) • W (p.1,s) - ((2:ℝ) • W (p.1,s))ᵀ := by
    filter_upwards [hPath.eventually ((E.open_u.prod E.open_s).mem_nhds hp'),
      lt_mem_nhds hp.2.2] with s hs hr
    have eq : A (p.1,s) = (W (p.1,s))ᵀ - W (p.1,s) :=
      seedMaster_connectionProduct_at E hχ hz ha ⟨hs.1,hs.2,hr⟩
    rw [eq,neg_smul,smul_sub,neg_sub,transpose_smul]
  have h := ((hW.fun_sub (polarTranspose_hasDerivAt hW)).congr_of_eventuallyEq hEq).unique
    ((seedMaster_orbitSliceR hA).const_smul (-2:ℝ))
  rw [transpose_add,hY,add_sub_add_left_eq_sub,radialSliceDeriv_eq hA] at h
  exact h

end QG.Scalar.Laboratory
