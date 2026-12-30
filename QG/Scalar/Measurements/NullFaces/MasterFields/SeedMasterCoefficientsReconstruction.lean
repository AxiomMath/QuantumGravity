import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterCoefficientsTemporal
import QG.Scalar.Measurements.NullFaces.Charts.FacePolarMasterReconstruction

/-! The first reconstructed radial coefficient on the original signed chart. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleD from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedHighPolarM seedHighPolarB seedHighPolarB₁ seedHighPolarJ
  from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private seedHighPolarD₁ seedHighPolarS from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarConstraintJets
open private seedHighPolarBu from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarMixedGauge
open private polarTranspose_hasDerivAt from QG.Scalar.Measurements.NullFaces.Charts.FacePolarMasterRadialRead

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

private theorem seedMaster_det_continuousAt {M : QuotientPoint → Block2} {p : QuotientPoint}
    (hM : ContinuousAt M p) : ContinuousAt (fun q => (M q).det) p := by
  let L : (Fin 2 → Fin 2 → ℝ) ≃L[ℝ] Block2 := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  have hPi : ContinuousAt (fun q i j => M q i j) p :=
    L.symm.continuous.continuousAt.comp hM
  have hEntry (i j : Fin 2) : ContinuousAt (fun q => M q i j) p :=
    continuousAt_pi.mp (continuousAt_pi.mp hPi i) j
  simp_rw [Matrix.det_fin_two]
  exact ((hEntry 0 0).mul (hEntry 1 1)).sub ((hEntry 0 1).mul (hEntry 1 0))

private theorem seedMaster_differentiate_backSub {M B P O : ℝ → Block2}
    {Mu Bu Pu Ou : Block2} {t : ℝ}
    (hM : HasDerivAt M Mu t) (hB : HasDerivAt B Bu t)
    (hP : HasDerivAt P Pu t) (hO : HasDerivAt O Ou t)
    (hMP : (fun s => M s*P s) =ᶠ[𝓝 t] fun s => (B s)ᵀ*O s+(B s)ᵀ*O s) :
    M t*Pu = Buᵀ*O t+Buᵀ*O t+(B t)ᵀ*Ou+(B t)ᵀ*Ou-Mu*P t := by
  have hLeft := (hM.mul hP).deriv
  have hProd := (polarTranspose_hasDerivAt hB).mul hO
  have hRight := ((hProd.add hProd).congr_of_eventuallyEq hMP).deriv
  change deriv (fun s => M s*P s) t = Mu*P t+M t*Pu at hLeft
  change deriv (fun s => M s*P s) t = (Buᵀ*O t+(B t)ᵀ*Ou)+(Buᵀ*O t+(B t)ᵀ*Ou) at hRight
  rw [hLeft] at hRight
  calc
    _ = (Mu*P t+M t*Pu)-Mu*P t := by abel
    _ = _ := by rw [hRight]; abel

private theorem seedMaster_matrixSliceU {F : QuotientPoint → Block2} {p : QuotientPoint}
    (hF : ContDiffAt ℝ 1 F p) :
    HasDerivAt (fun t => F (t,p.2)) (angularSliceDeriv F p) p.1 := by
  have hPath : DifferentiableAt ℝ (fun t : ℝ => (t,p.2)) p.1 :=
    differentiableAt_id.prodMk (differentiableAt_const p.2)
  have hSlice : DifferentiableAt ℝ (fun t => F (t,p.2)) p.1 :=
    (hF.differentiableAt one_ne_zero).comp p.1 hPath
  exact hSlice.hasDerivAt

private theorem seedMaster_matrixSliceR {F : QuotientPoint → Block2} {p : QuotientPoint}
    (hF : ContDiffAt ℝ 1 F p) :
    HasDerivAt (fun t => F (p.1,t)) (radialSliceDeriv F p) p.2 := by
  have hPath : DifferentiableAt ℝ (fun t : ℝ => (p.1,t)) p.2 :=
    (differentiableAt_const p.1).prodMk differentiableAt_id
  have hSlice : DifferentiableAt ℝ (fun t => F (p.1,t)) p.2 :=
    (hF.differentiableAt one_ne_zero).comp p.2 hPath
  exact hSlice.hasDerivAt

private theorem seedMaster_backSub_derivatives_at {M B P O : QuotientPoint → Block2}
    {p : QuotientPoint} (hMs : ContDiffAt ℝ 1 M p) (hBs : ContDiffAt ℝ 1 B p)
    (hPs : ContDiffAt ℝ 1 P p) (hOs : ContDiffAt ℝ 1 O p)
    (hBack : (fun q => M q*P q) =ᶠ[𝓝 p] fun q => (B q)ᵀ*O q+(B q)ᵀ*O q) :
    let Mu := angularSliceDeriv M p
    let Bu := angularSliceDeriv B p
    let Pu := angularSliceDeriv P p
    let Ou := angularSliceDeriv O p
    let Mr := radialSliceDeriv M p
    let Br := radialSliceDeriv B p
    let Pr := radialSliceDeriv P p
    let Or := radialSliceDeriv O p
    M p*Pu = Buᵀ*O p+Buᵀ*O p+(B p)ᵀ*Ou+(B p)ᵀ*Ou-Mu*P p ∧
    M p*Pr = Brᵀ*O p+Brᵀ*O p+(B p)ᵀ*Or+(B p)ᵀ*Or-Mr*P p := by
  rcases p with ⟨u,r⟩
  intro Mu Bu Pu Ou Mr Br Pr Or
  have hPathU : Tendsto (fun t : ℝ => (t,r)) (𝓝 u) (𝓝 (u,r)) :=
    continuousAt_id.prodMk continuousAt_const
  have hPathR : Tendsto (fun t : ℝ => (u,t)) (𝓝 r) (𝓝 (u,r)) :=
    continuousAt_const.prodMk continuousAt_id
  have hBackU : (fun t => M (t,r)*P (t,r)) =ᶠ[𝓝 u]
      fun t => (B (t,r))ᵀ*O (t,r)+(B (t,r))ᵀ*O (t,r) :=
    hBack.comp_tendsto hPathU
  have hBackR : (fun t => M (u,t)*P (u,t)) =ᶠ[𝓝 r]
      fun t => (B (u,t))ᵀ*O (u,t)+(B (u,t))ᵀ*O (u,t) :=
    hBack.comp_tendsto hPathR
  have hU := seedMaster_differentiate_backSub (M := fun t => M (t,r)) (B := fun t => B (t,r))
    (P := fun t => P (t,r)) (O := fun t => O (t,r)) (t := u) (Mu := Mu) (Bu := Bu) (Pu := Pu) (Ou := Ou)
    (seedMaster_matrixSliceU hMs) (seedMaster_matrixSliceU hBs)
    (seedMaster_matrixSliceU hPs) (seedMaster_matrixSliceU hOs) hBackU
  have hR := seedMaster_differentiate_backSub (M := fun t => M (u,t)) (B := fun t => B (u,t))
    (P := fun t => P (u,t)) (O := fun t => O (u,t)) (t := r) (Mu := Mr) (Bu := Br) (Pu := Pr) (Ou := Or)
    (seedMaster_matrixSliceR hMs) (seedMaster_matrixSliceR hBs)
    (seedMaster_matrixSliceR hPs) (seedMaster_matrixSliceR hOs) hBackR
  exact ⟨hU,hR⟩

/-- Differentiate the pointwise back-substitution identity on both
neighboring slices through a cut with invertible momentum matrix. -/
theorem SeedDiamondRawInputs.seedMaster_backSub_derivatives
    (E : SeedDiamondRawInputs e z τ b) (a : ℝ) {p : QuotientPoint}
    (hp : p ∈ E.U ×ˢ E.S) (hM : IsUnit (seedHighPolarM E a p).det) :
    let M := seedHighPolarM E a
    let B := seedHighPolarB E a
    let P := seedMasterP E a
    let O := seedMasterO E a
    let Mu := angularSliceDeriv M p
    let Bu := angularSliceDeriv B p
    let Pu := angularSliceDeriv P p
    let Ou := angularSliceDeriv O p
    let Mr := radialSliceDeriv M p
    let Br := radialSliceDeriv B p
    let Pr := radialSliceDeriv P p
    let Or := radialSliceDeriv O p
    M p*Pu = Buᵀ*O p+Buᵀ*O p+(B p)ᵀ*Ou+(B p)ᵀ*Ou-Mu*P p ∧
    M p*Pr = Brᵀ*O p+Brᵀ*O p+(B p)ᵀ*Or+(B p)ᵀ*Or-Mr*P p := by
  intro M B P O Mu Bu Pu Ou Mr Br Pr Or
  obtain ⟨hMs,hBs⟩ := E.seedMaster_momentumColumns_contDiffAt a hp 1
  obtain ⟨_,hPs,hOs⟩ := E.seedMaster_inverse_contDiffAt a hp hM 1
  have hDet : ∀ᶠ q in 𝓝 p, (M q).det ≠ 0 :=
    (seedMaster_det_continuousAt hMs.continuousAt).eventually_ne (isUnit_iff_ne_zero.mp hM)
  have hBack : (fun q => M q*P q) =ᶠ[𝓝 p] fun q => (B q)ᵀ*O q+(B q)ᵀ*O q := by
    filter_upwards [hDet] with q hq
    have hEq : M q*P q = (2 : ℕ) • ((B q)ᵀ*O q) :=
      (E.seedMaster_O_data a q (isUnit_iff_ne_zero.mpr hq)).2.1
    rwa [two_nsmul] at hEq
  exact seedMaster_backSub_derivatives_at (M := M) (B := B) (P := P) (O := O) hMs hBs hPs hOs hBack

/-- The first radial coefficient in the reconstructed constraint vanishes
on a positive cut of the signed seed with invertible momentum matrix. -/
theorem SeedDiamondRawInputs.seedMaster_reconstruct_radial_first
    (E : SeedDiamondRawInputs e z τ b) {χ : Test} {θ : Param}
    (hχ : Completion χ) (hz : Seed c χ θ z) {p : QuotientPoint}
    (hp : p ∈ E.U ×ˢ E.S) (hr : 0 < p.2) {a : ℝ} (ha : 2 ≤ a)
    (hM : IsUnit (seedHighPolarM E a p).det) :
    let d := monopoleD E p/2
    let M := seedHighPolarM E a p
    let B := seedHighPolarB E a p
    let J := seedHighPolarJ E p
    let S := seedHighPolarS E a p
    let D₁ := seedHighPolarD₁ E p
    let P := seedMasterP E a p
    let O := seedMasterO E a p
    let Pu := angularSliceDeriv (seedMasterP E a) p
    let Pr := radialSliceDeriv (seedMasterP E a) p
    let Ou := angularSliceDeriv (seedMasterO E a) p
    let Or := radialSliceDeriv (seedMasterO E a) p
    let C₁ := seedHighPolarC₁ E a p
    M*(Pu-d • Pr+S*P+d • (J*P))+Bᵀ*(d • (Or+Or)-(Ou+Ou))+C₁-M*D₁*O = 0 := by
  intro d M B J S D₁ P O Pu Pr Ou Or C₁
  let B₁ := seedHighPolarB₁ E a p
  let Bu := angularSliceDeriv (seedHighPolarB E a) p
  let Br := radialSliceDeriv (seedHighPolarB E a) p
  let Mr := radialSliceDeriv (seedHighPolarM E a) p
  let G₁ := (D₁*B-S)ᵀ
  let C₀ := M*D₁-(Buᵀ+Buᵀ)+d • (B₁ᵀ+B₁ᵀ)
  obtain ⟨hMtP,hMP,_⟩ := E.seedMaster_O_data a p hM
  simp only [two_nsmul] at hMtP hMP
  obtain ⟨hPu,hPr⟩ := E.seedMaster_backSub_derivatives a hp hM
  have hBr : Br = B₁-B*J := by
    change Br = Br+B*J-B*J
    abel
  have hMr : Mr+M*J = Bᵀ*B₁+Bᵀ*B₁-Jᵀ*M := by
    have h := (E.highPolar_momentum_derivative hχ hz hp hr ha).deriv
    change Mr = (2 : ℝ) • (Bᵀ*B₁)-Jᵀ*M-M*J at h
    rw [h,two_smul]
    abel
  have hC₁ : C₁ = C₀-G₁*Bᵀ-G₁*Bᵀ := by
    have hScale : d • (B₁ᵀ+B₁ᵀ) = monopoleD E p • B₁ᵀ := by
      rw [← two_smul ℝ B₁ᵀ,smul_smul]
      dsimp only [d]
      rw [div_mul_cancel₀ _ two_ne_zero]
    change M*D₁-Buᵀ-Buᵀ+monopoleD E p • B₁ᵀ-G₁*Bᵀ-G₁*Bᵀ = _
    dsimp only [C₀]
    rw [hScale]
    abel
  exact facePolar_reconstruct_radial_first (show O = 1+B*P from rfl) hMP hMtP hPu hPr
    hBr hMr (show C₀ = _ from rfl) hC₁ (E.seedMaster_temporal_matrix hχ hz hp hr a)

end QG.Scalar.Laboratory
