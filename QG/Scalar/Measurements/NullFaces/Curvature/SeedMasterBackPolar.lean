import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackPolarOrbit
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterPolarAlgebra

/-! Reverse the polar matrix elimination on an open positive signed patch. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv radialSliceDeriv_contDiffAt radial_angular_comm
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleD from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedHighPolarM seedHighPolarB seedHighPolarB₁ seedHighPolarJ
  from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private seedHighPolarD₁ seedHighPolarS from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarConstraintJets
open private seedHighPolarK seedHighPolarN seedHighPolarE seedHighPolarF₀
  from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarReducedGauge
open private polarHasDerivAt_mulVec from QG.Scalar.Measurements.NullFaces.Charts.FacePolarRadialRead
open private seedMaster_orbitSliceR seedMaster_orbitSliceU seedMaster_orbit_value
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOrbitJetsRadial
open private seedMaster_orbit_connection_contDiffAt from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOrbitJets
open private seedMaster_remainder_cancel seedMaster_defect_cancel
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterPolarAlgebra
open private seedMaster_flux_radial SeedDiamondRawInputs.seedMaster_remainder_radial
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterPolarJets

set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem seedMaster_backPolar_jets (E : SeedDiamondRawInputs e z τ b) (a : ℝ)
    {p : QuotientPoint} (hp : p ∈ E.U ×ˢ E.S) (hr : 0 < p.2)
    (hM : IsUnit (seedHighPolarM E a p).det) {H t T : QuotientPoint → Duo}
    (hH : ContDiffAt ℝ 2 H p) (ht : ContDiffAt ℝ 2 t p) (hT : ContDiffAt ℝ 2 T p)
    (hHrNear : radialSliceDeriv H =ᶠ[𝓝 p] fun q =>
      seedMasterO E a q *ᵥ radialSliceDeriv T q + seedHighPolarB₁ E a q *ᵥ t q)
    (htrNear : radialSliceDeriv t =ᶠ[𝓝 p] fun q =>
      seedHighPolarJ E q *ᵥ t q + seedMasterP E a q *ᵥ radialSliceDeriv T q) :
    let J := seedHighPolarJ E
    let B₁ := seedHighPolarB₁ E a
    let P := seedMasterP E a
    let O := seedMasterO E a
    let Y := radialSliceDeriv T p
    let Yu := radialSliceDeriv (angularSliceDeriv T) p
    let Yr := radialSliceDeriv (radialSliceDeriv T) p
    let tu := angularSliceDeriv t p
    let tr := radialSliceDeriv t p
    radialSliceDeriv (angularSliceDeriv H) p =
      angularSliceDeriv O p *ᵥ Y + O p *ᵥ Yu + angularSliceDeriv B₁ p *ᵥ t p + B₁ p *ᵥ tu ∧
    radialSliceDeriv (radialSliceDeriv H) p =
      radialSliceDeriv O p *ᵥ Y + O p *ᵥ Yr + radialSliceDeriv B₁ p *ᵥ t p + B₁ p *ᵥ tr ∧
    radialSliceDeriv (angularSliceDeriv t) p =
      angularSliceDeriv J p *ᵥ t p + J p *ᵥ tu + angularSliceDeriv P p *ᵥ Y + P p *ᵥ Yu := by
  intro J B₁ P O Y Yu Yr tu tr
  have hPathU : Tendsto (fun u : ℝ => (u,p.2)) (𝓝 p.1) (𝓝 p) :=
    continuousAt_id.prodMk continuousAt_const
  have hPathR : Tendsto (fun r : ℝ => (p.1,r)) (𝓝 p.2) (𝓝 p) :=
    continuousAt_const.prodMk continuousAt_id
  have htD := ht.differentiableAt two_ne_zero
  have hYD := (radialSliceDeriv_contDiffAt (m := 1) hT).differentiableAt_one
  have hYu := seedMaster_orbitSliceU hYD
  have htu := seedMaster_orbitSliceU htD
  obtain ⟨_,hPC,hOC⟩ := E.seedMaster_inverse_contDiffAt a hp hM 1
  obtain ⟨hB₁r,hB₁u⟩ := E.highPolar_B₁_derivatives a hp hr
  have hB₁u' : HasDerivAt (fun u => B₁ (u,p.2)) (angularSliceDeriv B₁ p) p.1 :=
    hB₁u.differentiableAt.hasDerivAt
  have hB₁r' : HasDerivAt (fun r => B₁ (p.1,r)) (radialSliceDeriv B₁ p) p.2 :=
    hB₁r.differentiableAt.hasDerivAt
  refine ⟨?_,?_,?_⟩
  · have hOu := seedMaster_orbitSliceU (hOC.differentiableAt one_ne_zero)
    have h := (((polarHasDerivAt_mulVec hOu hYu).add
      (polarHasDerivAt_mulVec hB₁u' htu)).congr_of_eventuallyEq (hHrNear.comp_tendsto hPathU)).deriv
    change angularSliceDeriv (radialSliceDeriv H) p =
      (angularSliceDeriv O p *ᵥ Y + O p *ᵥ angularSliceDeriv (radialSliceDeriv T) p) +
        (angularSliceDeriv B₁ p *ᵥ t p + B₁ p *ᵥ tu) at h
    rw [← radial_angular_comm hH,← radial_angular_comm hT] at h
    simpa only [add_assoc] using h
  · have hOr := seedMaster_orbitSliceR (hOC.differentiableAt one_ne_zero)
    have hYr := seedMaster_orbitSliceR hYD
    have htr := seedMaster_orbitSliceR htD
    have h := (((polarHasDerivAt_mulVec hOr hYr).add
      (polarHasDerivAt_mulVec hB₁r' htr)).congr_of_eventuallyEq (hHrNear.comp_tendsto hPathR)).deriv
    change radialSliceDeriv (radialSliceDeriv H) p =
      (radialSliceDeriv O p *ᵥ Y + O p *ᵥ Yr) + (radialSliceDeriv B₁ p *ᵥ t p + B₁ p *ᵥ tr) at h
    simpa only [add_assoc] using h
  · have hJu := seedMaster_orbitSliceU ((seedMaster_orbit_connection_contDiffAt E hp hr).differentiableAt_one)
    have hPu := seedMaster_orbitSliceU (hPC.differentiableAt one_ne_zero)
    have h := (((polarHasDerivAt_mulVec hJu htu).add
      (polarHasDerivAt_mulVec hPu hYu)).congr_of_eventuallyEq (htrNear.comp_tendsto hPathU)).deriv
    change angularSliceDeriv (radialSliceDeriv t) p =
      (angularSliceDeriv J p *ᵥ t p + J p *ᵥ tu) +
        (angularSliceDeriv P p *ᵥ Y + P p *ᵥ angularSliceDeriv (radialSliceDeriv T) p) at h
    rw [← radial_angular_comm ht,← radial_angular_comm hT] at h
    simpa only [add_assoc] using h

private theorem seedMaster_backPolar_wave
    {O Ou Or K B₁ X : Block2} {D Dr : ℝ} {T Y Yu Yr W : Duo} (hO : Oᵀ * O = 1)
    (hW : W = X *ᵥ T)
    (hMaster : (2 : ℝ) • (Yu + (Oᵀ * (Ou - (D/2) • Or)) *ᵥ Y) =
      Dr • Y + D • Yr + (Oᵀ * (K + (2 : ℝ) • (B₁ * X))) *ᵥ T) :
    O *ᵥ Yu + O *ᵥ Yu = Dr • (O *ᵥ Y) + D • (Or *ᵥ Y + O *ᵥ Yr) -
      (Ou *ᵥ Y + Ou *ᵥ Y) + K *ᵥ T + B₁ *ᵥ W + B₁ *ᵥ W := by
  have hCancel (A : Block2) (v : Duo) : O *ᵥ ((Oᵀ * A) *ᵥ v) = A *ᵥ v := by
    rw [mulVec_mulVec,← mul_assoc,mul_eq_one_comm.mp hO,one_mul]
  have h := congrArg (fun v : Duo => O *ᵥ v) hMaster
  simp only [mulVec_smul,mulVec_add,hCancel] at h
  calc
    _ = (2 : ℝ) • (O *ᵥ Yu + (Ou - (D/2) • Or) *ᵥ Y) - (2 : ℝ) • ((Ou - (D/2) • Or) *ᵥ Y) := by
      rw [smul_add,add_sub_cancel_right,two_smul]
    _ = _ := by
      rw [h,hW]
      simp only [two_smul,add_mulVec,sub_mulVec,smul_mulVec,← mulVec_mulVec,smul_add]
      rw [show D • (Or *ᵥ Y) = (D/2) • (Or *ᵥ Y) + (D/2) • (Or *ᵥ Y) by rw [← add_smul,add_halves]]
      abel

private theorem seedMaster_backPolar_waveRow
    {B B₁ B₁r B₁u J M S P O Or Ou K N : Block2} {D Dr : ℝ} {t tu T Y Yu Yr R : Duo}
    (hGauge : B₁u+B₁u = Dr • B₁+D • (B₁r+B₁*J)+K*B+N*M+B₁*S+B₁*S) :
    let tr := J *ᵥ t + P *ᵥ Y
    let Hr := O *ᵥ Y + B₁ *ᵥ t
    let Hru := Ou *ᵥ Y + O *ᵥ Yu + B₁u *ᵥ t + B₁ *ᵥ tu
    let Hrr := Or *ᵥ Y + O *ᵥ Yr + B₁r *ᵥ t + B₁ *ᵥ tr
    let W := R - tu - S *ᵥ t + (D/2) • (P *ᵥ Y)
    O *ᵥ Yu + O *ᵥ Yu = Dr • (O *ᵥ Y) + D • (Or *ᵥ Y + O *ᵥ Yr) -
      (Ou *ᵥ Y + Ou *ᵥ Y) + K *ᵥ T + B₁ *ᵥ W + B₁ *ᵥ W →
    (2 : ℝ) • Hru = Dr • Hr + D • Hrr + K *ᵥ (T + B *ᵥ t) +
      N *ᵥ (M *ᵥ t) + (2 : ℝ) • (B₁ *ᵥ R) := by
  intro tr Hr Hru Hrr W hWave
  apply sub_eq_zero.mp
  calc
    _ = (O *ᵥ Yu + O *ᵥ Yu - (Dr • (O *ᵥ Y) + D • (Or *ᵥ Y + O *ᵥ Yr) -
        (Ou *ᵥ Y + Ou *ᵥ Y) + K *ᵥ T + B₁ *ᵥ W + B₁ *ᵥ W)) +
        ((B₁u+B₁u - (Dr • B₁+D • (B₁r+B₁*J)+K*B+N*M+B₁*S+B₁*S)) *ᵥ t) := by
      simp only [W,Hru,Hr,Hrr,tr,two_smul,add_mulVec,sub_mulVec,smul_mulVec,mulVec_add,
        mulVec_sub,mulVec_smul,← mulVec_mulVec,smul_add]
      rw [show D • (B₁ *ᵥ (P *ᵥ Y)) = (D/2) • (B₁ *ᵥ (P *ᵥ Y)) +
        (D/2) • (B₁ *ᵥ (P *ᵥ Y)) by rw [← add_smul,add_halves]]
      abel
    _ = 0 := by rw [hWave,hGauge,sub_self,sub_self,zero_mulVec,add_zero]

/-- On an open positive subpatch with invertible momentum matrix, the
literal polar master and back-substitution equations imply all three
original reduced rows and vanishing polar defect. -/
theorem SeedDiamondRawInputs.seedMaster_backPolar
    (E : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {a : ℝ} (ha : 2 ≤ a) {U : Set QuotientPoint} (hU : IsOpen U)
    (hPatch : U ⊆ (E.realize hχ hz).patch)
    (hDet : ∀ q ∈ U, IsUnit (seedHighPolarM E a q).det)
    (H n R₀ : QuotientPoint → Duo) (hH : ContDiffOn ℝ ∞ H U)
    (hn : ContDiffOn ℝ ∞ n U) (hR : ContDiffOn ℝ ∞ R₀ U)
    (hPolar : ∀ q ∈ U, seedMasterPolarAt E a H n R₀ q) :
    ∀ p ∈ U, seedMasterReducedAt E a H n R₀ p ∧ seedMasterPolarDefect E a H n R₀ p = 0 := by
  have hH₂ : ContDiffOn ℝ 2 H U := hH.of_le (by simp)
  have hn₂ : ContDiffOn ℝ 2 n U := hn.of_le (by simp)
  have hR₂ : ContDiffOn ℝ 2 R₀ U := hR.of_le (by simp)
  have hOrbit := E.seedMaster_backPolarOrbit hχ hz ha hU hPatch hDet H n R₀ hH₂ hn₂ hPolar
  intro p hp
  let t := seedMasterOrbit E a n
  let T := seedMasterTransform E a H n
  let W := seedMasterRemainder E a H n R₀
  let Y := radialSliceDeriv T p
  let Yu := radialSliceDeriv (angularSliceDeriv T) p
  let Yr := radialSliceDeriv (radialSliceDeriv T) p
  let D := monopoleD E
  let Dr := radialSliceDeriv D p
  let M := seedHighPolarM E a
  let B := seedHighPolarB E a
  let B₁ := seedHighPolarB₁ E a
  let J := seedHighPolarJ E
  let K := seedHighPolarK E a
  let N := seedHighPolarN E a
  let D₁ := seedHighPolarD₁ E
  let E₁ := seedHighPolarE E a
  let F₀ := seedHighPolarF₀ E a
  let S := seedHighPolarS E a
  let P := seedMasterP E a
  let O := seedMasterO E a
  let C := seedHighPolarC₁ E a
  let X := (M p)⁻¹ * C p
  have hp' : p ∈ E.U ×ˢ E.S := ⟨(hPatch hp).1,(hPatch hp).2.1⟩
  have hr : 0 < p.2 := (hPatch hp).2.2
  have hM : IsUnit (M p).det := hDet p hp
  have hNear : ∀ᶠ q in 𝓝 p, q ∈ U := hU.mem_nhds hp
  have hHp := hH₂.contDiffAt hNear
  have hRp := hR₂.contDiffAt hNear
  obtain ⟨ht,hT,htr,_,hLiteral⟩ := hPolar p hp
  obtain ⟨hHr,hMom,hDefect⟩ := hOrbit p hp
  have hHrNear : radialSliceDeriv H =ᶠ[𝓝 p] fun q =>
      O q *ᵥ radialSliceDeriv T q + B₁ q *ᵥ t q := hNear.mono fun q hq => (hOrbit q hq).1
  have htrNear : radialSliceDeriv t =ᶠ[𝓝 p] fun q =>
      J q *ᵥ t q + P q *ᵥ radialSliceDeriv T q := hNear.mono fun q hq => (hPolar q hq).2.2.1
  obtain ⟨hHru,hHrr,htur⟩ := seedMaster_backPolar_jets E a hp' hr hM hHp ht hT hHrNear htrNear
  have hSplit : H p = T p + B p *ᵥ t p := (sub_add_cancel (H p) (B p *ᵥ t p)).symm
  have hnVal : n p = M p *ᵥ t p := seedMaster_orbit_value E a n p hM
  have hDef : M p *ᵥ W p - C p *ᵥ T p = 0 := hDefect
  have hW : W p = X *ᵥ T p := by
    rw [show X = (M p)⁻¹ * C p from rfl,← mulVec_mulVec,← sub_eq_zero.mp hDef,
      mulVec_mulVec,nonsing_inv_mul _ hM,one_mulVec]
  obtain ⟨_,hMP,hOrtho⟩ := E.seedMaster_O_data a p hM
  rw [two_nsmul] at hMP
  have hD : HasDerivAt (fun r => D (p.1,r)) Dr p.2 :=
    (E.highPolar_coefficient_derivatives hχ hz hp' hr).1.differentiableAt.hasDerivAt
  rw [seedMaster_flux_radial hD hT] at hLiteral
  have hWave := seedMaster_backPolar_wave (X := X) hOrtho hW hLiteral
  obtain ⟨hG₁,hG₂⟩ := E.highPolar_reducedGauge hχ hz hp' hr ha
  refine ⟨⟨?_,?_,hMom⟩,hDefect⟩
  · change (2 : ℝ) • radialSliceDeriv (angularSliceDeriv H) p =
      radialSliceDeriv (fun q => D q • radialSliceDeriv H q) p +
        K p *ᵥ H p + N p *ᵥ n p + (2 : ℝ) • (B₁ p *ᵥ R₀ p)
    rw [seedMaster_flux_radial hD hHp,hHru,hHrr,hHr,htr,hSplit,hnVal]
    exact seedMaster_backPolar_waveRow (P := P p) (t := t p) (tu := angularSliceDeriv t p)
      (R := R₀ p) hG₁ hWave
  · let Rr := J p *ᵥ R₀ p + D₁ p *ᵥ radialSliceDeriv H p + E₁ p *ᵥ H p + F₀ p *ᵥ n p
    let WJet (v : Duo) := v - radialSliceDeriv (angularSliceDeriv t) p -
      (radialSliceDeriv S p *ᵥ t p + S p *ᵥ radialSliceDeriv t p) +
      ((Dr/2) • (P p *ᵥ Y) + (D p/2) • (radialSliceDeriv P p *ᵥ Y + P p *ᵥ Yr))
    let Mr := (2 : ℝ) • ((B p)ᵀ * B₁ p) - (J p)ᵀ * M p - M p * J p
    let Cr := M p * E₁ p - (B p)ᵀ * K p - (J p)ᵀ * C p
    have hWr : HasDerivAt (fun r => W (p.1,r)) (WJet (radialSliceDeriv R₀ p)) p.2 :=
      SeedDiamondRawInputs.seedMaster_remainder_radial E hχ hz hp' hr hM H n R₀ hRp ht hT
    have hMr : HasDerivAt (fun r => M (p.1,r)) Mr p.2 := E.highPolar_momentum_derivative hχ hz hp' hr ha
    have hCr : HasDerivAt (fun r => C (p.1,r)) Cr p.2 := E.highPolar_C₁_derivative hχ hz hp' hr ha
    have hTr := seedMaster_orbitSliceR (f := T) (hT.differentiableAt two_ne_zero)
    have hFNear : seedMasterPolarDefect E a H n R₀ =ᶠ[𝓝 p] 0 :=
      hNear.mono fun q hq => (hOrbit q hq).2.2
    have hPath : Tendsto (fun r : ℝ => (p.1,r)) (𝓝 p.2) (𝓝 p) :=
      continuousAt_const.prodMk continuousAt_id
    have hActual : Mr *ᵥ W p + M p *ᵥ WJet (radialSliceDeriv R₀ p) -
        (Cr *ᵥ T p + C p *ᵥ Y) = 0 := by
      have h := (polarHasDerivAt_mulVec hMr hWr).sub (polarHasDerivAt_mulVec hCr hTr)
      change HasDerivAt (fun r => seedMasterPolarDefect E a H n R₀ (p.1,r)) _ p.2 at h
      exact (h.congr_of_eventuallyEq (hFNear.comp_tendsto hPath).symm).unique (hasDerivAt_const p.2 0)
    have hWrModel : WJet Rr =
        J p *ᵥ W p + E₁ p *ᵥ T p + D₁ p *ᵥ (O p *ᵥ Y) -
        (angularSliceDeriv P p - (D p/2) • radialSliceDeriv P p + S p * P p + (D p/2) • (J p * P p)) *ᵥ Y +
        (Dr/2) • (P p *ᵥ Y) - P p *ᵥ Yu + (D p/2) • (P p *ᵥ Yr) := by
      dsimp only [WJet,Rr]
      rw [htur,htr,hHr,hSplit,hnVal]
      exact seedMaster_remainder_cancel (D := D p) (Dr := Dr) (P := P p)
        (Pu := angularSliceDeriv P p) (Pr := radialSliceDeriv P p) (O := O p)
        (t := t p) (tu := angularSliceDeriv t p) (T := T p) (Y := Y) (Yu := Yu) (Yr := Yr)
        (R := R₀ p) hG₂
    have hModel : Mr *ᵥ W p + M p *ᵥ WJet Rr - (Cr *ᵥ T p + C p *ᵥ Y) = 0 := by
      rw [hWrModel]
      have hFirst := E.seedMaster_reconstruct_radial_first hχ hz hp' hr ha hM
      have h := seedMaster_defect_cancel (E := E₁ p) hMP hFirst hWave
      change _ = -((J p)ᵀ *ᵥ (M p *ᵥ W p - C p *ᵥ T p)) at h
      rw [hDef,mulVec_zero,neg_zero] at h
      exact h
    have hWJet : WJet (radialSliceDeriv R₀ p) = WJet Rr := by
      apply (mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det (M p)).mpr hM))
      have h := congrArg (fun v : Duo => v + (Cr *ᵥ T p + C p *ᵥ Y) - Mr *ᵥ W p)
        (hActual.trans hModel.symm)
      simpa only [sub_add_cancel,add_sub_cancel_left] using h
    change radialSliceDeriv R₀ p = Rr
    simpa only [WJet,add_left_inj,sub_left_inj] using hWJet

end QG.Scalar.Laboratory
