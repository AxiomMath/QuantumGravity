import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterDipolePotentialDerivative
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterConnection

/-! The degree-one diagonal potential of the original signed master system. -/

noncomputable section

open Matrix Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private monopoleD monopoleG monopoleS from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedHighPolarB seedHighPolarB₁ seedHighPolarM from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private seedHighPolarK from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarReducedGauge
open private seedHighPolarD₁ seedHighPolarS from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarConstraintJets
open private seedHighPolarBu from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarMixedGauge
open private seedMaster_dipolePivot_det from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterDipolePivot
open private seedMaster_orbitSliceR seedMaster_orbitSliceU from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOrbitJetsRadial
open private dipolePotentialC dipolePotentialU₁ dipolePotentialTau dipolePotentialBracket
  dipolePotential_backgroundSmooth dipolePotential_shapes dipolePotential_radialBracket
  dipolePotential_temporalBracket from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterDipolePotentialRows
open private dipolePotential_bracketMixed
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterDipolePotentialDerivative

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem dipolePotential_inversePair (C g w : ℝ) (hw : w ≠ 0) (X Y : Block2) :
    let B : Block2 := !![0,0;C,g]
    let M : Block2 := !![C^2,C*g+w;C*g-w,g^2]
    (X * M⁻¹ * Yᵀ) 1 1 =
      dipolePotentialBracket B X * dipolePotentialBracket B Y / w^2 -
        dipolePotentialBracket X Y / w := by
  intro B M
  have hDet : M.det = w^2 := by simp [M,Matrix.det_fin_two]; ring
  rw [Matrix.inv_def,hDet,Ring.inverse_eq_inv]
  dsimp only [M,B,dipolePotentialBracket]
  simp [Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two,smul_eq_mul]
  field_simp [hw]
  ring

private theorem dipolePotential_original (E : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) {p : QuotientPoint}
    (hp : p ∈ E.U ×ˢ E.S) (hr : 0 < p.2)
    (hM : IsUnit (seedHighPolarM E 2 p).det) :
    let w := seedMasterDipolePivot E
    let wr := radialSliceDeriv w p
    let L := wr/w p
    let β := c.gamma*monopoleG E p*radialSliceDeriv E.fields.φ p/2
    let d₁ := c.gamma*radialSliceDeriv E.fields.φ p/2
    let B := seedHighPolarB E 2 p
    let B₁ := seedHighPolarB₁ E 2 p
    let U₁ := dipolePotentialU₁ E p
    seedMasterPolarPotential E 2 p 1 1 = seedHighPolarK E 2 p 1 1 + 2*B₁ 1 1*d₁ +
      2*monopoleD E p*L^2 + 4*dipolePotentialBracket B₁ U₁/w p -
        4*L*dipolePotentialBracket B U₁/w p - 4*β*L := by
  intro w wr L β d₁ B B₁ U₁
  let M := seedHighPolarM E 2 p
  let D₁ := seedHighPolarD₁ E p
  let C := dipolePotentialC E p
  let g := monopoleG E p
  let D := monopoleD E p
  let Bu := seedHighPolarBu E 2 p
  let S := seedHighPolarS E 2 p
  have hUnit := isUnit_iff_ne_zero.mp hM
  rw [seedMaster_dipolePivot_det] at hUnit
  have hw : w p ≠ 0 := fun h => hUnit (by simp [← show w p = seedMasterDipolePivot E p from rfl, h])
  obtain ⟨hBr,hMr⟩ := dipolePotential_shapes E p
  change B = !![0,0;C,g] at hBr
  change M = !![C^2,C*g+w p;C*g-w p,g^2] at hMr
  have hPair (X Y : Block2) : (X * M⁻¹ * Yᵀ) 1 1 =
      dipolePotentialBracket B X * dipolePotentialBracket B Y / (w p)^2 -
        dipolePotentialBracket X Y / w p := by
    rw [hBr,hMr]
    exact dipolePotential_inversePair C g (w p) hw X Y
  have hBB : (D₁*B)ᵀ * Bᵀ = β • Bᵀ := by
    rw [hBr]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D₁,seedHighPolarD₁,β,g,Matrix.mul_apply,Fin.sum_univ_two,smul_eq_mul]
    all_goals first | (left; ring) | ring
  have hC₁ : seedHighPolarC₁ E 2 p = M*D₁ + D • B₁ᵀ - (U₁ᵀ+U₁ᵀ) - (β • Bᵀ+β • Bᵀ) := by
    change M*D₁-Buᵀ-Buᵀ+D • B₁ᵀ-(D₁*B-S)ᵀ*Bᵀ-(D₁*B-S)ᵀ*Bᵀ = _
    change _ = M*D₁+D • B₁ᵀ-((Bu-B*S)ᵀ+(Bu-B*S)ᵀ)-(β • Bᵀ+β • Bᵀ)
    simp only [transpose_sub,sub_mul,hBB,transpose_mul B S]
    abel
  have hWr : dipolePotentialBracket B B₁ = wr := dipolePotential_radialBracket E hχ hz hp hr
  have hPair₁ : (B₁*M⁻¹*B₁ᵀ) 1 1 = L^2 := by
    rw [hPair,hWr]
    have h₀ : dipolePotentialBracket B₁ B₁ = 0 := by unfold dipolePotentialBracket; ring
    rw [h₀,zero_div,sub_zero]
    change wr*wr/(w p)^2 = (wr/w p)^2
    rw [div_pow,pow_two wr]
  have hPairB : (B₁*M⁻¹*Bᵀ) 1 1 = L := by
    rw [hPair,hWr]
    dsimp only [L,dipolePotentialBracket] at hWr ⊢
    rw [show B 1 0 * B 1 1 - B 1 1 * B 1 0 = 0 by ring,
      show B₁ 1 0 * B 1 1 - B₁ 1 1 * B 1 0 = -wr by rw [← hWr]; ring]
    simp [neg_div]
  have hPairU : (B₁*M⁻¹*U₁ᵀ) 1 1 =
      L*dipolePotentialBracket B U₁/w p - dipolePotentialBracket B₁ U₁/w p := by
    rw [hPair,hWr]
    dsimp only [L]
    field_simp [hw]
  have hB₁D₁ : (B₁*D₁) 1 1 = B₁ 1 1*d₁ := by
    simp [D₁,seedHighPolarD₁,d₁,Matrix.mul_apply,Fin.sum_univ_two]
  unfold seedMasterPolarPotential
  rw [(E.seedMaster_dipoleConnection hp hM).1,transpose_one,one_mul,hC₁]
  change (seedHighPolarK E 2 p + (2 : ℝ) •
    (B₁ * (M⁻¹ * (M*D₁+D • B₁ᵀ-(U₁ᵀ+U₁ᵀ)-(β • Bᵀ+β • Bᵀ))))) 1 1 = _
  have hProd : B₁ * (M⁻¹ * (M*D₁+D • B₁ᵀ-(U₁ᵀ+U₁ᵀ)-(β • Bᵀ+β • Bᵀ))) =
      B₁*D₁ + D • (B₁*M⁻¹*B₁ᵀ) - (B₁*M⁻¹*U₁ᵀ+B₁*M⁻¹*U₁ᵀ) -
        (β • (B₁*M⁻¹*Bᵀ)+β • (B₁*M⁻¹*Bᵀ)) := by
    simp only [mul_add,mul_sub,mul_smul_comm,Matrix.nonsing_inv_mul_cancel_left M D₁ hM,Matrix.mul_assoc]
  rw [hProd]
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,hB₁D₁,hPairB,hPair₁,hPairU]
  ring

/-- III `char-lowpot` for the dipole on the original signed, positive patch. -/
theorem SeedDiamondRawInputs.seedMaster_dipolePotential
    (E : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {p : QuotientPoint} (hp : p ∈ E.U ×ˢ E.S) (hr : 0 < p.2)
    (hM : IsUnit (seedHighPolarM E 2 p).det) :
    let g := monopoleG E
    let F := radialSliceDeriv E.fields.φ
    let φu := angularSliceDeriv E.fields.φ
    let D := monopoleD E
    let w := seedMasterDipolePivot E
    let L (q : QuotientPoint) := radialSliceDeriv w q/w q
    let T (q : QuotientPoint) := c.gamma*g q*F q/2-angularSliceDeriv E.fields.k q/E.fields.k q
    seedMasterPolarPotential E 2 p 1 1 = seedHighPolarK E 2 p 1 1 +
      c.gamma*(radialSliceDeriv (fun q => g q*F q) p+φu p*F p) +
      2*radialSliceDeriv (fun q => D q*L q) p - 4*angularSliceDeriv L p - 4*radialSliceDeriv T p := by
  intro g F φu D w L T
  let Γ := c.gamma*(radialSliceDeriv (fun q => g q*F q) p+φu p*F p)
  let β := c.gamma*g p*F p/2
  let d₁ := c.gamma*F p/2
  let B := seedHighPolarB E 2 p
  let B₁ := seedHighPolarB₁ E 2 p
  let U₁ := dipolePotentialU₁ E p
  let Wr (q : QuotientPoint) := radialSliceDeriv w q
  have hUnit := isUnit_iff_ne_zero.mp hM
  rw [seedMaster_dipolePivot_det] at hUnit
  have hw : w p ≠ 0 := fun h => hUnit (by simp [← show w p = seedMasterDipolePivot E p from rfl,h])
  have hNear := (E.open_u.prod E.open_s).mem_nhds hp
  obtain ⟨_,_,_,hwS,hTS⟩ := dipolePotential_backgroundSmooth E
  have hWrs := (seedUpper_sliceSmooth (E.open_u.prod E.open_s) hwS).2.contDiffAt hNear
  have hwR := seedMaster_orbitSliceR ((hwS.contDiffAt hNear).differentiableAt (by simp))
  have hwU := seedMaster_orbitSliceU ((hwS.contDiffAt hNear).differentiableAt (by simp))
  have hwrR := seedMaster_orbitSliceR (hWrs.differentiableAt (by simp))
  have hwrU := seedMaster_orbitSliceU (hWrs.differentiableAt (by simp))
  have hDR : HasDerivAt (fun r => D (p.1,r)) (radialSliceDeriv D p) p.2 :=
    (E.highPolar_coefficient_derivatives hχ hz hp hr).1.differentiableAt.hasDerivAt
  have hDL : radialSliceDeriv (fun q => D q*L q) p =
      radialSliceDeriv (fun q => D q*Wr q) p / w p - D p * (L p)^2 := by
    have hProd := hDR.mul hwrR
    have hDiv := (hProd.div hwR hw).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r => (mul_div_assoc (D (p.1,r)) (Wr (p.1,r)) (w (p.1,r))).symm)
    have hProdEq : radialSliceDeriv (fun q => D q*Wr q) p =
        radialSliceDeriv D p*Wr p+D p*radialSliceDeriv Wr p := hProd.deriv
    change deriv (fun r => D (p.1,r)*L (p.1,r)) p.2 = _
    rw [hDiv.deriv,hProdEq]
    change ((radialSliceDeriv D p*Wr p+D p*radialSliceDeriv Wr p)*w p - D p * Wr p * Wr p)/(w p)^2 =
      (radialSliceDeriv D p*Wr p+D p*radialSliceDeriv Wr p)/w p-D p*(Wr p/w p)^2
    field_simp [hw]
  have hLu : angularSliceDeriv L p = angularSliceDeriv Wr p/w p - L p*angularSliceDeriv w p/w p := by
    have hUeq : angularSliceDeriv L p = (angularSliceDeriv Wr p*w p-Wr p*angularSliceDeriv w p)/(w p)^2 :=
      (hwrU.div hwU hw).deriv
    rw [hUeq]
    change _ = angularSliceDeriv Wr p/w p - (Wr p/w p)*angularSliceDeriv w p/w p
    field_simp [hw]
  have hTw : radialSliceDeriv (fun q => T q*w q) p =
      radialSliceDeriv T p*w p+T p*Wr p :=
    ((seedMaster_orbitSliceR ((hTS.contDiffAt hNear).differentiableAt (by simp))).mul hwR).deriv
  have hQ := dipolePotential_bracketMixed E hχ hz hp hr
  change dipolePotentialBracket B₁ U₁ = radialSliceDeriv (fun q => D q*Wr q) p / 2 -
    angularSliceDeriv Wr p - radialSliceDeriv (fun q => T q*w q) p +
      β*Wr p + w p*(Γ/4-B₁ 1 1*d₁/2) at hQ
  have hR := dipolePotential_temporalBracket E hχ hz hp hr
  change dipolePotentialBracket B U₁ = D p*Wr p-angularSliceDeriv w p-T p*w p at hR
  have hPot := dipolePotential_original E hχ hz hp hr hM
  change seedMasterPolarPotential E 2 p 1 1 = seedHighPolarK E 2 p 1 1 + 2*B₁ 1 1*d₁ +
    2*D p*(L p)^2 + 4*dipolePotentialBracket B₁ U₁/w p -
      4*L p*dipolePotentialBracket B U₁/w p - 4*β*L p at hPot
  change _ = seedHighPolarK E 2 p 1 1 + Γ +
    2*radialSliceDeriv (fun q => D q*L q) p - 4*angularSliceDeriv L p - 4*radialSliceDeriv T p
  rw [hPot,hQ,hR,hTw,hDL,hLu]
  dsimp only [L]
  field_simp [hw]
  ring

end QG.Scalar.Laboratory
