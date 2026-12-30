import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterDipolePivot
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOrbitJetsRadial

/-! The two radial dipole projections in the original polar orbit variables. -/

noncomputable section

open Matrix Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private monopoleG from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedHighPolarM seedHighPolarB seedHighPolarJ seedHighPolarX seedHighPolarY seedHighPolarW
  from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private polarColumns polarEntries from QG.Scalar.Measurements.NullFaces.Charts.SeedPolarMomentumDerivative
open private seedMaster_dipolePivot_eq from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterDipolePivot
open private seedMaster_orbitSliceR seedMaster_orbit_value
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOrbitJetsRadial

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

private theorem seedMaster_dipolePivot_radial (E : SeedDiamondRawInputs e z τ b)
    {χ : Test} {θ : Param} (hχ : Completion χ) (hz : Seed c χ θ z)
    {p : QuotientPoint} (hp : p ∈ (E.realize hχ hz).patch) :
    let C (q : QuotientPoint) := q.2^2 * radialSliceDeriv E.fields.φ q
    let g := monopoleG E
    let m := E.fields.k p/p.2^2
    HasDerivAt (fun r => C (p.1,r)) (radialSliceDeriv C p) p.2 ∧
      HasDerivAt (fun r => g (p.1,r)) (radialSliceDeriv g p) p.2 ∧
      HasDerivAt (fun r => seedMasterDipolePivot E (p.1,r))
        (C p * radialSliceDeriv g p - radialSliceDeriv C p * g p + m*(C p)^2) p.2 := by
  intro C g m
  have hp' : p ∈ E.U ×ˢ E.S := ⟨hp.1,hp.2.1⟩
  have hr : 0 < p.2 := hp.2.2
  have hOpen := E.open_u.prod E.open_s
  obtain ⟨hφu,hφr⟩ := seedUpper_sliceSmooth hOpen E.fields.smooth.2.2
  have hNear := hOpen.mem_nhds hp'
  have hC := seedMaster_orbitSliceR
    ((differentiableAt_snd.pow 2).mul ((hφr.contDiffAt hNear).differentiableAt (by simp)))
  have hg := seedMaster_orbitSliceR
    (differentiableAt_snd.mul ((hφu.contDiffAt hNear).differentiableAt (by simp)))
  change HasDerivAt (fun r => C (p.1,r)) (radialSliceDeriv C p) p.2 at hC
  change HasDerivAt (fun r => g (p.1,r)) (radialSliceDeriv g p) p.2 at hg
  refine ⟨hC,hg,?_⟩
  simp only [seedMaster_dipolePivot_eq]
  apply (E.lowPolar_derivative hχ hz hp' hr).congr_deriv
  change C p * deriv (fun r => g (p.1,r)) p.2 -
    deriv (fun r => C (p.1,r)) p.2 * g p +
      p.2^2 * E.fields.k p * (radialSliceDeriv E.fields.φ p)^2 = _
  rw [hC.deriv,hg.deriv]
  dsimp only [C,m]
  field_simp [hr.ne']

/-- The original dipole momenta give the two radial projections and
recover the literal invariant field and orbit on every nonzero pivot. -/
theorem SeedDiamondRawInputs.seedMaster_dipoleMoments (E : SeedDiamondRawInputs e z τ b)
    {χ : Test} {θ : Param} (hχ : Completion χ) (hz : Seed c χ θ z)
    (H n R₀ : QuotientPoint → Duo) {p : QuotientPoint} (hp : p ∈ (E.realize hχ hz).patch)
    (hH : ContDiffAt ℝ 2 H p) (hn : ContDiffAt ℝ 2 n p)
    (hRows : seedMasterReducedAt E 2 H n R₀ p) (hX : H p 0 = 0)
    (hc : p.2^2 * radialSliceDeriv E.fields.φ p ≠ 0)
    (hw : seedMasterDipolePivot E p ≠ 0) (hM : IsUnit (seedHighPolarM E 2 p).det) :
    let C (q : QuotientPoint) := q.2^2 * radialSliceDeriv E.fields.φ q
    let g := monopoleG E
    let f (q : QuotientPoint) := -seedMasterDipolePivot E q / C q
    let Z (q : QuotientPoint) := H q 1
    let X (q : QuotientPoint) := Z q - n q 0 / C q
    let Q (q : QuotientPoint) := n q 1 - (f q + g q)*(n q 0 / C q)
    let t := seedMasterOrbit E 2 n
    let T := seedMasterTransform E 2 H n
    HasDerivAt (fun r => n (p.1,r) 0) (2*C p*radialSliceDeriv Z p) p.2 ∧
      HasDerivAt (fun r => Q (p.1,r)) (2*f p*radialSliceDeriv X p) p.2 ∧
      t p 1 = Q p/(f p)^2 ∧ T p = ![0,X p - Q p/f p] ∧
      t p 0 = (Z p - T p 1 - g p*t p 1)/C p := by
  intro C g f Z X Q t T
  let m := E.fields.k p/p.2^2
  have hc' : C p ≠ 0 := hc
  have hf : f p ≠ 0 := div_ne_zero (neg_ne_zero.mpr hw) hc'
  have hX₂ : seedHighPolarX E 2 p = 0 := by simp [seedHighPolarX,polarA]
  have hY₂ : seedHighPolarY E 2 p = C p := by
    dsimp only [seedHighPolarY,C]
    ring
  have hB : seedHighPolarB E 2 p = !![0,0;C p,g p] := by
    rw [seedHighPolarB,hX₂,hY₂,polarColumns]
  have hHd := seedMaster_orbitSliceR (hH.differentiableAt two_ne_zero)
  have hnd := seedMaster_orbitSliceR (hn.differentiableAt two_ne_zero)
  have hZ := seedMaster_orbitSliceR ((contDiffAt_pi.mp hH 1).differentiableAt two_ne_zero)
  have hZeq : radialSliceDeriv H p 1 = radialSliceDeriv Z p :=
    (hasDerivAt_pi.mp hHd 1).unique hZ
  have hMom : radialSliceDeriv n p + (seedHighPolarJ E p)ᵀ *ᵥ n p =
      (2 : ℝ) • ((seedHighPolarB E 2 p)ᵀ *ᵥ radialSliceDeriv H p) := hRows.2.2
  rw [hB] at hMom
  have hN₀ : HasDerivAt (fun r => n (p.1,r) 0) (2*C p*radialSliceDeriv Z p) p.2 := by
    have h := congrFun hMom 0
    simp [seedHighPolarJ,smul_eq_mul,hZeq] at h
    exact (hasDerivAt_pi.mp hnd 0).congr_deriv (by linarith only [h])
  have hN₁ : HasDerivAt (fun r => n (p.1,r) 1)
      (2*g p*radialSliceDeriv Z p - m*n p 0) p.2 := by
    have h := congrFun hMom 1
    simp [seedHighPolarJ,smul_eq_mul,hZeq] at h
    exact (hasDerivAt_pi.mp hnd 1).congr_deriv (by dsimp only [m]; linarith only [h])
  obtain ⟨hC,hg,hwd⟩ := seedMaster_dipolePivot_radial E hχ hz hp
  have hwC : seedMasterDipolePivot E p = -(f p * C p) := by
    have h : f p * C p = -seedMasterDipolePivot E p := div_mul_cancel₀ _ hc'
    linarith only [h]
  have hfg : HasDerivAt (fun r => f (p.1,r) + g (p.1,r))
      ((g p - f p)*radialSliceDeriv C p/C p - m*C p) p.2 := by
    apply ((hwd.neg.div hC hc').add hg).congr_deriv
    change (-(C p * radialSliceDeriv g p - radialSliceDeriv C p * g p + m*(C p)^2)*C p -
      (-seedMasterDipolePivot E p)*radialSliceDeriv C p)/(C p)^2 + radialSliceDeriv g p = _
    rw [hwC]
    field_simp [hc']
    ring
  have hQuot := hN₀.div hC hc'
  have hXderiv : radialSliceDeriv X p = _ := (hZ.sub hQuot).deriv
  have hQ : HasDerivAt (fun r => Q (p.1,r)) (2*f p*radialSliceDeriv X p) p.2 := by
    apply (hN₁.sub (hfg.mul hQuot)).congr_deriv
    rw [hXderiv]
    change 2*g p*radialSliceDeriv Z p - m*n p 0 -
      (((g p-f p)*radialSliceDeriv C p/C p-m*C p)*(n p 0/C p) +
        (f p+g p)*((2*C p*radialSliceDeriv Z p*C p-n p 0*radialSliceDeriv C p)/(C p)^2))
      = 2*f p*(radialSliceDeriv Z p -
        (2*C p*radialSliceDeriv Z p*C p-n p 0*radialSliceDeriv C p)/(C p)^2)
    field_simp [hc']
    ring
  have hW : seedHighPolarW E 2 p = C p*(g p-f p) := by
    change seedHighPolarW E 2 p-C p*g p = -(f p*C p) at hwC
    linear_combination hwC
  have hnValue := seedMaster_orbit_value E 2 n p hM
  rw [seedHighPolarM,hX₂,hY₂,hW] at hnValue
  have hn₀ : n p 0 / C p = C p*t p 0 + (g p-f p)*t p 1 := by
    have h := congrFun hnValue 0
    simp [polarEntries,Matrix.mulVec,dotProduct,Fin.sum_univ_two] at h
    apply (div_eq_iff hc').2
    rw [h]
    ring
  have hn₁ : n p 1 = (C p*(g p+f p))*t p 0 + (g p)^2*t p 1 := by
    have h := congrFun hnValue 1
    simp [polarEntries,Matrix.mulVec,dotProduct,Fin.sum_univ_two] at h
    rw [h]
    ring
  have hQval : Q p = (f p)^2*t p 1 := by
    change n p 1 - (f p+g p)*(n p 0/C p) = _
    rw [hn₁,hn₀]
    ring
  have hTval :
      T p = H p - (!![0,0;C p,g p] : Block2) *ᵥ t p := by
    unfold T seedMasterTransform
    rw [hB]
  have hT₀ : T p 0 = 0 := by
    rw [hTval]
    simp [dotProduct,Fin.sum_univ_two,hX]
  have hT₁ : T p 1 = Z p - (C p*t p 0 + g p*t p 1) := by
    rw [hTval]
    simp [Z,dotProduct,Fin.sum_univ_two]
  refine ⟨hN₀,hQ,(eq_div_iff (pow_ne_zero 2 hf)).2 ?_,?_,(eq_div_iff hc').2 ?_⟩
  · rw [hQval]
    ring
  · ext i
    fin_cases i
    · exact hT₀
    · change T p 1 = X p - Q p/f p
      rw [hT₁,hQval]
      change _ = Z p - n p 0/C p - (f p)^2*t p 1/f p
      rw [hn₀]
      field_simp [hf]
      ring
  · rw [hT₁]
    ring

end QG.Scalar.Laboratory
