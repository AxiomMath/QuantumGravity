import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterPolarVariables
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterCoefficientsReconstruction
import QG.Scalar.Measurements.NullFaces.Charts.FacePolarRadialRead

/-! Radial differentiation of the orbit and invariant field of the signed seed. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedHighPolarM seedHighPolarB seedHighPolarB₁ seedHighPolarJ
  from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private polarColumns polarEntries from QG.Scalar.Measurements.NullFaces.Charts.SeedPolarMomentumDerivative
open private polarHasDerivAt_mulVec from QG.Scalar.Measurements.NullFaces.Charts.FacePolarRadialRead
open private seedMaster_det_continuousAt from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterCoefficientsReconstruction

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

private theorem seedMaster_orbitSliceR {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : QuotientPoint → F} {p : QuotientPoint} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun s => f (p.1,s)) (radialSliceDeriv f p) p.2 := by
  have hPath : DifferentiableAt ℝ (fun s : ℝ => (p.1,s)) p.2 :=
    (differentiableAt_const p.1).prodMk differentiableAt_id
  have h := hf.comp p.2 hPath
  exact h.hasDerivAt

private theorem seedMaster_orbitSliceU {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : QuotientPoint → F} {p : QuotientPoint} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun s => f (s,p.2)) (angularSliceDeriv f p) p.1 := by
  have hPath : DifferentiableAt ℝ (fun s : ℝ => (s,p.2)) p.1 :=
    differentiableAt_id.prodMk (differentiableAt_const p.2)
  have h := hf.comp p.1 hPath
  exact h.hasDerivAt

private theorem seedMaster_orbit_mulVec_contDiffAt {A : QuotientPoint → Block2}
    {v : QuotientPoint → Duo} {m : ℕ∞ω} {p : QuotientPoint}
    (hA : ContDiffAt ℝ m A p) (hv : ContDiffAt ℝ m v p) :
    ContDiffAt ℝ m (fun q => A q *ᵥ v q) p := by
  let L : Block2 ≃L[ℝ] (Fin 2 → Fin 2 → ℝ) :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.symm
  have hA' : ContDiffAt ℝ m (fun q i j => A q i j) p := L.contDiff.contDiffAt.comp p hA
  apply contDiffAt_pi.mpr
  intro i
  change ContDiffAt ℝ m (fun q => ∑ j : Fin 2, A q i j*v q j) p
  exact ContDiffAt.sum fun j _ => ((contDiffAt_pi.mp (contDiffAt_pi.mp hA' i) j).mul
    (contDiffAt_pi.mp hv j))

private theorem seedMaster_orbit_value (E : SeedDiamondRawInputs e z τ b) (a : ℝ)
    (n : QuotientPoint → Duo) (p : QuotientPoint) (hM : IsUnit (seedHighPolarM E a p).det) :
    n p = seedHighPolarM E a p *ᵥ seedMasterOrbit E a n p := by
  change n p = seedHighPolarM E a p *ᵥ ((seedHighPolarM E a p)⁻¹ *ᵥ n p)
  rw [mulVec_mulVec,mul_nonsing_inv _ hM,one_mulVec]

private theorem seedMaster_orbit_invertible_near {M : QuotientPoint → Block2} {p : QuotientPoint}
    (hM : ContinuousAt M p) (hDet : IsUnit (M p).det) :
    ∀ᶠ q in 𝓝 p, IsUnit (M q).det :=
  ((seedMaster_det_continuousAt hM).eventually_ne (isUnit_iff_ne_zero.mp hDet)).mono
    fun _ hq => isUnit_iff_ne_zero.mpr hq

private theorem seedMaster_orbit_solve {M B B₁ Br J P O : Block2} {t tr Hr Tr : Duo}
    (hM : IsUnit M.det) (hGram : M+Mᵀ = (2 : ℝ) • (Bᵀ*B))
    (hPt : Mᵀ*P = -((2 : ℝ) • Bᵀ)) (hO : O = 1+B*P)
    (hB₁ : B₁ = Br+B*J)
    (hTr : Tr = Hr-(Br *ᵥ t+B *ᵥ tr))
    (hOrbit : M *ᵥ (tr-J *ᵥ t) = (2 : ℝ) • (Bᵀ *ᵥ (Hr-B₁ *ᵥ t))) :
    tr = J *ᵥ t+P *ᵥ Tr ∧ Hr = O *ᵥ Tr+B₁ *ᵥ t := by
  let y := tr-J *ᵥ t
  let v := P *ᵥ Tr
  have hRead : Hr-B₁ *ᵥ t = Tr+B *ᵥ y := by
    rw [hTr,hB₁]
    simp only [y,add_mulVec,mulVec_sub,mulVec_mulVec]
    abel
  have hMy : (M-(2 : ℝ) • (Bᵀ*B)) *ᵥ y = (2 : ℝ) • (Bᵀ *ᵥ Tr) := by
    rw [sub_mulVec,smul_mulVec,← mulVec_mulVec,show M *ᵥ y = _ from hOrbit,hRead]
    simp only [mulVec_add,smul_add]
    abel
  have hDifference : M-(2 : ℝ) • (Bᵀ*B) = -Mᵀ := by
    rw [← hGram]
    abel
  rw [hDifference,neg_mulVec] at hMy
  have hTrans : Mᵀ *ᵥ y = Mᵀ *ᵥ v := by
    calc
      _ = -((2 : ℝ) • (Bᵀ *ᵥ Tr)) := neg_eq_iff_eq_neg.mp hMy
      _ = _ := by
        dsimp only [v]
        rw [mulVec_mulVec,hPt,neg_mulVec,smul_mulVec]
  have hMt : IsUnit Mᵀ.det := by simpa only [det_transpose] using hM
  have hV := congrArg (fun w : Duo => Mᵀ⁻¹ *ᵥ w) hTrans
  change Mᵀ⁻¹ *ᵥ (Mᵀ *ᵥ y) = Mᵀ⁻¹ *ᵥ (Mᵀ *ᵥ v) at hV
  simp only [mulVec_mulVec,nonsing_inv_mul _ hMt,one_mulVec] at hV
  constructor
  · calc
      _ = J *ᵥ t+y := by dsimp only [y]; abel
      _ = _ := by rw [hV]
  · calc
      _ = (Hr-B₁ *ᵥ t)+B₁ *ᵥ t := by abel
      _ = _ := by
        rw [hRead,hV,hO,add_mulVec,one_mulVec]
        dsimp only [v]
        rw [mulVec_mulVec]

/-- The pointwise radial laws for the literal orbit and invariant fields. -/
private theorem seedMaster_orbit_radial (E : SeedDiamondRawInputs e z τ b)
    {χ : Test} {θ : Param} (hχ : Completion χ) (hz : Seed c χ θ z)
    {a : ℝ} (ha : 2 ≤ a) (H n : QuotientPoint → Duo)
    (hH : ContDiffOn ℝ 2 H (E.realize hχ hz).patch)
    (hn : ContDiffOn ℝ 2 n (E.realize hχ hz).patch)
    (hMom : ∀ q ∈ (E.realize hχ hz).patch,
      radialSliceDeriv n q+(seedHighPolarJ E q)ᵀ *ᵥ n q =
        (2 : ℝ) • ((seedHighPolarB E a q)ᵀ *ᵥ radialSliceDeriv H q))
    {p : QuotientPoint} (hp : p ∈ (E.realize hχ hz).patch)
    (hM : IsUnit (seedHighPolarM E a p).det) :
    let t := seedMasterOrbit E a n
    let T := seedMasterTransform E a H n
    ContDiffAt ℝ 2 t p ∧ ContDiffAt ℝ 2 T p ∧
    n p = seedHighPolarM E a p *ᵥ t p ∧
    radialSliceDeriv t p = seedHighPolarJ E p *ᵥ t p+seedMasterP E a p *ᵥ radialSliceDeriv T p ∧
    radialSliceDeriv H p = seedMasterO E a p *ᵥ radialSliceDeriv T p+seedHighPolarB₁ E a p *ᵥ t p := by
  intro t T
  let M := seedHighPolarM E a
  let B := seedHighPolarB E a
  let J := seedHighPolarJ E p
  let B₁ := seedHighPolarB₁ E a p
  let P := seedMasterP E a p
  let O := seedMasterO E a p
  let Br := radialSliceDeriv B p
  have hp' : p ∈ E.U ×ˢ E.S := ⟨hp.1,hp.2.1⟩
  have hr : 0 < p.2 := hp.2.2
  have hNear : ∀ᶠ q in 𝓝 p, q ∈ (E.realize hχ hz).patch :=
    (E.realize hχ hz).chart.1.mem_nhds hp
  obtain ⟨hMc,hB⟩ := E.seedMaster_momentumColumns_contDiffAt a hp' 2
  obtain ⟨hInv,_,_⟩ := E.seedMaster_inverse_contDiffAt a hp' hM 2
  have ht : ContDiffAt ℝ 2 t p := seedMaster_orbit_mulVec_contDiffAt hInv (hn.contDiffAt hNear)
  have hT : ContDiffAt ℝ 2 T p := (hH.contDiffAt hNear).sub (seedMaster_orbit_mulVec_contDiffAt hB ht)
  have hnVal := seedMaster_orbit_value E a n p hM
  have htR := seedMaster_orbitSliceR (ht.differentiableAt two_ne_zero)
  have hHR := seedMaster_orbitSliceR ((hH.contDiffAt hNear).differentiableAt two_ne_zero)
  have hBR := seedMaster_orbitSliceR (hB.differentiableAt two_ne_zero)
  have hB₁ : B₁ = Br+B p*J := rfl
  have hTr : radialSliceDeriv T p =
      radialSliceDeriv H p-(Br *ᵥ t p+B p *ᵥ radialSliceDeriv t p) :=
    (hHR.sub (polarHasDerivAt_mulVec hBR htR)).deriv
  have hMR := E.highPolar_momentum_derivative hχ hz hp' hr ha
  have hPath : Tendsto (fun r : ℝ => (p.1,r)) (𝓝 p.2) (𝓝 p) :=
    continuousAt_const.prodMk continuousAt_id
  have hnNear : (fun q => n q) =ᶠ[𝓝 p] fun q => M q *ᵥ t q :=
    (seedMaster_orbit_invertible_near hMc.continuousAt hM).mono
      fun q hq => seedMaster_orbit_value E a n q hq
  have hnDerivative : radialSliceDeriv n p =
      ((2 : ℝ) • ((B p)ᵀ*B₁)-Jᵀ*M p-M p*J) *ᵥ t p+M p *ᵥ radialSliceDeriv t p :=
    ((polarHasDerivAt_mulVec hMR htR).congr_of_eventuallyEq (hnNear.comp_tendsto hPath)).deriv
  have hMomP := hMom p hp
  rw [hnDerivative,hnVal] at hMomP
  change _ + Jᵀ *ᵥ (M p *ᵥ t p) = (2 : ℝ) • ((B p)ᵀ *ᵥ radialSliceDeriv H p) at hMomP
  have hOrbit : M p *ᵥ (radialSliceDeriv t p-J *ᵥ t p) =
      (2 : ℝ) • ((B p)ᵀ *ᵥ (radialSliceDeriv H p-B₁ *ᵥ t p)) := by
    simp only [sub_mulVec,smul_mulVec,mulVec_mulVec] at hMomP
    simp only [mulVec_sub,mulVec_mulVec,smul_sub]
    rw [← hMomP]
    abel
  have hGram : M p+(M p)ᵀ = (2 : ℝ) • ((B p)ᵀ*B p) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M,B,seedHighPolarM,seedHighPolarB,polarEntries,polarColumns,
        Matrix.mul_apply,Fin.sum_univ_two]
    all_goals ring
  have hPt : (M p)ᵀ*P = -((2 : ℝ) • (B p)ᵀ) := by
    simpa only [two_nsmul,two_smul] using (E.seedMaster_O_data a p hM).1
  have hO : O = 1+B p*P := rfl
  exact ⟨ht,hT,hnVal,seedMaster_orbit_solve hM hGram hPt hO hB₁ hTr hOrbit⟩

end QG.Scalar.Laboratory
