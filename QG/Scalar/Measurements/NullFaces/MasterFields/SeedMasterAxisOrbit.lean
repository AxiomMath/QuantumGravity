import QG.Scalar.Measurements.NullFaces.Charts.SeedRegisteredDiamond
import QG.Scalar.Measurements.NullFaces.Flux.SeedHighEnergyCoefficients
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterCoefficients

/-! Regular polar orbit factors and the right limit of the original defect. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleD from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedHighPolarM seedHighPolarB from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private highEnergy_inverse_smul from QG.Scalar.Measurements.NullFaces.Flux.SeedHighEnergyCoefficients
open private seedMaster_matrixInverse_contDiffAt from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterCoefficients

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem seedMasterAxis_mulVec_contDiffAt {A : QuotientPoint → Block2}
    {v : QuotientPoint → Duo} {q : QuotientPoint} (hA : ContDiffAt ℝ 1 A q)
    (hv : ContDiffAt ℝ 1 v q) : ContDiffAt ℝ 1 (fun s => A s *ᵥ v s) q := by
  let L : Block2 ≃L[ℝ] (Fin 2 → Fin 2 → ℝ) :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.symm
  have hEntry (i j : Fin 2) : ContDiffAt ℝ 1 (fun s => A s i j) q :=
    contDiffAt_pi.mp (contDiffAt_pi.mp (L.contDiff.contDiffAt.comp q hA) i) j
  apply contDiffAt_pi.mpr
  intro i
  change ContDiffAt ℝ 1 (fun s => ∑ j : Fin 2, A s i j * v s j) q
  exact ContDiffAt.sum fun j _ => (hEntry i j).mul (contDiffAt_pi.mp hv j)

private theorem seedMasterAxis_mulVec_continuousAt {A : QuotientPoint → Block2}
    {v : QuotientPoint → Duo} {q : QuotientPoint} (hA : ContinuousAt A q)
    (hv : ContinuousAt v q) : ContinuousAt (fun s => A s *ᵥ v s) q :=
  (continuous_fst.matrix_mulVec continuous_snd).continuousAt.comp (hA.prodMk hv)

private theorem seedMasterAxis_polarP_smul {r : ℝ} (hr : r ≠ 0) (M B : Block2) :
    facePolarP (r • M) (r • B) = facePolarP M B := by
  simp only [facePolarP,transpose_smul,highEnergy_inverse_smul hr,two_nsmul,← smul_add,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ hr,one_smul]

private theorem seedMasterAxis_polarP_continuousAt {M B : QuotientPoint → Block2}
    {q : QuotientPoint} (hM : ContDiffAt ℝ 2 M q) (hB : ContDiffAt ℝ 2 B q)
    (hDet : IsUnit (M q).det) : ContinuousAt (fun s => facePolarP (M s) (B s)) q := by
  let tr : Block2 ≃L[ℝ] Block2 :=
    (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ).toContinuousLinearEquiv
  have hMt : ContDiffAt ℝ 2 (fun s => (M s)ᵀ) q := tr.contDiff.contDiffAt.comp q hM
  have hBt : ContDiffAt ℝ 2 (fun s => (B s)ᵀ) q := tr.contDiff.contDiffAt.comp q hB
  have hMtDet : IsUnit (M q)ᵀ.det := by simpa using hDet
  have hIt := seedMaster_matrixInverse_contDiffAt hMt hMtDet
  have hP : ContDiffAt ℝ 2 (fun s => facePolarP (M s) (B s)) q := by
    simp only [facePolarP,two_nsmul]
    exact ((hIt.add hIt).mul hBt).neg
  exact hP.continuousAt

/-- The shift and transformed field on the positive seed chart have
`C¹` vertex extensions after dividing by radius squared. -/
theorem SeedDiamondRawInputs.seedMaster_axisOrbitFactors (E : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (a : ℝ)
    (H n H₀ n₀ : QuotientPoint → Duo) (M₀ B₀ : QuotientPoint → Block2)
    (hMatrixVertex : ∀ u ∈ E.U, ContDiffAt ℝ 2 M₀ (u,0) ∧ ContDiffAt ℝ 2 B₀ (u,0) ∧
      IsUnit (M₀ (u,0)).det)
    (hMatrix : ∀ q ∈ (E.realize hχ hz).patch,
      seedHighPolarM E a q = q.2 • M₀ q ∧ seedHighPolarB E a q = q.2 • B₀ q)
    (hOrbitVertex : ∀ u ∈ E.U, ContDiffAt ℝ 1 H₀ (u,0) ∧ ContDiffAt ℝ 1 n₀ (u,0))
    (hOrbit : ∀ q ∈ (E.realize hχ hz).patch, H q = q.2^2 • H₀ q ∧ n q = q.2^3 • n₀ q) :
    let t (q : QuotientPoint) := (seedHighPolarM E a q)⁻¹ *ᵥ n q
    let T (q : QuotientPoint) := H q - seedHighPolarB E a q *ᵥ t q
    ∃ t₀ T₀ : QuotientPoint → Duo,
      (∀ u ∈ E.U, ContDiffAt ℝ 1 t₀ (u,0) ∧ ContDiffAt ℝ 1 T₀ (u,0)) ∧
      ∀ q ∈ (E.realize hχ hz).patch, t q = q.2^2 • t₀ q ∧ T q = q.2^2 • T₀ q := by
  intro t T
  let t₀ (q : QuotientPoint) := (M₀ q)⁻¹ *ᵥ n₀ q
  let T₀ (q : QuotientPoint) := H₀ q - q.2 • (B₀ q *ᵥ t₀ q)
  refine ⟨t₀,T₀,?_,?_⟩
  · intro u hu
    obtain ⟨hM,hB,hDet⟩ := hMatrixVertex u hu
    obtain ⟨hH,hn⟩ := hOrbitVertex u hu
    have ht₀ : ContDiffAt ℝ 1 t₀ (u,0) :=
      seedMasterAxis_mulVec_contDiffAt (seedMaster_matrixInverse_contDiffAt (hM.of_le (by norm_num)) hDet) hn
    exact ⟨ht₀,hH.sub (contDiffAt_snd.smul
      (seedMasterAxis_mulVec_contDiffAt (hB.of_le (by norm_num)) ht₀))⟩
  · intro q hq
    obtain ⟨hM,hB⟩ := hMatrix q hq
    obtain ⟨hH,hn⟩ := hOrbit q hq
    have hr : q.2 ≠ 0 := (show 0 < q.2 from hq.2.2).ne'
    have hScale : q.2^3 * q.2⁻¹ = q.2^2 := by
      rw [pow_succ _ 2,mul_assoc,mul_inv_cancel₀ hr,mul_one]
    have ht : t q = q.2^2 • t₀ q := by
      simp only [t,t₀,hM,hn,highEnergy_inverse_smul hr,Matrix.smul_mulVec,Matrix.mulVec_smul,
        smul_smul,hScale]
    refine ⟨ht,?_⟩
    simp only [T,T₀,hH,hB,ht,Matrix.smul_mulVec,Matrix.mulVec_smul,smul_sub,smul_smul]

private theorem seedMasterAxis_slices_continuousAt {F : QuotientPoint → Duo} {q : QuotientPoint}
    (hF : ContDiffAt ℝ 1 F q) :
    ContinuousAt (angularSliceDeriv F) q ∧ ContinuousAt (radialSliceDeriv F) q := by
  have hD : ContDiffAt ℝ 0 (fderiv ℝ F) q := hF.fderiv_right (by simp)
  constructor
  · apply (hD.clm_apply (contDiffAt_const (c := ((1,0) : QuotientPoint)))).continuousAt.congr
    exact (hF.eventually (by simp)).mono fun _ hs => (angularSliceDeriv_eq hs.differentiableAt_one).symm
  · apply (hD.clm_apply (contDiffAt_const (c := ((0,1) : QuotientPoint)))).continuousAt.congr
    exact (hF.eventually (by simp)).mono fun _ hs => (radialSliceDeriv_eq hs.differentiableAt_one).symm

private theorem seedMasterAxis_slices_congr {F G : QuotientPoint → Duo} {q : QuotientPoint}
    (h : F =ᶠ[𝓝 q] G) :
    angularSliceDeriv F q = angularSliceDeriv G q ∧ radialSliceDeriv F q = radialSliceDeriv G q := by
  refine ⟨?_,?_⟩
  · exact (h.comp_tendsto
      (show Tendsto (fun u : ℝ => (u,q.2)) (𝓝 q.1) (𝓝 q) from
        (continuous_id.prodMk continuous_const).continuousAt)).deriv_eq
  · exact (h.comp_tendsto
      (show Tendsto (fun r : ℝ => (q.1,r)) (𝓝 q.2) (𝓝 q) from
        (continuous_const.prodMk continuous_id).continuousAt)).deriv_eq

/-- The actual positive-radius polar defect has right limit zero on each
leaf under the stated vertex extensions. -/
theorem SeedDiamondRawInputs.seedMaster_polarDefect_tendsto (E : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (a : ℝ)
    (H n R₀ H₀ n₀ Rext : QuotientPoint → Duo) (S C M₀ B₀ S₀ C₀ : QuotientPoint → Block2)
    (d : QuotientPoint → ℝ)
    (hMatrixVertex : ∀ u ∈ E.U, ContDiffAt ℝ 2 M₀ (u,0) ∧ ContDiffAt ℝ 2 B₀ (u,0) ∧
      IsUnit (M₀ (u,0)).det)
    (hMatrix : ∀ q ∈ (E.realize hχ hz).patch,
      seedHighPolarM E a q = q.2 • M₀ q ∧ seedHighPolarB E a q = q.2 • B₀ q)
    (hOrbitVertex : ∀ u ∈ E.U, ContDiffAt ℝ 1 H₀ (u,0) ∧ ContDiffAt ℝ 1 n₀ (u,0))
    (hOrbit : ∀ q ∈ (E.realize hχ hz).patch, H q = q.2^2 • H₀ q ∧ n q = q.2^3 • n₀ q)
    (hExtVertex : ∀ u ∈ E.U, ContinuousAt d (u,0) ∧ ContinuousAt S₀ (u,0) ∧
      ContinuousAt C₀ (u,0) ∧ ContinuousAt Rext (u,0))
    (hExt : ∀ q ∈ (E.realize hχ hz).patch, (E.realize hχ hz).V q = q.2*d q ∧
      q.2^2 • S q = S₀ q ∧ q.2 • C q = C₀ q ∧ R₀ q = Rext q) :
    let M := seedHighPolarM E a
    let B := seedHighPolarB E a
    let t (q : QuotientPoint) := (M q)⁻¹ *ᵥ n q
    let T (q : QuotientPoint) := H q - B q *ᵥ t q
    let F (q : QuotientPoint) := M q *ᵥ
      (R₀ q - angularSliceDeriv t q - S q *ᵥ t q +
        (monopoleD E q / 2) • (facePolarP (M q) (B q) *ᵥ radialSliceDeriv T q)) - C q *ᵥ T q
    ∀ u ∈ E.U, Tendsto (fun r => F (u,r)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro M B t T F u hu
  obtain ⟨t₀,T₀,hFacVertex,hFac⟩ := E.seedMaster_axisOrbitFactors hχ hz a H n H₀ n₀ M₀ B₀
    hMatrixVertex hMatrix hOrbitVertex hOrbit
  let tReg (q : QuotientPoint) := q.2^2 • t₀ q
  let TReg (q : QuotientPoint) := q.2^2 • T₀ q
  let Wreg (q : QuotientPoint) := Rext q - angularSliceDeriv tReg q - S₀ q *ᵥ t₀ q +
    (d q / 2) • (facePolarP (M₀ q) (B₀ q) *ᵥ radialSliceDeriv TReg q)
  let G (q : QuotientPoint) := q.2 • (M₀ q *ᵥ Wreg q - C₀ q *ᵥ T₀ q)
  obtain ⟨hM₀,hB₀,hDet₀⟩ := hMatrixVertex u hu
  obtain ⟨ht₀,hT₀⟩ := hFacVertex u hu
  obtain ⟨hd,hS₀,hC₀,hRext⟩ := hExtVertex u hu
  have htReg : ContDiffAt ℝ 1 tReg (u,0) := (contDiffAt_snd.pow 2).smul ht₀
  have hTReg : ContDiffAt ℝ 1 TReg (u,0) := (contDiffAt_snd.pow 2).smul hT₀
  have hP₀ := seedMasterAxis_polarP_continuousAt hM₀ hB₀ hDet₀
  have hWreg : ContinuousAt Wreg (u,0) :=
    ((hRext.sub (seedMasterAxis_slices_continuousAt htReg).1).sub
      (seedMasterAxis_mulVec_continuousAt hS₀ ht₀.continuousAt)).add
      ((hd.div_const 2).smul (seedMasterAxis_mulVec_continuousAt
        hP₀ (seedMasterAxis_slices_continuousAt hTReg).2))
  have hG : ContinuousAt G (u,0) := continuous_snd.continuousAt.smul
    ((seedMasterAxis_mulVec_continuousAt hM₀.continuousAt hWreg).sub
      (seedMasterAxis_mulVec_continuousAt hC₀ hT₀.continuousAt))
  have hG₀ : G (u,0) = 0 := by simp [G]
  have hLine : ContinuousAt (fun r : ℝ => ((u,r) : QuotientPoint)) 0 :=
    continuousAt_const.prodMk continuousAt_id
  have hLimit : Tendsto (fun r => G (u,r)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun r => G (u,r)) (𝓝[>] (0 : ℝ)) (𝓝 (G (u,0))) :=
      (hG.comp hLine).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [hG₀] using h
  let D := E.realize hχ hz
  change ∀ q ∈ D.patch, t q = q.2^2 • t₀ q ∧ T q = q.2^2 • T₀ q at hFac
  have hEq (q : QuotientPoint) (hq : q ∈ D.patch) : G q = F q := by
    have hr : q.2 ≠ 0 := (show 0 < q.2 from hq.2.2).ne'
    obtain ⟨hV,hS,hC,hR⟩ := hExt q hq
    have hRatio : monopoleD E q = d q := by
      change E.fields.V q / q.2 = d q
      change E.fields.V q = q.2*d q at hV
      rw [hV,mul_div_cancel_left₀ _ hr]
    have hPatch : ∀ᶠ s in 𝓝 q, s ∈ D.patch := D.chart.1.mem_nhds hq
    have ht : t =ᶠ[𝓝 q] tReg := hPatch.mono fun s hs => (hFac s hs).1
    have hT : T =ᶠ[𝓝 q] TReg := hPatch.mono fun s hs => (hFac s hs).2
    have hSvec : S q *ᵥ t q = S₀ q *ᵥ t₀ q := by
      rw [(hFac q hq).1,Matrix.mulVec_smul,← Matrix.smul_mulVec,hS]
    have hCvec : C q *ᵥ T q = q.2 • (C₀ q *ᵥ T₀ q) := by
      rw [(hFac q hq).2,← hC,Matrix.smul_mulVec,Matrix.mulVec_smul,smul_smul,pow_two]
    have hMq : M q = q.2 • M₀ q := (hMatrix q hq).1
    have hBq : B q = q.2 • B₀ q := (hMatrix q hq).2
    change G q = M q *ᵥ (R₀ q - angularSliceDeriv t q - S q *ᵥ t q +
      (monopoleD E q / 2) • (facePolarP (M q) (B q) *ᵥ radialSliceDeriv T q)) - C q *ᵥ T q
    rw [hR,(seedMasterAxis_slices_congr ht).1,(seedMasterAxis_slices_congr hT).2,
      hSvec,hCvec,hRatio,hMq,hBq,seedMasterAxis_polarP_smul hr,Matrix.smul_mulVec,← smul_sub]
  refine hLimit.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT E.rim_pos] with r hr
  exact hEq (u,r) ⟨hu,E.arc ⟨hr.1.le,hr.2.le⟩,hr.1⟩

end QG.Scalar.Laboratory
