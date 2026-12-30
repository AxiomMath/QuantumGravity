import QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarMasterRadial

/-! Continuous axis extensions of the weighted high polar coefficients. -/

noncomputable section

open Set Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private monopoleD monopoleG monopoleS from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private polarColumns polarEntries from QG.Scalar.Measurements.NullFaces.Charts.SeedPolarMomentumDerivative
open private seedHighPolarX seedHighPolarY seedHighPolarW seedHighPolarM seedHighPolarB
  seedHighPolarB₁ from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private seedHighPolarB₁_eq from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarGaugeJets
open private seedHighPolarD₁ seedHighPolarS from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarConstraintJets
open private seedHighPolarBu seedHighPolarBu_eq from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarMixedGauge

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem seedMasterAxis_block_continuousAt {p : QuotientPoint} {f g h k : QuotientPoint → ℝ}
    (hf : ContinuousAt f p) (hg : ContinuousAt g p) (hh : ContinuousAt h p) (hk : ContinuousAt k p) :
    ContinuousAt (fun q => (!![f q,g q;h q,k q] : Block2)) p := by
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> first | exact hf | exact hg | exact hh | exact hk

/-- The weighted shift and master coefficients on the original signed chart
have continuous extensions at every vertex. -/
theorem SeedDiamondRawInputs.seedMaster_axisCoefficients
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (a : ℝ) (d : QuotientPoint → ℝ)
    (hd : ∀ u ∈ P.U, ContDiffAt ℝ 2 d (u,0) ∧ d (u,0) = 1) :
    let D := P.realize hχ hz
    (∀ p ∈ D.patch, D.V p = p.2 * d p) →
    ∃ S₀ C₀ : QuotientPoint → Block2,
      (∀ u ∈ P.U, ContinuousAt S₀ (u,0) ∧ ContinuousAt C₀ (u,0)) ∧
      ∀ p ∈ D.patch, p.2^2 • seedHighPolarS P a p = S₀ p ∧ p.2 • seedHighPolarC₁ P a p = C₀ p := by
  intro D hV
  let k := P.fields.k
  let F := radialSliceDeriv P.fields.φ
  let U := angularSliceDeriv P.fields.φ
  let G := monopoleG P
  let M := seedHighPolarM P a
  let B := seedHighPolarB P a
  let D₁ := seedHighPolarD₁ P
  let B₀ (q : QuotientPoint) := polarColumns (polarA c a) (a*q.2*F q/2) (U q)
  let Bu₀ (q : QuotientPoint) : Block2 :=
    !![0,0;a*q.2^2*angularSliceDeriv F q/2,angularSliceDeriv G q]
  let B₁₀ (q : QuotientPoint) : Block2 :=
    !![q.2*polarA c a,k q*polarA c a;
      q.2*(a*q.2*F q+a*q.2^2*radialSliceDeriv F q/2),
      q.2*(radialSliceDeriv G q+k q*a*F q/2)]
  let S₀ (q : QuotientPoint) : Block2 :=
    !![-k q*a*q.2/2,-k q*d q;
      q.2^2*(a*(1+c.gamma*q.2^2*(F q)^2/4)/2),
      q.2^2*monopoleS P q+a*q.2*k q/2]
  let G₀ (q : QuotientPoint) := (q.2^2 • (D₁ q * B q) - S₀ q)ᵀ
  let C₀ (q : QuotientPoint) :=
    q.2 • (M q * D₁ q - (Bu₀ q)ᵀ - (Bu₀ q)ᵀ) +
      d q • (B₁₀ q)ᵀ - G₀ q * (B₀ q)ᵀ - G₀ q * (B₀ q)ᵀ
  have hOpen := P.open_u.prod P.open_s
  obtain ⟨hUOn,hFOn⟩ := seedUpper_sliceSmooth hOpen P.fields.smooth.2.2
  obtain ⟨hFuOn,hFrOn⟩ := seedUpper_sliceSmooth hOpen hFOn
  have hGOn : ContDiffOn ℝ ∞ G (P.U ×ˢ P.S) := contDiffOn_snd.mul hUOn
  obtain ⟨hGuOn,hGrOn⟩ := seedUpper_sliceSmooth hOpen hGOn
  refine ⟨S₀,C₀,?_,?_⟩
  · intro u hu
    have hp : (u,(0 : ℝ)) ∈ P.U ×ˢ P.S := ⟨hu,P.arc ⟨le_rfl,P.rim_pos.le⟩⟩
    have hN := hOpen.mem_nhds hp
    have hr : ContinuousAt (Prod.snd : QuotientPoint → ℝ) (u,0) := continuous_snd.continuousAt
    have hk : ContinuousAt k (u,0) := P.fields.smooth.1.continuousOn.continuousAt hN
    have hK₀ : k (u,0) ≠ 0 := (P.fields.k_pos _ hp).ne'
    have hKᵤ := (seedUpper_sliceSmooth hOpen P.fields.smooth.1).1.continuousOn.continuousAt hN
    have hS : ContinuousAt (monopoleS P) (u,0) := hKᵤ.div hk hK₀
    have hd₀ := (hd u hu).1.continuousAt
    have hF : ContinuousAt F (u,0) := hFOn.continuousOn.continuousAt hN
    have hFr : ContinuousAt (radialSliceDeriv F) (u,0) := hFrOn.continuousOn.continuousAt hN
    have hFu : ContinuousAt (angularSliceDeriv F) (u,0) := hFuOn.continuousOn.continuousAt hN
    have hU : ContinuousAt U (u,0) := hUOn.continuousOn.continuousAt hN
    have hG : ContinuousAt G (u,0) := hGOn.continuousOn.continuousAt hN
    have hGr : ContinuousAt (radialSliceDeriv G) (u,0) := hGrOn.continuousOn.continuousAt hN
    have hGu : ContinuousAt (angularSliceDeriv G) (u,0) := hGuOn.continuousOn.continuousAt hN
    have hVp : ContinuousAt P.fields.V (u,0) := P.fields.smooth.2.1.continuousOn.continuousAt hN
    have hX : ContinuousAt (seedHighPolarX P a) (u,0) := hr.const_mul _
    have hY : ContinuousAt (seedHighPolarY P a) (u,0) := (((hr.pow 2).const_mul a).mul hF).div_const 2
    have hW : ContinuousAt (seedHighPolarW P a) (u,0) := by
      unfold seedHighPolarW
      change ContinuousAt (fun q => a/c.gamma*((a+1)*q.2*k q-3*P.fields.V q)+
        a/4*P.fields.V q*q.2^2*(F q)^2) (u,0)
      fun_prop
    have hB : ContinuousAt B (u,0) := seedMasterAxis_block_continuousAt hX continuousAt_const hY hG
    have hM : ContinuousAt M (u,0) :=
      seedMasterAxis_block_continuousAt ((hX.pow 2).add (hY.pow 2)) hW
        (((hY.const_mul 2).mul hG).sub hW) (hG.pow 2)
    have hD₁ : ContinuousAt D₁ (u,0) :=
      seedMasterAxis_block_continuousAt continuousAt_const continuousAt_const
        continuousAt_const ((hF.const_mul c.gamma).div_const 2)
    have hB₀ : ContinuousAt B₀ (u,0) :=
      seedMasterAxis_block_continuousAt continuousAt_const continuousAt_const
        (((hr.const_mul a).mul hF).div_const 2) hU
    have hBu₀ : ContinuousAt Bu₀ (u,0) :=
      seedMasterAxis_block_continuousAt continuousAt_const continuousAt_const
        ((((hr.pow 2).const_mul a).mul hFu).div_const 2) hGu
    have hB₁₀ : ContinuousAt B₁₀ (u,0) := by
      unfold B₁₀
      apply seedMasterAxis_block_continuousAt <;> fun_prop
    have hS₀ : ContinuousAt S₀ (u,0) := by
      unfold S₀
      apply seedMasterAxis_block_continuousAt <;> fun_prop
    have hG₀ : ContinuousAt G₀ (u,0) := by
      unfold G₀
      apply continuous_id.matrix_transpose.continuousAt.comp
      exact ((hr.pow 2).smul (hD₁.mul hB)).sub hS₀
    have hB₀T : ContinuousAt (fun q => (B₀ q)ᵀ) (u,0) := continuous_id.matrix_transpose.continuousAt.comp hB₀
    have hBu₀T : ContinuousAt (fun q => (Bu₀ q)ᵀ) (u,0) := continuous_id.matrix_transpose.continuousAt.comp hBu₀
    have hB₁₀T : ContinuousAt (fun q => (B₁₀ q)ᵀ) (u,0) := continuous_id.matrix_transpose.continuousAt.comp hB₁₀
    refine ⟨hS₀,?_⟩
    unfold C₀
    fun_prop
  · intro p hp
    have hp' : p ∈ P.U ×ˢ P.S := ⟨hp.1,hp.2.1⟩
    have hr : p.2 ≠ 0 := (show 0 < p.2 from hp.2.2).ne'
    have hD : monopoleD P p = d p := by
      have hVp := hV p hp
      change P.fields.V p = p.2 * d p at hVp
      exact (div_eq_iff hr).mpr (hVp.trans (mul_comm _ _))
    have hB : B p = p.2 • B₀ p := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [B,B₀,seedHighPolarB,seedHighPolarX,seedHighPolarY,polarColumns,monopoleG,U,F] <;> ring
    have hBu : seedHighPolarBu P a p = Bu₀ p := seedHighPolarBu_eq P a hp'
    have hB₁ : p.2 • seedHighPolarB₁ P a p = B₁₀ p := by
      rw [seedHighPolarB₁_eq P a hp']
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [B₁₀,seedHighPolarX,seedHighPolarY,k,F,G] <;> field_simp [hr]
      simp only [true_or]
    have hS : p.2^2 • seedHighPolarS P a p = S₀ p := by
      simp only [seedHighPolarS,hD]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [S₀,k,F] <;> field_simp [hr]
    let A := (D₁ p * B p - seedHighPolarS P a p)ᵀ
    have hA : p.2^2 • A = G₀ p := by
      dsimp only [A,G₀]
      rw [← transpose_smul,smul_sub,hS]
    have hAB : p.2 • (A * (B p)ᵀ) = G₀ p * (B₀ p)ᵀ := by
      rw [hB,transpose_smul,Matrix.mul_smul,smul_smul,← pow_two,← Matrix.smul_mul,hA]
    have hDB : p.2 • (monopoleD P p • (seedHighPolarB₁ P a p)ᵀ) = d p • (B₁₀ p)ᵀ := by
      rw [hD,smul_comm p.2 (d p),← transpose_smul,hB₁]
    refine ⟨hS,?_⟩
    change p.2 • (M p * D₁ p - (seedHighPolarBu P a p)ᵀ - (seedHighPolarBu P a p)ᵀ +
      monopoleD P p • (seedHighPolarB₁ P a p)ᵀ - A * (B p)ᵀ - A * (B p)ᵀ) = C₀ p
    simp only [C₀,smul_sub,smul_add,hBu,hDB,hAB]

end QG.Scalar.Laboratory
