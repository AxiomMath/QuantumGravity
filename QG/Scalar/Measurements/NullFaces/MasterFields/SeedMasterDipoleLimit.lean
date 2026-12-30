import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterDipolePivot
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAxisScalar
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAxisCoefficients
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAxisOrbit
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterPolarVariables

/-! The right limit of the original degree-one polar defect. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceSmooth seedUpper_sliceU from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private monopoleD monopoleG monopoleS from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedHighPolarM seedHighPolarB seedHighPolarX seedHighPolarY seedHighPolarW
  from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private polarEntries polarColumns from QG.Scalar.Measurements.NullFaces.Charts.SeedPolarMomentumDerivative
open private seedHighPolarS from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarConstraintJets
open private seedMaster_dipolePivot_det from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterDipolePivot
open private seedMasterAxis_slices_congr seedMasterAxis_slices_continuousAt
  seedMasterAxis_mulVec_continuousAt from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAxisOrbit

set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem dipoleLimit_matrix (E : SeedDiamondRawInputs e z τ b) (q : QuotientPoint) :
    let C := q.2^2 * radialSliceDeriv E.fields.φ q
    let G := monopoleG E q
    let K := seedMasterDipolePivot E q
    seedHighPolarM E 2 q = !![C^2,C*G+K; C*G-K,G^2] ∧
    seedHighPolarB E 2 q = !![0,0; C,G] := by
  intro C G K
  have hY : seedHighPolarY E 2 q = C := by simp [seedHighPolarY,C]; ring
  have hX : seedHighPolarX E 2 q = 0 := by simp [seedHighPolarX,polarA]
  constructor
  · rw [seedHighPolarM,hX,hY]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [polarEntries,G,K,seedMasterDipolePivot,C]
    ring
  · rw [seedHighPolarB,hX,hY]
    rfl

private theorem dipoleLimit_mulP (E : SeedDiamondRawInputs e z τ b) (q : QuotientPoint)
    (hK : seedMasterDipolePivot E q ≠ 0) :
    seedHighPolarM E 2 q * seedMasterP E 2 q = 2 • (seedHighPolarB E 2 q)ᵀ := by
  let C := q.2^2 * radialSliceDeriv E.fields.φ q
  let G := monopoleG E q
  let K := seedMasterDipolePivot E q
  let M := seedHighPolarM E 2 q
  let B := seedHighPolarB E 2 q
  -- The pivot cancels when the two gauge columns are multiplied by M.
  let P₀ : Block2 := !![0,-2*G/K; 0,2*C/K]
  have hDet : IsUnit M.det := by
    change IsUnit (seedHighPolarM E 2 q).det
    rw [seedMaster_dipolePivot_det]
    exact (pow_ne_zero 2 hK).isUnit
  have hDetT : IsUnit Mᵀ.det := by simpa only [Matrix.det_transpose] using hDet
  obtain ⟨hM,hB⟩ := dipoleLimit_matrix E q
  change M = !![C^2,C*G+K; C*G-K,G^2] at hM
  change B = !![0,0; C,G] at hB
  have hGuess : Mᵀ * P₀ = -(2 • Bᵀ) := by
    rw [hM,hB,two_nsmul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P₀,Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp [hK,K] <;> ring
  have hP : seedMasterP E 2 q = P₀ := calc
    _ = Mᵀ⁻¹ * (Mᵀ * seedMasterP E 2 q) :=
      (Matrix.nonsing_inv_mul_cancel_left Mᵀ _ hDetT).symm
    _ = Mᵀ⁻¹ * (Mᵀ * P₀) := by rw [hGuess,(E.seedMaster_O_data 2 q hDet).1]
    _ = P₀ := Matrix.nonsing_inv_mul_cancel_left Mᵀ _ hDetT
  change M * seedMasterP E 2 q = 2 • Bᵀ
  rw [hP,hM,hB,two_nsmul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P₀,Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp [hK,K] <;> ring

private theorem dipoleLimit_angular_continuous {f : QuotientPoint → ℝ} {q : QuotientPoint}
    (h : ContDiffAt ℝ 1 f q) : ContinuousAt (angularSliceDeriv f) q := by
  have hd : ContDiffAt ℝ 0 (fderiv ℝ f) q := h.fderiv_right (by simp)
  apply (hd.clm_apply (contDiffAt_const (c := ((1,0) : QuotientPoint)))).continuousAt.congr
  exact (h.eventually (by simp)).mono fun _ hp => (angularSliceDeriv_eq hp.differentiableAt_one).symm

private def dipoleLimit_scale (r : ℝ) (v : Duo) : Duo := ![r^2*v 0,r*v 1]

/-- The original dipole defect tends to zero on each positive half-leaf
when the orbit and transformed fields have the stated vertex factors. -/
theorem SeedDiamondRawInputs.seedMaster_dipoleDefect_tendsto
    (E : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (H n R₀ : QuotientPoint → Duo) {U I : Set ℝ} (hU : IsOpen U) (hI : IsOpen I)
    (h0 : 0 ∈ I) (hSub : U ×ˢ I ⊆ E.U ×ˢ E.S)
    (W₀ t₁ t₂ Y : QuotientPoint → ℝ) (Rext : QuotientPoint → Duo)
    (hVertex : ∀ u ∈ U, ContinuousAt W₀ (u,0) ∧ W₀ (u,0) ≠ 0 ∧
      ContDiffAt ℝ 1 t₁ (u,0) ∧ ContDiffAt ℝ 1 t₂ (u,0) ∧ ContDiffAt ℝ 1 Y (u,0) ∧
      ContinuousAt Rext (u,0))
    (hEq : ∀ q ∈ U ×ˢ (I ∩ Ioi 0), seedMasterDipolePivot E q = q.2^5*W₀ q ∧ W₀ q ≠ 0 ∧
      seedMasterOrbit E 2 n q = ![t₁ q/q.2,t₂ q] ∧
      seedMasterTransform E 2 H n q = ![0,q.2^4*Y q] ∧ R₀ q = Rext q) :
    ∀ u ∈ U, Tendsto (fun r => seedMasterPolarDefect E 2 H n R₀ (u,r)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro u hu
  obtain ⟨d,hd,hV⟩ := E.seedMaster_axisSpeed hχ hz
  obtain ⟨_,C₀,hCoeff,hWeighted⟩ := E.seedMaster_axisCoefficients hχ hz 2 d hd hV
  obtain ⟨hW₀,_,ht₁,ht₂,hY,hRext⟩ := hVertex u hu
  let F := radialSliceDeriv E.fields.φ
  let A := angularSliceDeriv E.fields.φ
  let k := E.fields.k
  let t := seedMasterOrbit E 2 n
  let T := seedMasterTransform E 2 H n
  let B := seedHighPolarB E 2
  let M := seedHighPolarM E 2
  let Yvec (q : QuotientPoint) : Duo := ![0,Y q]
  let Treg (q : QuotientPoint) : Duo := q.2^4 • Yvec q
  -- The two components of the remainder carry different radius weights.
  let Mreg (q : QuotientPoint) : Block2 :=
    !![q.2*(F q)^2,q.2*(F q*A q+q.2^2*W₀ q); F q*A q-q.2^2*W₀ q,(A q)^2]
  let Vreg (q : QuotientPoint) : Duo :=
    ![q.2^2 * Rext q 0 - q.2 * angularSliceDeriv t₁ q + k q * (t₁ q + d q*t₂ q),
      q.2 * Rext q 1 - q.2 * angularSliceDeriv t₂ q -
        (1+c.gamma*q.2^2*(F q)^2/4)*t₁ q - (q.2*monopoleS E q+k q)*t₂ q]
  let G (q : QuotientPoint) : Duo := q.2 • (Mreg q *ᵥ Vreg q) +
    (d q / 2) • ((2 • (B q)ᵀ) *ᵥ radialSliceDeriv Treg q) - q.2^3 • (C₀ q *ᵥ Yvec q)
  have hAxis : (u, (0 : ℝ)) ∈ E.U ×ˢ E.S := hSub ⟨hu,h0⟩
  have hNear := (E.open_u.prod E.open_s).mem_nhds hAxis
  obtain ⟨hAon,hFon⟩ := seedUpper_sliceSmooth (E.open_u.prod E.open_s) E.fields.smooth.2.2
  have hA : ContinuousAt A (u,0) := hAon.continuousOn.continuousAt hNear
  have hF : ContinuousAt F (u,0) := hFon.continuousOn.continuousAt hNear
  have hk : ContinuousAt k (u,0) := E.fields.smooth.1.continuousOn.continuousAt hNear
  have hkU := (seedUpper_sliceSmooth (E.open_u.prod E.open_s) E.fields.smooth.1).1.continuousOn.continuousAt hNear
  have hS : ContinuousAt (monopoleS E) (u,0) := hkU.div hk (E.fields.k_pos _ hAxis).ne'
  have hd₀ := (hd u hAxis.1).1.continuousAt
  have hC₀ := (hCoeff u hAxis.1).2
  have ht₁u := dipoleLimit_angular_continuous ht₁
  have ht₂u := dipoleLimit_angular_continuous ht₂
  have hR₀ := continuousAt_pi.mp hRext (0 : Fin 2)
  have hR₁ := continuousAt_pi.mp hRext (1 : Fin 2)
  have hYvec : ContDiffAt ℝ 1 Yvec (u,0) := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact contDiffAt_const
    · exact hY
  have hTreg : ContDiffAt ℝ 1 Treg (u,0) := (contDiffAt_snd.pow 4).smul hYvec
  have hMreg : ContinuousAt Mreg (u,0) := by
    let L := (Matrix.ofLinearEquiv ℝ : (Fin 2 → Fin 2 → ℝ) ≃ₗ[ℝ] Block2).toContinuousLinearEquiv
    apply L.continuous.continuousAt.comp
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    fin_cases i <;> fin_cases j
    · change ContinuousAt (fun q => q.2*(F q)^2) (u,0)
      fun_prop
    · change ContinuousAt (fun q => q.2*(F q*A q+q.2^2*W₀ q)) (u,0)
      fun_prop
    · change ContinuousAt (fun q => F q*A q-q.2^2*W₀ q) (u,0)
      fun_prop
    · exact hA.pow 2
  have hVreg : ContinuousAt Vreg (u,0) := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i <;> dsimp [Vreg] <;> fun_prop
  have hB := (E.seedMaster_momentumColumns_contDiffAt 2 hAxis 0).2.continuousAt
  let tr : Block2 ≃L[ℝ] Block2 := (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ).toContinuousLinearEquiv
  have hBt : ContinuousAt (fun q => (B q)ᵀ) (u,0) := tr.continuous.continuousAt.comp hB
  have hTw := (seedMasterAxis_slices_continuousAt hTreg).2
  have hG : ContinuousAt G (u,0) := by
    dsimp only [G]
    exact ((continuous_snd.continuousAt.smul (seedMasterAxis_mulVec_continuousAt hMreg hVreg)).add
      ((hd₀.div_const 2).smul (seedMasterAxis_mulVec_continuousAt (hBt.const_smul 2) hTw))).sub
        ((continuous_snd.continuousAt.pow 3).smul (seedMasterAxis_mulVec_continuousAt hC₀ hYvec.continuousAt))
  have hBaxis : B (u,0) = 0 := by
    change seedHighPolarB E 2 (u,0) = 0
    rw [(dipoleLimit_matrix E (u,0)).2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [monopoleG]
  have hGaxis : G (u,0) = 0 := by simp [G,hBaxis]
  have hLine : ContinuousAt (fun r : ℝ => ((u,r) : QuotientPoint)) 0 :=
    continuousAt_const.prodMk continuousAt_id
  have hLimit := (hG.comp hLine).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  change Tendsto (fun r => G (u,r)) (𝓝[>] (0 : ℝ)) (𝓝 (G (u,0))) at hLimit
  rw [hGaxis] at hLimit
  apply hLimit.congr'
  have hInear : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ I := nhdsWithin_le_nhds (hI.mem_nhds h0)
  have hPos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hct₁ := hLine.tendsto.eventually (ht₁.eventually (by simp))
  have hct₂ := hLine.tendsto.eventually (ht₂.eventually (by simp))
  filter_upwards [hInear,hPos,nhdsWithin_le_nhds hct₁,nhdsWithin_le_nhds hct₂] with r hrI hr h₁ h₂
  let q : QuotientPoint := (u,r)
  have hq : q ∈ U ×ˢ (I ∩ Ioi 0) := ⟨hu,hrI,hr⟩
  have hPatch : q ∈ (E.realize hχ hz).patch := ⟨(hSub ⟨hu,hrI⟩).1,(hSub ⟨hu,hrI⟩).2,hr⟩
  have hqNear : ∀ᶠ p in 𝓝 q, p ∈ U ×ˢ (I ∩ Ioi 0) :=
    (hU.prod (hI.inter isOpen_Ioi)).mem_nhds hq
  have hR := (hEq q hq).2.2.2.2
  have hW := (hEq q hq).1
  have hK : seedMasterDipolePivot E q ≠ 0 := by
    rw [hW]
    exact mul_ne_zero (pow_ne_zero _ hr.ne') (hEq q hq).2.1
  have hD : monopoleD E q = d q := by
    change E.fields.V q / q.2 = d q
    have hv := hV q hPatch
    change E.fields.V q = q.2*d q at hv
    rw [hv,mul_div_cancel_left₀ _ hr.ne']
  have ht : t =ᶠ[𝓝 q] fun p => ![t₁ p/p.2,t₂ p] := hqNear.mono fun p hp => (hEq p hp).2.2.1
  have hT : T =ᶠ[𝓝 q] Treg := hqNear.mono fun p hp => by
    change seedMasterTransform E 2 H n p = Treg p
    rw [(hEq p hp).2.2.2.1]
    ext i
    fin_cases i <;> simp [Treg,Yvec]
  have htDer : angularSliceDeriv t q = ![angularSliceDeriv t₁ q/r,angularSliceDeriv t₂ q] := by
    rw [(seedMasterAxis_slices_congr ht).1]
    apply HasDerivAt.deriv
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact (seedUpper_sliceU h₁.differentiableAt_one).div_const r
    · exact seedUpper_sliceU h₂.differentiableAt_one
  let v := R₀ q - angularSliceDeriv t q - seedHighPolarS E 2 q *ᵥ t q
  have hv : dipoleLimit_scale r v = Vreg q := by
    have htq := (hEq q hq).2.2.1
    change t q = ![t₁ q/r,t₂ q] at htq
    dsimp only [v]
    rw [hR,htDer,htq]
    simp only [seedHighPolarS,hD]
    ext i
    fin_cases i <;>
      simp [dipoleLimit_scale,Vreg,q,F,k,Matrix.vecHead,Matrix.vecTail] <;>
      field_simp [hr.ne'] <;> ring
  have hMregEq : M q *ᵥ v = r • (Mreg q *ᵥ Vreg q) := by
    change seedHighPolarM E 2 q *ᵥ v = _
    rw [(dipoleLimit_matrix E q).1,hW,← hv]
    ext i
    fin_cases i <;>
      simp [dipoleLimit_scale,Mreg,q,F,A,monopoleG,Matrix.vecHead,Matrix.vecTail] <;> ring
  have hC : seedHighPolarC₁ E 2 q *ᵥ T q = r^3 • (C₀ q *ᵥ Yvec q) := by
    have hCq := (hWeighted q hPatch).2
    change q.2 • seedHighPolarC₁ E 2 q = C₀ q at hCq
    rw [hT.eq_of_nhds,← hCq,Matrix.smul_mulVec,smul_smul]
    change _ *ᵥ (r^4 • Yvec q) = (r^3*r) • (_ *ᵥ Yvec q)
    rw [Matrix.mulVec_smul,pow_succ]
  change G q = seedMasterPolarDefect E 2 H n R₀ q
  change G q = M q *ᵥ (v + (monopoleD E q / 2) • (seedMasterP E 2 q *ᵥ radialSliceDeriv T q)) - _
  rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_mulVec,hMregEq,
    (seedMasterAxis_slices_congr hT).2,hD,hC]
  change _ = r • (Mreg q *ᵥ Vreg q) +
    (d q / 2) • ((seedHighPolarM E 2 q * seedMasterP E 2 q) *ᵥ radialSliceDeriv Treg q) - _
  rw [dipoleLimit_mulP E q hK]

end QG.Scalar.Laboratory
