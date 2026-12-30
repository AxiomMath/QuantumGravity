import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxEven

/-! Integrability and the tip value for the literal even radial flux. -/

noncomputable section

open Filter Matrix MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.Null (Block2 Completion Duo ModeIndex Param Seed angular dot2)
open QG.Canonical.Null (Diamond polarB polarM)
open scoped ContDiff Interval Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private highEnergy_a highEnergy_q highEnergy_A highEnergy_A_pos highEnergy_A_scale
  highEnergy_B highEnergy_M highEnergy_factor highEnergy_inverse_smul
  highEnergy_matrix_contDiffAt highEnergy_smooth
  from QG.Scalar.Measurements.NullFaces.Flux.SeedHighEnergyCoefficients

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem seedFluxEven_dotTendsto {l : Filter ℝ} {F G : ℝ → Duo} {u v : Duo}
    (hF : Tendsto F l (𝓝 u)) (hG : Tendsto G l (𝓝 v)) :
    Tendsto (fun s => dot2 (F s) (G s)) l (𝓝 (dot2 u v)) :=
  (continuous_fst.dotProduct continuous_snd).continuousAt.tendsto.comp (hF.prodMk_nhds hG)

private theorem seedFluxEven_mulVecTendsto {l : Filter ℝ} {F : ℝ → Block2} {G : ℝ → Duo}
    {A : Block2} {v : Duo} (hF : Tendsto F l (𝓝 A)) (hG : Tendsto G l (𝓝 v)) :
    Tendsto (fun s => (F s).mulVec (G s)) l (𝓝 (A.mulVec v)) :=
  (continuous_fst.matrix_mulVec continuous_snd).continuousAt.tendsto.comp (hF.prodMk_nhds hG)

private theorem seedFluxEven_skew_integrable {R : ℝ} {H G : ℝ → Duo}
    (hH : ∀ r ∈ Icc 0 R, ContDiffAt ℝ 1 H r)
    (hG : ∀ r ∈ Icc 0 R, ContDiffAt ℝ 1 G r) :
    IntegrableOn (seedFluxEvenSkew H G) (Icc 0 R) := by
  apply ContinuousOn.integrableOn_Icc
  intro r hr
  have hHd := ((hH r hr).derivWithin (m := 0) (by norm_num)).continuousAt
  have hGd := ((hG r hr).derivWithin (m := 0) (by norm_num)).continuousAt
  exact ((seedFluxEven_dotTendsto (hH r hr).continuousAt hGd).sub
    (seedFluxEven_dotTendsto hHd (hG r hr).continuousAt)).mono_left nhdsWithin_le_nhds

private theorem seedFluxEven_read_representative (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    FacePolarCertified D → ∀ (j : ModeIndex), 2 ≤ j.degree → ∀ (Y : ℝ → Duo),
      (∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m Y r) →
        ∃ F : ℝ → Duo, (∀ r ∈ Icc 0 D.rim, ContDiffAt ℝ 1 F r) ∧
          EqOn F (seedFluxEvenRead D (angular j) Y) (Ioc 0 D.rim) := by
  intro D hD j hj Y hY
  obtain ⟨_, _, hCorr⟩ := P.highEnergy_correction hχ hz hD
  obtain ⟨A, hA, hEq⟩ := hCorr j hj
  let a := angular j
  let N := seedPolarMomentum D a Y
  let F (r : ℝ) := Y r - (a⁻¹ • A r).mulVec (N r)
  have hN := (P.physicalPolarMomentum hχ hz a Y hY).2.1
  refine ⟨F, ?_, ?_⟩
  · intro r hr
    apply (hY r hr 1).sub
    have hScale : ContDiffAt ℝ 1 (fun s => a⁻¹ • A s) r :=
      (contDiffAt_const (c := a⁻¹)).smul (hA r hr).1
    apply contDiffAt_pi.mpr
    intro i
    change ContDiffAt ℝ 1 (fun s => ∑ k : Fin 2, (a⁻¹ • A s) i k * N s k) r
    exact ContDiffAt.sum (fun k _ =>
      (highEnergy_matrix_contDiffAt.mp hScale i k).mul (contDiffAt_pi.mp (hN r hr 1) k))
  · intro r hr
    change Y r - (a⁻¹ • A r).mulVec (N r) =
      Y r - (polarB D a r).mulVec (((polarM D a r)⁻¹).mulVec (N r))
    have h := hEq hr
    change polarB D a r * (polarM D a r)⁻¹ = a⁻¹ • A r at h
    rw [Matrix.mulVec_mulVec, h]

/-- The explicit boundary expression has right limit zero at the tip. -/
theorem SeedDiamondRawInputs.seedFluxEven_boundary_tip
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    FacePolarCertified D → ∀ (j : ModeIndex), 2 ≤ j.degree → ∀ (H G : ℝ → Duo),
      (∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m H r) →
      (∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m G r) →
      H 0 = 0 → G 0 = 0 →
        Tendsto (seedFluxEvenBoundary D (angular j) H G) (𝓝[>] 0) (𝓝 0) := by
  intro D hD j hj H G hH hG hH₀ hG₀
  have hDet {r : ℝ} (hr : r ∈ Ioc 0 D.rim) := (hD.det hr j hj).1
  obtain ⟨v, hv, _, _, hV⟩ := hD
  let a := angular j
  let q := a⁻¹
  let V (r : ℝ) := v (0,r)
  let M (r : ℝ) := highEnergy_M D V (q,r)
  let B (r : ℝ) := highEnergy_B D (q,r)
  have ha : 6 ≤ a := highEnergy_a j hj
  have ha₀ : 0 < a := by linarith
  have hq := highEnergy_q j hj
  have h₀ : (0 : ℝ) ∈ Icc 0 D.rim := ⟨le_rfl, P.rim_pos.le⟩
  have hNear : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioc 0 D.rim :=
    mem_of_superset (Ioo_mem_nhdsGT P.rim_pos) Ioo_subset_Ioc_self
  have hVdiff : ContDiffAt ℝ 2 V 0 :=
    (hv.comp 0 (contDiffAt_const.prodMk contDiffAt_id)).of_le (by norm_num)
  obtain ⟨hR, hU, hK, _⟩ := P.evenEnergy_coefficients hχ hz 0 h₀
  have hTwo : (2 : ℕ∞ω) ≤ ∞ := by simp
  obtain ⟨hB, hM⟩ := highEnergy_smooth D (p := (q,0)) hq hVdiff
    (hR.of_le hTwo) (hU.of_le hTwo) (hK.of_le hTwo)
  have hLine : ContinuousAt (fun r : ℝ => (q,r)) 0 :=
    continuousAt_const.prodMk continuousAt_id
  have hBc : ContinuousAt B 0 := hB.continuousAt.comp hLine
  have hMc : ContinuousAt M 0 := hM.continuousAt.comp hLine
  have hFactor (r : ℝ) (hr : r ∈ Ioc 0 D.rim) :
      polarB D a r = (a*r) • B r ∧ polarM D a r = (a^2*r) • M r :=
    highEnergy_factor D ha (hV r (Ioc_subset_Icc_self hr)).1
  let d : ℝ := (highEnergy_A c q)^4 / 4
  have hd : 0 < d := by
    have hA : 0 < highEnergy_A c q := Real.sqrt_pos.2 (highEnergy_A_pos hq)
    dsimp only [d]
    positivity
  have hLower (r : ℝ) (hr : r ∈ Ioc 0 D.rim) : d ≤ (M r).det := by
    have hdet := hDet hr
    rw [(hFactor r hr).2, Matrix.det_smul, Fintype.card_fin,
      highEnergy_A_scale (c := c) ha] at hdet
    have hScale : (a * highEnergy_A c q)^4 * r^2 / 4 = (a^2*r)^2 * d := by
      dsimp only [d]
      ring
    rw [hScale] at hdet
    exact (mul_le_mul_iff_right₀ (by positivity [hr.1] : 0 < (a^2*r)^2)).mp hdet
  have hLower₀ : d ≤ (M 0).det :=
    le_of_tendsto_of_tendsto tendsto_const_nhds
      ((continuous_id.matrix_det.continuousAt.comp hMc).tendsto.mono_left nhdsWithin_le_nhds)
      (hNear.mono hLower)
  have hUnit : IsUnit (M 0) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (hd.trans_le hLower₀).ne')
  have hInv : ContinuousAt (fun r => (M r)⁻¹) 0 := by
    simp_rw [Matrix.nonsing_inv_eq_ringInverse]
    have h := (contDiffAt_ringInverse (𝕜 := ℝ) (n := 0) hUnit.unit).continuousAt
    rw [hUnit.unit_spec] at h
    exact h.comp hMc
  have hShift (Y : ℝ → Duo) (hY : ∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m Y r) :
      ∃ t₀ : Duo, Tendsto (seedFluxEvenShift D a Y) (𝓝[>] 0) (𝓝 t₀) := by
    let N := seedPolarMomentum D a Y
    have hN := (P.physicalPolarMomentum hχ hz a Y hY).2
    have hN' : HasDerivAt N (deriv N 0) 0 :=
      (hN.1 0 h₀ 1).differentiableAt_one.hasDerivAt
    have hSlope : Tendsto (fun r => r⁻¹ • N r) (𝓝[>] 0) (𝓝 (deriv N 0)) := by
      simpa only [zero_add, show N 0 = 0 from hN.2.1, sub_zero] using
        hN'.tendsto_slope_zero_right
    refine ⟨(a^2)⁻¹ • ((M 0)⁻¹).mulVec (deriv N 0), ?_⟩
    refine ((seedFluxEven_mulVecTendsto
      (hInv.tendsto.mono_left nhdsWithin_le_nhds) hSlope).const_smul (a^2)⁻¹).congr' ?_
    filter_upwards [hNear] with r hr
    rw [seedFluxEvenShift, (hFactor r hr).2,
      highEnergy_inverse_smul (by positivity [hr.1] : a^2*r ≠ 0),
      Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, mul_inv]
  have hB₀ : Tendsto (polarB D a) (𝓝[>] 0) (𝓝 (0 : Block2)) := by
    have hScale : ContinuousAt (fun r : ℝ => a*r) 0 := continuousAt_const.mul continuousAt_id
    have h := (hScale.smul hBc).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    change Tendsto (fun r => (a*r) • B r) (𝓝[>] 0) (𝓝 ((a*0) • B 0)) at h
    rw [mul_zero, zero_smul] at h
    exact h.congr' (hNear.mono fun r hr => (hFactor r hr).1.symm)
  have hM₀ : Tendsto (polarM D a) (𝓝[>] 0) (𝓝 (0 : Block2)) := by
    have hScale : ContinuousAt (fun r : ℝ => a^2*r) 0 := continuousAt_const.mul continuousAt_id
    have h := (hScale.smul hMc).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    change Tendsto (fun r => (a^2*r) • M r) (𝓝[>] 0) (𝓝 ((a^2*0) • M 0)) at h
    rw [mul_zero, zero_smul] at h
    exact h.congr' (hNear.mono fun r hr => (hFactor r hr).2.symm)
  obtain ⟨t₀, ht⟩ := hShift H hH
  obtain ⟨s₀, hs⟩ := hShift G hG
  have hBt : Tendsto (fun r => (polarB D a r).mulVec (seedFluxEvenShift D a H r))
      (𝓝[>] 0) (𝓝 (0 : Duo)) := by
    simpa only [Matrix.zero_mulVec] using seedFluxEven_mulVecTendsto hB₀ ht
  have hBs : Tendsto (fun r => (polarB D a r).mulVec (seedFluxEvenShift D a G r))
      (𝓝[>] 0) (𝓝 (0 : Duo)) := by
    simpa only [Matrix.zero_mulVec] using seedFluxEven_mulVecTendsto hB₀ hs
  have hT : Tendsto (seedFluxEvenRead D a H) (𝓝[>] 0) (𝓝 (0 : Duo)) := by
    unfold seedFluxEvenRead
    simpa only [hH₀, sub_zero] using
      ((hH 0 h₀ 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub hBt
  have hW : Tendsto (seedFluxEvenRead D a G) (𝓝[>] 0) (𝓝 (0 : Duo)) := by
    unfold seedFluxEvenRead
    simpa only [hG₀, sub_zero] using
      ((hG 0 h₀ 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub hBs
  have hBT : Tendsto (fun r => (polarB D a r)ᵀ) (𝓝[>] 0) (𝓝 (0 : Block2)) := by
    simpa only [Function.comp_def, id_eq, Matrix.transpose_zero] using
      continuous_id.matrix_transpose.continuousAt.tendsto.comp hB₀
  have hKs : Tendsto (fun r => (polarM D a r - (polarB D a r)ᵀ * polarB D a r).mulVec
      (seedFluxEvenShift D a G r)) (𝓝[>] 0) (𝓝 (0 : Duo)) := by
    simpa only [zero_mul, sub_zero, Matrix.zero_mulVec] using
      seedFluxEven_mulVecTendsto (hM₀.sub (hBT.mul hB₀)) hs
  change Tendsto (seedFluxEvenBoundary D a H G) _ _
  unfold seedFluxEvenBoundary
  simpa only [dot2, Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero,
    sub_zero, add_zero] using
    ((seedFluxEven_dotTendsto hT hBs).sub (seedFluxEven_dotTendsto hBt hW)).add
      (seedFluxEven_dotTendsto ht hKs)

/-- Both literal even skews are integrable in areal radius, and their
integral difference is the boundary expression at the marked rim. -/
theorem SeedDiamondRawInputs.seedFluxEven_integral
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    FacePolarCertified D → ∀ (j : ModeIndex), 2 ≤ j.degree → ∀ (H G : ℝ → Duo),
      (∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m H r) →
      (∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m G r) →
      H 0 = 0 → G 0 = 0 →
        let a := angular j
        let raw := seedFluxEvenSkew H G
        let reduced := seedFluxEvenSkew (seedFluxEvenRead D a H) (seedFluxEvenRead D a G)
        IntegrableOn raw (Ioc 0 D.rim) ∧ IntegrableOn reduced (Ioc 0 D.rim) ∧
          (∫ r in Ioc 0 D.rim, raw r) - (∫ r in Ioc 0 D.rim, reduced r) =
            seedFluxEvenBoundary D a H G D.rim := by
  intro D hD j hj H G hH hG hH₀ hG₀ a raw reduced
  have hRaw : IntegrableOn raw (Ioc 0 D.rim) :=
    (seedFluxEven_skew_integrable (fun r hr => hH r hr 1) (fun r hr => hG r hr 1)).mono_set
      Ioc_subset_Icc_self
  obtain ⟨T, hT, hTeq⟩ := seedFluxEven_read_representative P hχ hz hD j hj H hH
  obtain ⟨W, hW, hWeq⟩ := seedFluxEven_read_representative P hχ hz hD j hj G hG
  have hReduced : IntegrableOn reduced (Ioc 0 D.rim) := by
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc]
    apply ((seedFluxEven_skew_integrable hT hW).mono_set Ioo_subset_Icc_self).congr_fun
      _ measurableSet_Ioo
    intro r hr
    have hNear : ∀ᶠ s in 𝓝 r, s ∈ Ioo 0 D.rim := Ioo_mem_nhds hr.1 hr.2
    have hTnear : T =ᶠ[𝓝 r] seedFluxEvenRead D a H :=
      hNear.mono fun s hs => hTeq (Ioo_subset_Ioc_self hs)
    have hWnear : W =ᶠ[𝓝 r] seedFluxEvenRead D a G :=
      hNear.mono fun s hs => hWeq (Ioo_subset_Ioc_self hs)
    dsimp only [reduced, seedFluxEvenSkew]
    rw [hTnear.eq_of_nhds, hWnear.eq_of_nhds, hTnear.deriv_eq, hWnear.deriv_eq]
  have hDeriv {r : ℝ} (hr : r ∈ Ioc 0 D.rim) :
      HasDerivAt (seedFluxEvenBoundary D a H G) (raw r - reduced r) r :=
    P.seedFluxEven_boundary_hasDerivAt hχ hz hD j hj H G hH hG hr
  have hRawI := (intervalIntegrable_iff_integrableOn_Ioc_of_le P.rim_pos.le).2 hRaw
  have hReducedI := (intervalIntegrable_iff_integrableOn_Ioc_of_le P.rim_pos.le).2 hReduced
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto P.rim_pos
    (fun _ hr => hDeriv (Ioo_subset_Ioc_self hr)) (hRawI.sub hReducedI)
    (P.seedFluxEven_boundary_tip hχ hz hD j hj H G hH hG hH₀ hG₀)
    ((hDeriv ⟨P.rim_pos, le_rfl⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [intervalIntegral.integral_sub hRawI hReducedI,
    intervalIntegral.integral_of_le P.rim_pos.le, intervalIntegral.integral_of_le P.rim_pos.le,
    sub_zero] at hFTC
  exact ⟨hRaw, hReduced, hFTC⟩

end QG.Scalar.Laboratory
