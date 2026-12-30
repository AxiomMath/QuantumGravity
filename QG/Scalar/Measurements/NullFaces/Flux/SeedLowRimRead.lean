import QG.Scalar.Measurements.NullFaces.Flux.SeedLowRimOrbit
import QG.Scalar.Measurements.NullFaces.Charts.SeedLowFaceInverse
import QG.Scalar.Measurements.NullFaces.Charts.SeedDipoleLimit

/-! The literal low cut transforms equal the normalized local reads. -/

noncomputable section

open Filter Matrix MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param Duo Harmonics ModeIndex angular movePoints Dlow polarA dot2)
open QG.Canonical.Null
open scoped ContDiff Interval Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private SeedDiamondRawInputs.lowFace_coefficients from QG.Scalar.Measurements.NullFaces.Charts.SeedLowFaceInverse
open private seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open scoped Matrix

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b B : ℝ} {χ : Test} {θ : Param}

/-- Only interior derivatives enter the integral of the literal read. -/
private theorem lowRim_read_eq {R r : ℝ} (hr : r ∈ Ioc 0 R) {f y Z N : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 R)) (hZ : ∀ s ∈ Icc 0 R, ContDiffAt ℝ 2 Z s)
    (hAgree : EqOn y Z (Ioc 0 R)) (hN₀ : N 0 = 0)
    (hN : ContinuousOn N (Icc 0 R))
    (hNd : ∀ s ∈ Ioc 0 R, HasDerivAt N (2 * (f s * deriv Z s)) s) :
    Dlow f y r = Z r - N r / f r := by
  have hSub : Icc 0 r ⊆ Icc 0 R := Icc_subset_Icc_right hr.2
  have hIntegrand : ContinuousOn (fun s => f s * deriv Z s) (Icc 0 r) :=
    (hf.mono hSub).mul (fun s hs =>
      ((hZ s (hSub hs)).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt)
  have hIntegral := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1.le (hN.mono hSub)
    (fun s hs => hNd s ⟨hs.1,hs.2.le.trans hr.2⟩)
    ((continuousOn_const.mul hIntegrand).intervalIntegrable_of_Icc hr.1.le)
  rw [intervalIntegral.integral_const_mul,hN₀,sub_zero] at hIntegral
  have hChange : (∫ s in (0 : ℝ)..r, f s * deriv y s) = ∫ s in (0 : ℝ)..r, f s * deriv Z s := by
    apply intervalIntegral.integral_congr_Ioo_of_le hr.1.le
    intro s hs
    have hGerm : y =ᶠ[𝓝 s] Z := Filter.Eventually.mono (Ioo_mem_nhds hs.1 hs.2) fun t ht =>
      hAgree ⟨ht.1,ht.2.le.trans hr.2⟩
    exact congrArg (f s * ·) hGerm.deriv_eq
  unfold Dlow
  rw [hAgree hr,hChange,← hIntegral]
  ring

private theorem lowRim_read_div (f y : ℝ → ℝ) (h r : ℝ) :
    Dlow f (fun s => y s / h) r = Dlow f y r / h := by
  unfold Dlow
  simp_rw [deriv_div_const, ← mul_div_assoc, intervalIntegral.integral_div]
  ring

private theorem SeedDiamondRawInputs.lowRim_scalarCoefficients
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ r ∈ Icc 0 D.rim, ContDiffAt ℝ ∞ (φr D) r ∧ ContDiffAt ℝ ∞ (fun s => s * φu D s) r := by
  intro D r hr
  obtain ⟨hu,hf⟩ := seedUpper_sliceSmooth (P.open_u.prod P.open_s) P.fields.smooth.2.2
  have hNear := (P.open_u.prod P.open_s).mem_nhds
    (show (0,r) ∈ P.U ×ˢ P.S from ⟨P.zero_u,P.arc hr⟩)
  have hLine : ContDiffAt ℝ ∞ (fun s : ℝ => ((0 : ℝ),s)) r := contDiffAt_const.prodMk contDiffAt_id
  exact ⟨(hf.contDiffAt hNear).comp r hLine,contDiffAt_id.mul ((hu.contDiffAt hNear).comp r hLine)⟩

private theorem SeedDiamondRawInputs.lowRim_pivot_continuous
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    Strict D B true →
    (∀ r ∈ Icc 0 D.rim, φr D r ≠ 0) ∧
      ContinuousOn (fun s => -lowW D s / c₁ D s) (Icc 0 D.rim) := by
  intro D hStrict
  let F := φr D
  let f (s : ℝ) := -lowW D s / c₁ D s
  have hF r hr := (P.lowRim_scalarCoefficients hχ hz r hr).1
  have h0 : 0 ∈ Icc 0 D.rim := ⟨le_rfl,P.rim_pos.le⟩
  have hUpper : ∀ᶠ r : ℝ in 𝓝 0, r ≤ D.rim := Iic_mem_nhds P.rim_pos
  have hPos : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioc 0 D.rim :=
    (show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).and
      (hUpper.filter_mono nhdsWithin_le_nhds)
  have hBound (r : ℝ) (hr : r ∈ Ioc 0 D.rim) : B⁻¹ ≤ |F r| :=
    ((hStrict.2 r hr).1 (by decide)).2.1
  have hB₀ : B⁻¹ ≤ |F 0| := by
    have hLim : Tendsto (fun r => |F r|) (𝓝[>] (0 : ℝ)) (𝓝 |F 0|) :=
      (hF 0 h0).continuousAt.abs.tendsto.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hLim (hPos.mono hBound)
  have hF0 : F 0 ≠ 0 :=
    abs_pos.mp ((inv_pos.mpr (zero_lt_one.trans_le hStrict.1)).trans_le hB₀)
  refine ⟨fun r hr => ?_,fun r hr => ?_⟩
  · rcases hr.1.eq_or_lt with he | hpos
    · subst r
      exact hF0
    · exact abs_pos.mp ((inv_pos.mpr (zero_lt_one.trans_le hStrict.1)).trans_le (hBound r ⟨hpos,hr.2⟩))
  · rcases hr.1.eq_or_lt with he | hpos
    · subst r
      have hF₂ : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hW := P.realize_dipole_tip_limit hχ hz
        have hPow : Tendsto (fun s : ℝ => s^3) (𝓝[>] 0) (𝓝 (0^3)) :=
          (continuous_id.pow 3).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hT := (hW.neg.mul hPow).div
          ((hF 0 h0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hF0
        have hEq : (fun s : ℝ => -(lowW D s / s^5)*s^3/F s) =ᶠ[𝓝[>] 0] f :=
          hPos.mono fun s hs => by
            dsimp only [f, c₁,F]
            by_cases h : φr D s = 0
            · simp [h]
            field_simp [h,hs.1.ne']
        simpa only [zero_pow (by decide : 3 ≠ 0),mul_zero,zero_div] using hT.congr' hEq
      have hRight : ContinuousWithinAt f (Ioi 0) 0 := by
        change Tendsto f _ (𝓝 (f 0))
        simpa only [f,c₁,zero_pow (by decide : 2 ≠ 0),zero_mul,div_zero] using hF₂
      exact (continuousWithinAt_Ioi_iff_Ici.mp hRight).mono Icc_subset_Ici_self
    · obtain ⟨_,hC,hW⟩ := SeedDiamondRawInputs.lowFace_coefficients P hχ hz hStrict r ⟨hpos,hr.2⟩
      exact (hW.1.neg.div hC.1 hC.2).continuousAt.continuousWithinAt

private theorem lowRim_dipole_second_derivative {s : ℝ} {C G W N₁ N₂ Z Q : ℝ → ℝ} {m : ℝ}
    (hC : HasDerivAt C (deriv C s) s) (hG : HasDerivAt G (deriv G s) s) (hc : C s ≠ 0)
    (hW : HasDerivAt W (C s * deriv G s - deriv C s * G s + m * C s^2) s)
    (hN₁ : HasDerivAt N₁ (2 * C s * deriv Z s) s)
    (hN₂ : HasDerivAt N₂ (2 * G s * deriv Z s - m * N₁ s) s)
    (hZ : HasDerivAt Z (deriv Z s) s)
    (hQ : Q =ᶠ[𝓝 s] fun t => N₁ t / C t) :
    let f (t : ℝ) := -W t / C t
    HasDerivAt (fun t => N₂ t - (f t + G t)*Q t)
      (2 * (f s * deriv (fun t => Z t - Q t) s)) s := by
  intro f
  have hf : HasDerivAt f _ s := hW.neg.fun_div hC hc
  have hQ' := (hN₁.fun_div hC hc).congr_of_eventuallyEq hQ
  have hX : deriv (fun t => Z t - Q t) s = _ := (hZ.sub hQ').deriv
  apply (hN₂.sub ((hf.add hG).fun_mul hQ')).congr_deriv
  rw [hX,hQ.eq_of_nhds]
  dsimp only [f,Pi.add_apply,Pi.neg_apply]
  field_simp [hc]
  ring

private theorem lowRim_dipole_matrix (D : Diamond e b z) (r : ℝ) :
    let C := c₁ D r
    let G := r * φu D r
    let W := lowW D r
    polarM D 2 r = !![C^2,W+C*G; C*G-W,G^2] ∧ polarB D 2 r = !![0,0; C,G] := by
  intro C G W
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [polarM,polarC,polarG,polarA,dot2,Fin.sum_univ_two,C,c₁,G,W,lowW,pow_two] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [polarB,polarC,polarG,polarA,C,c₁,G]
    ring

private theorem lowRim_dipole_isUnit (D : Diamond e b z) (r : ℝ) (hw : lowW D r ≠ 0) :
    IsUnit (polarM D 2 r).det := by
  have hDet : (polarM D 2 r).det = (lowW D r)^2 := by
    rw [(lowRim_dipole_matrix D r).1]
    simp [Matrix.det_fin_two]
    ring
  rw [hDet]
  exact (pow_ne_zero 2 hw).isUnit

private theorem lowRim_dipole_read_algebra (D : Diamond e b z) (r : ℝ)
    (hc : c₁ D r ≠ 0) (hw : lowW D r ≠ 0) (N : Duo) (Z : ℝ) :
    let C := c₁ D r
    let G := r * φu D r
    let f := -lowW D r / C
    Z - N 0 / C - (N 1 - (f+G)*(N 0 / C))/f =
      Z - (polarB D 2 r *ᵥ ((polarM D 2 r)⁻¹ *ᵥ N)) 1 := by
  intro C G f
  let W := lowW D r
  let t := (polarM D 2 r)⁻¹ *ᵥ N
  have hEq : polarM D 2 r *ᵥ t = N := by
    change polarM D 2 r *ᵥ ((polarM D 2 r)⁻¹ *ᵥ N) = N
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (lowRim_dipole_isUnit D r hw),Matrix.one_mulVec]
  obtain ⟨hM,hB⟩ := lowRim_dipole_matrix D r
  rw [hM] at hEq
  have hN₁ : N 0 = C^2*t 0 + (W+C*G)*t 1 := by
    simpa [C,G,W,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using (congrFun hEq (0 : Fin 2)).symm
  have hN₂ : N 1 = (C*G-W)*t 0 + G^2*t 1 := by
    simpa [C,G,W,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using (congrFun hEq (1 : Fin 2)).symm
  change Z - N 0 / C - (N 1 - (f+G)*(N 0 / C))/f = Z - (polarB D 2 r *ᵥ t) 1
  rw [hN₁,hN₂,hB]
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.of_apply]
  change Z - (C^2*t 0+(W+C*G)*t 1)/C -
    (((C*G-W)*t 0+G^2*t 1)-(-W/C+G)*((C^2*t 0+(W+C*G)*t 1)/C))/(-W/C) =
    Z - (C*t 0 + G*t 1)
  field_simp [hc,hw,C,W]
  ring

/-- Identify both original scalar cut reads with the transforms of the
normalized primitive at any positive cut of a strict seed face. -/
theorem SeedDiamondRawInputs.lowFace_read_eq_primitive
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    Strict D B true →
    ∀ (H : Harmonics) (v : Source) (j : ModeIndex), j.degree < 2 →
      ∀ {Y : ℝ → Duo}, (∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m Y r) →
        (∀ r ∈ Ioc 0 D.rim, Y =ᶠ[𝓝 r] rawEven D H v j) →
        ∀ {r : ℝ}, r ∈ Ioc 0 D.rim →
        let y (s : ℝ) := rawEven D H v j s 1 / Real.sqrt c.hbar
        let N := seedPolarMomentum D (angular j) Y r
        (if j.degree = 0 then Dlow (fun s => s*φu D s) y r
          else Dlow (fun s => -lowW D s/c₁ D s) (Dlow (c₁ D) y) r) =
          (if j.degree = 0 then rawEven D H v j r 1 - N 1 / (r*φu D r)
          else (rawEven D H v j r - polarB D (angular j) r *ᵥ ((polarM D (angular j) r)⁻¹ *ᵥ N)) 1) /
            Real.sqrt c.hbar := by
  intro D hStrict H v j hj Y hYC hAgree r hr y N_at_r
  let a := angular j
  let G (s : ℝ) := s*φu D s
  let C := c₁ D
  let W := lowW D
  let m (s : ℝ) := D.k (0,s)/s^2
  let Z (s : ℝ) := Y s 1
  let y₀ (s : ℝ) := rawEven D H v j s 1
  let K := seedPolarFirstCore D a Y
  let N := seedPolarMomentum D a Y
  let N₁ (s : ℝ) := N s 0
  let N₂ (s : ℝ) := N s 1
  obtain ⟨hK,hNs,hN0,_,hNd⟩ := P.physicalPolarMomentum hχ hz a Y hYC
  have hN₁0 : N₁ 0 = 0 := congrFun hN0 0
  have hN₂0 : N₂ 0 = 0 := congrFun hN0 1
  have hN₁C : ContinuousOn N₁ (Icc 0 D.rim) :=
    fun s hs => ((contDiffAt_pi.mp (hNs s hs 0)) 0).continuousAt.continuousWithinAt
  have hN₂C : ContinuousOn N₂ (Icc 0 D.rim) :=
    fun s hs => ((contDiffAt_pi.mp (hNs s hs 0)) 1).continuousAt.continuousWithinAt
  have hZ (s : ℝ) (hs : s ∈ Icc 0 D.rim) (n : ℕ) : ContDiffAt ℝ n Z s :=
    (contDiffAt_pi.mp (hYC s hs n)) 1
  have hZs (s : ℝ) (hs : s ∈ Ioc 0 D.rim) : deriv Y s 1 = deriv Z s :=
    ((hasDerivAt_pi.mp ((hYC s (Ioc_subset_Icc_self hs) 1).differentiableAt_one.hasDerivAt)) 1).deriv.symm
  have hY : EqOn y₀ Z (Ioc 0 D.rim) := fun s hs =>
    congrFun (hAgree s hs).eq_of_nhds.symm 1
  have hG (s : ℝ) (hs : s ∈ Icc 0 D.rim) : ContDiffAt ℝ ∞ G s :=
    (P.lowRim_scalarCoefficients hχ hz s hs).2
  by_cases hMono : j.degree = 0
  · simp only [ite_eq_left hMono]
    have ha : a = 0 := by simp [a,angular,hMono]
    have hN₁ : ∀ s, N₁ s = 0 := by
      intro s
      change s^2 * seedPolarFirstCore D a Y s = 0
      simp [ha,seedPolarFirstCore,seedTraceRadiusMean,flatFaceRayMean,seedPolarFirstForce,polarA]
    have hN₂ (s : ℝ) (hs : s ∈ Ioc 0 D.rim) : HasDerivAt N₂ (2 * (G s * deriv Z s)) s := by
      have h := hasDerivAt_pi.mp (hNd s hs) (1 : Fin 2)
      apply h.congr_deriv
      change (2 : ℝ) * ((polarB D a s).transpose.mulVec (deriv Y s)) 1 -
        ((polarJ D s).transpose.mulVec (N s)) 1 = _
      simp [polarB,polarG,polarJ,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
        show N s 0 = 0 from hN₁ s,hZs s hs,G]
    change Dlow G (fun s => y₀ s / Real.sqrt c.hbar) r = (y₀ r - N₂ r / G r) / Real.sqrt c.hbar
    rw [lowRim_read_div, lowRim_read_eq hr (fun s hs => (hG s hs).continuousAt.continuousWithinAt)
      (fun s hs => hZ s hs 2) hY hN₂0 hN₂C hN₂, hY hr]
  · simp only [ite_eq_right hMono]
    have hd : j.degree = 1 := by omega
    have ha : a = 2 := by norm_num [a,angular,hd]
    have hN₁ (s : ℝ) (hs : s ∈ Ioc 0 D.rim) : HasDerivAt N₁ (2 * (C s * deriv Z s)) s := by
      have h := hasDerivAt_pi.mp (hNd s hs) (0 : Fin 2)
      apply h.congr_deriv
      change (2 : ℝ) * ((polarB D a s).transpose.mulVec (deriv Y s)) 0 -
        ((polarJ D s).transpose.mulVec (N s)) 0 = _
      norm_num [ha,polarB,polarG,polarC,polarJ,polarA,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
        hZs s hs,C,c₁]
      exact Or.inl (by ring)
    have hN₂ (s : ℝ) (hs : s ∈ Ioc 0 D.rim) :
        HasDerivAt N₂ (2 * (G s * deriv Z s) - m s * N₁ s) s := by
      have h := hasDerivAt_pi.mp (hNd s hs) (1 : Fin 2)
      simpa [polarB,polarG,polarJ,Matrix.mulVec,dotProduct,Fin.sum_univ_two,hZs s hs,G,m,N₁,
        mul_assoc] using h
    obtain ⟨hFnonzero,hf⟩ := SeedDiamondRawInputs.lowRim_pivot_continuous P hχ hz hStrict
    let Q (s : ℝ) := K s / φr D s
    let X (s : ℝ) := Z s - Q s
    let f (s : ℝ) := -W s / C s
    let T (s : ℝ) := N₂ s - (f s + G s)*Q s
    have hQ (s : ℝ) (hs : s ∈ Icc 0 D.rim) : ContDiffAt ℝ 2 Q s :=
      (hK s hs 2).div ((P.lowRim_scalarCoefficients hχ hz s hs).1.of_le (by simp)) (hFnonzero s hs)
    have hC (s : ℝ) (hs : s ∈ Icc 0 D.rim) : ContDiffAt ℝ ∞ C s :=
      (contDiffAt_id.pow 2).mul (P.lowRim_scalarCoefficients hχ hz s hs).1
    have hQEq (s : ℝ) (hs : s ≠ 0) (hF : φr D s ≠ 0) : Q s = N₁ s / C s := by
      change K s / φr D s = (s^2 * K s) / (s^2 * φr D s)
      field_simp [hs,hF]
    have hInner : EqOn (Dlow C y₀) X (Ioc 0 D.rim) := by
      intro s hs
      rw [lowRim_read_eq hs (fun t ht => (hC t ht).continuousAt.continuousWithinAt)
        (fun t ht => hZ t ht 2) hY hN₁0 hN₁C hN₁]
      change Z s - N₁ s / C s = Z s - Q s
      rw [hQEq s hs.1.ne' (hFnonzero s (Ioc_subset_Icc_self hs))]
    have hTC : ContinuousOn T (Icc 0 D.rim) := hN₂C.sub
      ((hf.add (fun s hs => (hG s hs).continuousAt.continuousWithinAt)).mul
        (fun s hs => (hQ s hs).continuousAt.continuousWithinAt))
    have hT0 : T 0 = 0 := by simp [T,f,C,c₁,G,hN₂0]
    have hTd (s : ℝ) (hs : s ∈ Ioc 0 D.rim) : HasDerivAt T (2 * (f s * deriv X s)) s := by
      have hs' := Ioc_subset_Icc_self hs
      have hF := hFnonzero s hs'
      have hc : C s ≠ 0 := mul_ne_zero (pow_ne_zero 2 hs.1.ne') hF
      have hQGerm : Q =ᶠ[𝓝 s] fun t => N₁ t / C t := by
        have hn := ((P.lowRim_scalarCoefficients hχ hz s hs').1.continuousAt.tendsto.eventually
          (isOpen_ne.mem_nhds hF))
        filter_upwards [isOpen_ne.mem_nhds hs.1.ne',hn] with t ht htF
        exact hQEq t ht htF
      have hPivot := P.realize_lowPolar_derivative hχ hz hs
      change HasDerivAt W (C s * deriv G s - deriv C s * G s + s^2 * D.k (0,s) * (φr D s)^2) s at hPivot
      have hPivot' : HasDerivAt W (C s * deriv G s - deriv C s * G s + m s * C s^2) s := by
        apply hPivot.congr_deriv
        dsimp only [m,C,c₁]
        field_simp [hs.1.ne']
      have hN₂' := hN₂ s hs
      have hN₁' : HasDerivAt N₁ (2 * C s * deriv Z s) s := by
        simpa only [mul_assoc] using hN₁ s hs
      have hN₂'' : HasDerivAt N₂ (2 * G s * deriv Z s - m s * N₁ s) s := by
        simpa only [mul_assoc] using hN₂'
      exact lowRim_dipole_second_derivative
        (((hC s hs').differentiableAt (by simp)).hasDerivAt)
        (((hG s hs').differentiableAt (by simp)).hasDerivAt) hc hPivot' hN₁' hN₂''
        ((hZ s hs' 1).differentiableAt_one.hasDerivAt) hQGerm
    have hCoeffs := SeedDiamondRawInputs.lowFace_coefficients P hχ hz hStrict r hr
    have hc : C r ≠ 0 := hCoeffs.2.1.2
    have hw : W r ≠ 0 := hCoeffs.2.2.2
    change Dlow f (Dlow C (fun s => y₀ s / Real.sqrt c.hbar)) r =
      (y₀ r - (polarB D a r *ᵥ ((polarM D a r)⁻¹ *ᵥ N r)) 1) / Real.sqrt c.hbar
    have hInnerNorm : Dlow C (fun s => y₀ s / Real.sqrt c.hbar) =
        fun s => Dlow C y₀ s / Real.sqrt c.hbar := funext (lowRim_read_div C y₀ _)
    rw [hInnerNorm,lowRim_read_div]
    rw [lowRim_read_eq hr hf (fun s hs => (hZ s hs 2).sub (hQ s hs)) hInner hT0 hTC hTd]
    change (Z r - Q r - (N₂ r - (f r+G r)*Q r)/f r) / Real.sqrt c.hbar = _
    rw [hQEq r hr.1.ne' (hFnonzero r (Ioc_subset_Icc_self hr)), hY hr, ha]
    exact congrArg (· / Real.sqrt c.hbar) (lowRim_dipole_read_algebra D r hc hw (N r) (Z r))

/-- The original scalar cut read vanishes at the upper rim for both low
degrees. The primitive and all projected rows use the original common move. -/
theorem SeedDiamondRawInputs.signedGreen_lowRimRead
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    Strict D B true →
    ∀ {J R A : Source}, completeIn D J → Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ (H : Harmonics) (j : ModeIndex), j.degree < 2 →
      ∀ {Y : ℝ → Duo}, (∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m Y r) →
        (∀ r ∈ Ioc 0 D.rim, Y =ᶠ[𝓝 r] rawEven D H v j) →
        let y (s : ℝ) := rawEven D H v j s 1 / Real.sqrt c.hbar
        (if j.degree = 0 then Dlow (fun s => s*φu D s) y D.rim
          else Dlow (fun s => -lowW D s/c₁ D s) (Dlow (c₁ D) y) D.rim) = 0 := by
  intro D hStrict J R A hJ hR hA ξ v hGauge hBondi H j hj Y hYC hAgree y
  let r := D.rim
  let a := angular j
  let G := r*φu D r
  let N := seedPolarMomentum D a Y r
  have hr : r ∈ Ioc 0 D.rim := ⟨P.rim_pos,le_rfl⟩
  have hRead := P.lowFace_read_eq_primitive hχ hz hStrict H v j hj hYC hAgree hr
  have hEq := P.signedGreen_lowMomentum_eq_primitive hχ hz hR hA hGauge hBondi H j hj hYC hAgree hr
  obtain ⟨q,hRaw,hLocal⟩ := P.signedGreen_lowRimOrbit hχ hz hJ hR hA hGauge hBondi H j hj
  have hN : N = polarM D a r *ᵥ q := hEq.symm.trans hLocal
  change (if j.degree = 0 then Dlow (fun s => s*φu D s) y r
      else Dlow (fun s => -lowW D s/c₁ D s) (Dlow (c₁ D) y) r) = 0
  rw [hRead]
  by_cases hMono : j.degree = 0
  · simp only [ite_eq_left hMono]
    change (rawEven D H v j r 1 - N 1 / G) / Real.sqrt c.hbar = 0
    have ha : a = 0 := by simp [a,angular,hMono]
    have hGr : G ≠ 0 := (SeedDiamondRawInputs.lowFace_coefficients P hχ hz hStrict r hr).1.2
    have hZ : rawEven D H v j r 1 = G * q 1 := by
      have h : rawEven D H v j r 1 = (polarB D a r *ᵥ q) 1 := congrFun hRaw 1
      simpa [ha,polarB,polarG,polarC,Matrix.mulVec,dotProduct,Fin.sum_univ_two,G] using h
    have hN₂ : N 1 = G^2 * q 1 := by
      have h := congrFun hN (1 : Fin 2)
      simpa [ha,polarM,polarG,polarC,polarW,polarA,Matrix.mulVec,dotProduct,dot2,
        Fin.sum_univ_two,G,pow_two] using h
    rw [hZ,hN₂]
    have hCancel : G * q 1 - G^2 * q 1 / G = 0 := by
      field_simp [hGr]
      ring
    rw [hCancel,zero_div]
  · simp only [ite_eq_right hMono]
    change ((rawEven D H v j r - polarB D a r *ᵥ ((polarM D a r)⁻¹ *ᵥ N)) 1) /
      Real.sqrt c.hbar = 0
    have hd : j.degree = 1 := by omega
    have ha : a = 2 := by norm_num [a,angular,hd]
    have hw := (SeedDiamondRawInputs.lowFace_coefficients P hχ hz hStrict r hr).2.2.2
    have hM : IsUnit (polarM D a r).det := by
      rw [ha]
      exact lowRim_dipole_isUnit D r hw
    have hInv : (polarM D a r)⁻¹ *ᵥ (polarM D a r *ᵥ q) = q := by
      rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hM,Matrix.one_mulVec]
    rw [hN,hInv,hRaw,sub_self]
    simp

end QG.Scalar.Laboratory
