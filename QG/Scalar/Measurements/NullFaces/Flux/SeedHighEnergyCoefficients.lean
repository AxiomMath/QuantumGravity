import QG.Scalar.Measurements.NullFaces.Flux.SeedEvenEnergyMean
import QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarCut

/-! Compact bounds for the normalized high-mode correction matrix. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param Block2 ModeIndex angular polarA dot2)
open QG.Canonical.Null
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private def highEnergy_A (c : Constants) (q : ℝ) : ℝ := Real.sqrt ((1-2*q)/c.gamma)

private def highEnergy_B (D : Diamond e b z) (p : ℝ × ℝ) : Block2 :=
  !![highEnergy_A c p.1,0; p.2 * φr D p.2/2,p.1 * φu D p.2]

private def highEnergy_W (D : Diamond e b z) (V : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ((1+p.1)*D.k (0,p.2)-3*p.1*V p.2)/c.gamma + p.1/4*V p.2*p.2^2*(φr D p.2)^2

private def highEnergy_M (D : Diamond e b z) (V : ℝ → ℝ) (p : ℝ × ℝ) : Block2 :=
  let u := p.2 * φr D p.2/2
  let g := p.1 * φu D p.2
  let w := highEnergy_W D V p
  !![p.2*((highEnergy_A c p.1)^2+u^2),w; 2*p.2*u*g-w,p.2*g^2]

private theorem highEnergy_a (j : ModeIndex) (hj : 2 ≤ j.degree) : 6 ≤ angular j := by
  have h : (2 : ℝ) ≤ j.degree := by exact_mod_cast hj
  unfold angular
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (j.degree : ℝ)+3 by positivity)]

private theorem highEnergy_q (j : ModeIndex) (hj : 2 ≤ j.degree) :
    (angular j)⁻¹ ∈ Icc (0 : ℝ) (1/6) := by
  have ha := highEnergy_a j hj
  exact ⟨inv_nonneg.mpr (by linarith),by simpa only [one_div] using
    (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 6) ha)⟩

private theorem highEnergy_A_pos {q : ℝ} (hq : q ∈ Icc (0 : ℝ) (1/6)) :
    0 < (1-2*q)/c.gamma :=
  div_pos (by have := hq.2; linarith) (QG.Geometry.gamma_pos c)

private theorem highEnergy_A_scale {a : ℝ} (ha : 6 ≤ a) :
    polarA c a = a * highEnergy_A c a⁻¹ := by
  have ha0 : 0 < a := by linarith
  have h : a * (a-2) / c.gamma = a^2 * ((1-2*a⁻¹)/c.gamma) := by
    field_simp [ha0.ne', (QG.Geometry.gamma_pos c).ne']
  rw [polarA,h,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha0.le,highEnergy_A]

private theorem highEnergy_factor (D : Diamond e b z) {V : ℝ → ℝ} {a r : ℝ}
    (ha : 6 ≤ a) (hV : D.V (0,r) = r * V r) :
    polarB D a r = (a*r) • highEnergy_B D (a⁻¹,r) ∧
      polarM D a r = (a^2*r) • highEnergy_M D V (a⁻¹,r) := by
  have ha0 : a ≠ 0 := by linarith
  have hW : polarW D a r = (a^2*r) * highEnergy_W D V (a⁻¹,r) := by
    unfold polarW highEnergy_W
    rw [hV]
    dsimp only
    field_simp [ha0, (QG.Geometry.gamma_pos c).ne']
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [polarB,polarC,polarG,highEnergy_B,highEnergy_A_scale (c := c) ha,smul_eq_mul] <;>
      field_simp [ha0]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [polarM,polarC,polarG,dot2,Fin.sum_univ_two,highEnergy_M,hW,
        highEnergy_A_scale (c := c) ha,smul_eq_mul] <;> field_simp [ha0]

private theorem highEnergy_inverse_smul {M : Block2} {d : ℝ} (hd : d ≠ 0) :
    (d • M)⁻¹ = d⁻¹ • M⁻¹ := by
  rw [Matrix.inv_def,Matrix.inv_def,Matrix.det_smul,Matrix.adjugate_smul,Fintype.card_fin]
  rw [Ring.inverse_eq_inv,Ring.inverse_eq_inv,mul_inv,smul_smul,smul_smul]
  norm_num
  congr 1
  field_simp [hd]

private theorem highEnergy_matrix_contDiffAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ∞ω} {p : X} {F : X → Block2} :
    ContDiffAt ℝ n F p ↔ ∀ i j, ContDiffAt ℝ n (fun q => F q i j) p := by
  let E : Block2 ≃L[ℝ] (Fin 2 → Fin 2 → ℝ) :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.symm
  exact E.comp_contDiffAt_iff.symm.trans (contDiffAt_pi.trans (forall_congr' fun _ => contDiffAt_pi))

private theorem highEnergy_smooth (D : Diamond e b z) {V : ℝ → ℝ} {p : ℝ × ℝ}
    (hq : p.1 ∈ Icc (0 : ℝ) (1/6)) (hV : ContDiffAt ℝ 2 V p.2)
    (hR : ContDiffAt ℝ 2 (φr D) p.2) (hU : ContDiffAt ℝ 2 (φu D) p.2)
    (hk : ContDiffAt ℝ 2 (fun s => D.k (0,s)) p.2) :
    ContDiffAt ℝ 2 (highEnergy_B D) p ∧ ContDiffAt ℝ 2 (highEnergy_M D V) p := by
  have hfst : ContDiffAt ℝ 2 (Prod.fst : ℝ × ℝ → ℝ) p := contDiffAt_fst
  have hsnd : ContDiffAt ℝ 2 (Prod.snd : ℝ × ℝ → ℝ) p := contDiffAt_snd
  have hA : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => highEnergy_A c p.1) p := by
    unfold highEnergy_A
    exact ((contDiffAt_const.sub (contDiffAt_const.mul hfst)).div_const _).sqrt
      (highEnergy_A_pos (c := c) hq).ne'
  have hR' := hR.comp p hsnd
  have hU' := hU.comp p hsnd
  have hk' := hk.comp p hsnd
  have hV' := hV.comp p hsnd
  have hu := (hsnd.mul hR').div_const 2
  have hg := hfst.mul hU'
  have hw : ContDiffAt ℝ 2 (highEnergy_W D V) p := by
    unfold highEnergy_W
    exact ((((contDiffAt_const.add hfst).mul hk').sub
        (((contDiffAt_const (c := (3 : ℝ))).mul hfst).mul hV')).div_const _).add
      ((((hfst.div_const 4).mul hV').mul (hsnd.pow 2)).mul (hR'.pow 2))
  constructor
  · apply highEnergy_matrix_contDiffAt.mpr
    intro i j
    fin_cases i <;> fin_cases j
    · exact hA
    · exact contDiffAt_const
    · exact hu
    · exact hg
  · apply highEnergy_matrix_contDiffAt.mpr
    intro i j
    fin_cases i <;> fin_cases j
    · exact hsnd.mul ((hA.pow 2).add (hu.pow 2))
    · exact hw
    · exact ((((contDiffAt_const (c := (2 : ℝ))).mul hsnd).mul hu).mul hg).sub hw
    · exact hsnd.mul (hg.pow 2)

/-- The physical high correction is the normalized `C¹` matrix multiplied by the inverse eigenvalue. -/
theorem SeedDiamondRawInputs.highEnergy_correction (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    FacePolarCertified D → ∃ L : ℝ, 1 ≤ L ∧
      ∀ j, 2 ≤ j.degree → ∃ G : ℝ → Block2,
        (∀ r ∈ Icc 0 D.rim, ContDiffAt ℝ 1 G r ∧ ‖G r‖ ≤ L ∧ ‖deriv G r‖ ≤ L) ∧
        EqOn (fun r => polarB D (angular j) r * (polarM D (angular j) r)⁻¹)
          (fun r => (angular j)⁻¹ • G r) (Ioc 0 D.rim) := by
  intro D hD
  have hS₀ := P.arc (show (0 : ℝ) ∈ Icc 0 P.rim from ⟨le_rfl,P.rim_pos.le⟩)
  have hSmooth : ContDiffOn ℝ 4 (fun a : QG.ScalarModel.Null.QuotientPoint => ((0 : ℝ),D.V a)) (P.U ×ˢ P.S) :=
    contDiffOn_const.prodMk (P.fields.smooth.2.1.of_le (by simp))
  obtain ⟨V₀,hV₀,hFactor⟩ := faceWardChartRadius_factor P.open_u P.open_s P.convex_s hS₀
    hSmooth (fun u hu => (P.fields.vertex u hu).2.2.2.2)
  let V (r : ℝ) := V₀ (0,r)
  have hV (r : ℝ) (hr : r ∈ Icc 0 D.rim) : ContDiffAt ℝ 2 V r := by
    have hNear := (P.open_u.prod P.open_s).mem_nhds
      (show (0,r) ∈ P.U ×ˢ P.S from ⟨P.zero_u,P.arc hr⟩)
    exact ((hV₀.contDiffAt hNear).comp r (contDiffAt_const.prodMk contDiffAt_id)).of_le (by norm_num)
  have hScale (r : ℝ) (hr : r ∈ Icc 0 D.rim) : D.V (0,r) = r * V r :=
    hFactor (0,r) ⟨P.zero_u,P.arc hr⟩
  let I : Set (ℝ × ℝ) := Icc 0 (1/6) ×ˢ Icc 0 D.rim
  let M := highEnergy_M D V
  let B := highEnergy_B D
  let d : ℝ := (1/(3*c.gamma))^2
  have hd : 0 < d := by dsimp [d]; positivity [QG.Geometry.gamma_pos c]
  let A := I ∩ (fun p => (M p).det) ⁻¹' Ici d
  have hBM (p : ℝ × ℝ) (hp : p ∈ I) : ContDiffAt ℝ 2 B p ∧ ContDiffAt ℝ 2 M p := by
    obtain ⟨hR,hU,hK,_⟩ := P.evenEnergy_coefficients hχ hz p.2 hp.2
    exact highEnergy_smooth D hp.1 (hV _ hp.2) (hR.of_le (by simp)) (hU.of_le (by simp)) (hK.of_le (by simp))
  have hMc : ContinuousOn (fun p => (M p).det) I := fun p hp =>
    (continuous_id.matrix_det.continuousAt.comp (hBM p hp).2.continuousAt).continuousWithinAt
  have hAc : IsCompact A :=
    hMc.upperSemicontinuousOn.isCompact_inter_preimage_Ici (isCompact_Icc.prod isCompact_Icc) d
  have hLower (j : ModeIndex) (hj : 2 ≤ j.degree) (r : ℝ) (hr : r ∈ Icc 0 D.rim) :
      ((angular j)⁻¹,r) ∈ A := by
    let a := angular j
    let q := a⁻¹
    have hq := highEnergy_q j hj
    have ha := highEnergy_a j hj
    have ha0 : 0 < a := by linarith
    have hPoint (s : ℝ) (hs : s ∈ Ioc 0 D.rim) : d ≤ (M (q,s)).det := by
      have hdet := (hD.det hs j hj).1
      have hSc := (highEnergy_factor D ha (hScale s (Ioc_subset_Icc_self hs))).2
      rw [hSc,Matrix.det_smul,Fintype.card_fin,highEnergy_A_scale (c := c) ha] at hdet
      have hPos : 0 < (a^2*s)^2 := by positivity [hs.1]
      have hRewrite : (a * highEnergy_A c q)^4 * s^2 / 4 =
          (a^2*s)^2 * ((highEnergy_A c q)^4/4) := by ring
      rw [hRewrite] at hdet
      have hCert := (mul_le_mul_iff_right₀ hPos).mp hdet
      have hsqrt : (highEnergy_A c q)^2 = (1-2*q)/c.gamma :=
        Real.sq_sqrt (highEnergy_A_pos (c := c) hq).le
      have hq' : q ≤ 1/6 := hq.2
      have hMargin : 2/(3*c.gamma) ≤ (highEnergy_A c q)^2 := by
        rw [hsqrt,show 2/(3*c.gamma) = (2/3)/c.gamma by ring]
        exact div_le_div_of_nonneg_right (by linarith) (QG.Geometry.gamma_pos c).le
      have hMargin' := pow_le_pow_left₀ (by positivity [QG.Geometry.gamma_pos c] : 0 ≤ 2/(3*c.gamma)) hMargin 2
      have hBound : d ≤ (highEnergy_A c q)^4/4 := by
        rw [show d = (2/(3*c.gamma))^2/4 by dsimp [d]; ring]
        exact div_le_div_of_nonneg_right (by simpa only [← pow_mul] using hMargin') (by norm_num)
      exact hBound.trans hCert
    refine ⟨⟨hq,hr⟩,?_⟩
    rcases hr.1.eq_or_lt with hr₀ | hr₀
    · subst r
      have hNear : ∀ᶠ (s : ℝ) in 𝓝[>] 0, s ∈ Ioo 0 D.rim := Ioo_mem_nhdsGT P.rim_pos
      have hmem : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioc 0 D.rim :=
        hNear.mono (fun s hs => ⟨hs.1,hs.2.le⟩)
      have hAt := (hBM (q,0) ⟨hq,⟨le_rfl,P.rim_pos.le⟩⟩).2.continuousAt
      have hdet := (continuous_id.matrix_det.continuousAt.comp hAt).comp
        (continuousAt_const.prodMk continuousAt_id)
      exact le_of_tendsto_of_tendsto tendsto_const_nhds
        (hdet.tendsto.mono_left nhdsWithin_le_nhds) (hmem.mono hPoint)
    · exact hPoint r ⟨hr₀,hr.2⟩
  let g (p : ℝ × ℝ) := B p * (M p)⁻¹
  have hg (p : ℝ × ℝ) (hp : p ∈ A) : ContDiffAt ℝ 2 g p := by
    obtain ⟨hB,hM⟩ := hBM p hp.1
    have hUnit : IsUnit (M p) := (Matrix.isUnit_iff_isUnit_det (M p)).mpr
      (isUnit_iff_ne_zero.mpr (hd.trans_le hp.2).ne')
    have hInv : ContDiffAt ℝ 2 (fun p => (M p)⁻¹) p := by
      simp_rw [Matrix.nonsing_inv_eq_ringInverse]
      have h := contDiffAt_ringInverse (𝕜 := ℝ) (n := 2) hUnit.unit
      rw [hUnit.unit_spec] at h
      exact h.comp p hM
    exact hB.mul hInv
  obtain ⟨L₀,hL₀,hg₀⟩ := seedEvenEnergy_compact_bound hAc
    (fun p hp => (hg p hp).continuousAt.continuousWithinAt)
  obtain ⟨L₁,hL₁,hg₁⟩ := seedEvenEnergy_compact_bound hAc
    (f := fun p => fderiv ℝ g p (0,1))
    (fun p hp => ((hg p hp).fderiv_right (m := 1) (by norm_num) |>.clm_apply contDiffAt_const).continuousAt.continuousWithinAt)
  refine ⟨max L₀ L₁,hL₀.trans (le_max_left _ _),?_⟩
  intro j hj
  let a := angular j
  let q := a⁻¹
  have ha := highEnergy_a j hj
  have ha0 : a ≠ 0 := by linarith
  refine ⟨fun r => g (q,r),?_,?_⟩
  · intro r hr
    have hp := hLower j hj r hr
    have hLine := (hasDerivAt_const r q).prodMk (hasDerivAt_id' r)
    have hDer := ((hg (q,r) hp).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r hLine
    exact ⟨((hg (q,r) hp).comp r (contDiffAt_const.prodMk contDiffAt_id)).of_le (by norm_num),
      (hg₀ _ hp).trans (le_max_left _ _),hDer.deriv ▸ (hg₁ _ hp).trans (le_max_right _ _)⟩
  · intro r hr
    change polarB D (angular j) r * (polarM D (angular j) r)⁻¹ = q • g (q,r)
    obtain ⟨hB,hM⟩ := highEnergy_factor D ha (hScale r (Ioc_subset_Icc_self hr))
    rw [hB,hM,highEnergy_inverse_smul (by positivity [hr.1,sq_pos_of_ne_zero ha0]),
      Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    have hCoef : (a*r)*(a^2*r)⁻¹ = q := by dsimp only [q]; field_simp [ha0,hr.1.ne']
    rw [hCoef]

end QG.Scalar.Laboratory
