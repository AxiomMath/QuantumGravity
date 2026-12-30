import QG.Scalar.Measurements.NullFaces.Flux.SeedHighEnergyCoefficients

/-! Uniform radius derivatives of the normalized high-mode polar correction. -/

noncomputable section

open Filter Matrix MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param Block2 ModeIndex angular polarA)
open QG.Canonical.Null
open QG.Scalar.Laboratory (SeedDiamondRawInputs FacePolarCertified seedTraceRadiusMean
  seedEvenEnergy_mean_jet flatFaceRayMean_eq_integral)
open scoped ContDiff Topology Interval Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open private highEnergy_A highEnergy_B highEnergy_W highEnergy_M highEnergy_a highEnergy_q
  highEnergy_A_pos highEnergy_A_scale highEnergy_factor highEnergy_inverse_smul
  highEnergy_matrix_contDiffAt from QG.Scalar.Measurements.NullFaces.Flux.SeedHighEnergyCoefficients

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {z : Label} {b : ℝ}

private theorem flightPolar_matrix_smooth (D : Diamond e b z) {V : ℝ → ℝ} {p : ℝ × ℝ}
    (hq : p.1 ∈ Icc (0 : ℝ) (1/6)) (hV : ContDiffAt ℝ 6 V p.2)
    (hR : ContDiffAt ℝ 6 (φr D) p.2) (hU : ContDiffAt ℝ 6 (φu D) p.2)
    (hk : ContDiffAt ℝ 6 (fun s => D.k (0,s)) p.2) :
    ContDiffAt ℝ 6 (highEnergy_B D) p ∧ ContDiffAt ℝ 6 (highEnergy_M D V) p := by
  have hfst : ContDiffAt ℝ 6 (Prod.fst : ℝ × ℝ → ℝ) p := contDiffAt_fst
  have hsnd : ContDiffAt ℝ 6 (Prod.snd : ℝ × ℝ → ℝ) p := contDiffAt_snd
  have hA : ContDiffAt ℝ 6 (fun p : ℝ × ℝ => highEnergy_A c p.1) p := by
    unfold highEnergy_A
    exact ((contDiffAt_const.sub (contDiffAt_const.mul hfst)).div_const _).sqrt
      (highEnergy_A_pos (c := c) hq).ne'
  have hR' := hR.comp p hsnd
  have hU' := hU.comp p hsnd
  have hk' := hk.comp p hsnd
  have hV' := hV.comp p hsnd
  have hu := (hsnd.mul hR').div_const 2
  have hg := hfst.mul hU'
  have hw : ContDiffAt ℝ 6 (highEnergy_W D V) p := by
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

private theorem flightPolar_slice {g : ℝ × ℝ → ℝ} {q r : ℝ} {m : ℕ}
    (hg : ContDiffAt ℝ m g (q,r)) :
    iteratedDeriv m (fun t => g (q,t)) r =
      iteratedFDeriv ℝ m g (q,r) (fun _ => (0,1)) := by
  let L := ContinuousLinearMap.inr ℝ ℝ ℝ
  let v : ℝ × ℝ := (q,0)
  let f (p : ℝ × ℝ) := g (p + v)
  have hPoint : L r + v = (q,r) := by simp [L,v]
  have hf : ContDiffAt ℝ m f (L r) := by
    rw [← hPoint] at hg
    exact hg.comp (L r) (contDiffAt_id.add contDiffAt_const)
  obtain ⟨U,hU,hr,hFU⟩ := hf.contDiffOn' le_rfl (by simp)
  rw [insert_eq_of_mem (mem_univ (L r)),univ_inter] at hFU
  have hDiff : UniqueDiffOn ℝ (L ⁻¹' U) := (hU.preimage L.continuous).uniqueDiffOn
  have hDeriv := L.iteratedFDerivWithin_comp_right hFU hU.uniqueDiffOn hDiff hr (i := m) le_rfl
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hDiff (hf.comp r L.contDiff.contDiffAt) hr,
    iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn hf hr] at hDeriv
  have hLine : (fun t => g (q,t)) = f ∘ L := by
    funext t
    simp [f,L,v]
  rw [iteratedDeriv_eq_iteratedFDeriv,hLine,hDeriv,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change iteratedFDeriv ℝ m (fun p => g (p + v)) (L r) (fun _ => L 1) = _
  rw [iteratedFDeriv_comp_add_right,hPoint]
  rfl

/-- The normalized high-mode correction extends to the closed radius interval
with uniform entrywise bounds through the sixth derivative. -/
theorem flight_polar_correction {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    FacePolarCertified D → ∃ L ≥ (0:ℝ), ∀ j, 2 ≤ j.degree → ∃ G : ℝ → Block2,
      (∀ r ∈ Icc 0 D.rim, ∀ i k, ContDiffAt ℝ 6 (fun s => G s i k) r ∧
        ∀ m : ℕ, m ≤ 6 → |iteratedDeriv m (fun s => G s i k) r| ≤ L) ∧
      EqOn (fun r => polarB D (angular j) r * (polarM D (angular j) r)⁻¹)
        (fun r => (angular j)⁻¹ • G r) (Ioc 0 D.rim) := by
  intro D hD
  let f (r : ℝ) := D.V (0,r)
  let V := seedTraceRadiusMean 0 (deriv f)
  have hf (r : ℝ) (hr : r ∈ Icc 0 D.rim) : ContDiffAt ℝ ∞ f r :=
    (P.evenEnergy_coefficients hχ hz r hr).2.2.2
  have hf0 : f 0 = 0 := (P.fields.vertex 0 P.zero_u).2.2.2.2
  have hDeriv (r : ℝ) (hr : r ∈ Icc 0 D.rim) : ContDiffAt ℝ 6 (deriv f) r :=
    (((hf r hr).of_le (show (7 : ℕ∞ω) ≤ ∞ by simp)).fderiv_right (m := 6) (by norm_num))
      |>.clm_apply contDiffAt_const
  have hV (r : ℝ) (hr : r ∈ Icc 0 D.rim) : ContDiffAt ℝ 6 V r :=
    (seedEvenEnergy_mean_jet (p := 0) hr hDeriv).1
  have hScale (r : ℝ) (hr : r ∈ Icc 0 D.rim) : D.V (0,r) = r * V r := by
    have hSub : Icc 0 r ⊆ Icc 0 D.rim := Icc_subset_Icc_right hr.2
    have hInt : ContinuousOn (deriv f) (Icc 0 r) := fun t ht =>
      (hDeriv t (hSub ht)).continuousAt.continuousWithinAt
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
      (fun t ht => (hf t (hSub ht)).continuousAt.continuousWithinAt)
      (fun t ht => ((hf t (hSub (Ioo_subset_Icc_self ht))).differentiableAt
        (by simp)).hasDerivAt)
      (hInt.intervalIntegrable_of_Icc hr.1)
    have hMean := flatFaceRayMean_eq_integral 0 (fun p => deriv f p.1.2) 0 r (0 : Space3)
    rw [hf0,sub_zero] at hFTC
    simpa [V,seedTraceRadiusMean,smul_eq_mul,hFTC] using hMean.symm
  let I : Set (ℝ × ℝ) := Icc 0 (1/6) ×ˢ Icc 0 D.rim
  let M := highEnergy_M D V
  let B := highEnergy_B D
  let d : ℝ := (1/(3*c.gamma))^2
  have hd : 0 < d := by dsimp [d]; positivity [QG.Geometry.gamma_pos c]
  let A := I ∩ (fun p => (M p).det) ⁻¹' Ici d
  have hBM (p : ℝ × ℝ) (hp : p ∈ I) : ContDiffAt ℝ 6 B p ∧ ContDiffAt ℝ 6 M p := by
    obtain ⟨hR,hU,hK,_⟩ := P.evenEnergy_coefficients hχ hz p.2 hp.2
    exact flightPolar_matrix_smooth D hp.1 (hV _ hp.2) (hR.of_le (by simp)) (hU.of_le (by simp)) (hK.of_le (by simp))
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
  have hg (p : ℝ × ℝ) (hp : p ∈ A) : ContDiffAt ℝ 6 g p := by
    obtain ⟨hB,hM⟩ := hBM p hp.1
    have hUnit : IsUnit (M p) := (Matrix.isUnit_iff_isUnit_det (M p)).mpr
      (isUnit_iff_ne_zero.mpr (hd.trans_le hp.2).ne')
    have hInv : ContDiffAt ℝ 6 (fun p => (M p)⁻¹) p := by
      simp_rw [Matrix.nonsing_inv_eq_ringInverse]
      have h := contDiffAt_ringInverse (𝕜 := ℝ) (n := 6) hUnit.unit
      rw [hUnit.unit_spec] at h
      exact h.comp p hM
    exact hB.mul hInv
  have hEntry (p : ℝ × ℝ) (hp : p ∈ A) (i k : Fin 2) :
      ContDiffAt ℝ 6 (fun p => g p i k) p :=
    highEnergy_matrix_contDiffAt.mp (hg p hp) i k
  let Jet := Fin 2 × Fin 2 × Fin 7
  have hBound (w : Jet) : ∃ C : ℝ, ∀ p ∈ A,
      ‖iteratedFDeriv ℝ (w.2.2 : ℕ) (fun p => g p w.1 w.2.1) p‖ ≤ C := by
    apply hAc.exists_bound_of_continuousOn
    intro p hp
    exact ((hEntry p hp w.1 w.2.1).continuousAt_iteratedFDeriv
      (by exact_mod_cast Nat.le_of_lt_succ w.2.2.isLt)).continuousWithinAt
  choose C hC using hBound
  obtain ⟨Cmax,hCmax⟩ := (Set.finite_range C).bddAbove
  refine ⟨max 0 Cmax,le_max_left _ _,?_⟩
  intro j hj
  let a := angular j
  let q := a⁻¹
  have ha := highEnergy_a j hj
  have ha0 : a ≠ 0 := by linarith
  refine ⟨fun r => g (q,r),?_,?_⟩
  · intro r hr i k
    have hp := hLower j hj r hr
    have he := hEntry (q,r) hp i k
    refine ⟨he.comp r (contDiffAt_const.prodMk contDiffAt_id),?_⟩
    intro m hm
    let w : Jet := (i,k,⟨m,Nat.lt_succ_of_le hm⟩)
    have hJet := hC w (q,r) hp
    have hEval := (iteratedFDeriv ℝ m (fun p => g p i k) (q,r)).le_opNorm
      (fun _ : Fin m => ((0,1) : ℝ × ℝ))
    rw [flightPolar_slice (he.of_le (by exact_mod_cast hm)),← Real.norm_eq_abs]
    exact (by simpa [Prod.norm_def] using hEval : _ ≤ ‖iteratedFDeriv ℝ m (fun p => g p i k) (q,r)‖)
      |>.trans (hJet.trans ((hCmax (Set.mem_range_self w)).trans (le_max_right _ _)))
  · intro r hr
    change polarB D (angular j) r * (polarM D (angular j) r)⁻¹ = q • g (q,r)
    obtain ⟨hB,hM⟩ := highEnergy_factor D ha (hScale r (Ioc_subset_Icc_self hr))
    rw [hB,hM,highEnergy_inverse_smul (by positivity [hr.1,sq_pos_of_ne_zero ha0]),
      Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    have hCoef : (a*r)*(a^2*r)⁻¹ = q := by dsimp only [q]; field_simp [ha0,hr.1.ne']
    rw [hCoef]

end QG.Scalar.Fields
