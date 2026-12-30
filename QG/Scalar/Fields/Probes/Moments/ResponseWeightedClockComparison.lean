import QG.Scalar.Fields.Probes.Moments.ResponseClockComparison
import QG.Spectral.Powers

/-! Weighted signed time comparison on the ideal orbit. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace QG.Scalar.Fields
open ScalarModel Recognition QG.Spectral
open private response_stone_group response_stone_continuous response_moving_clock_deriv from
  QG.Scalar.Fields.Probes.Moments.ResponseClockComparison
open private orbit_graph group_zero from QG.Boson.Propagation

private theorem response_stone_wait_comparison_after {H K L : Hilbert}
    {A : Spectrum H} {B : Spectrum K} {U : ℝ → Unitary H H} {V : ℝ → Unitary K K}
    (hU : Stone A U) (hV : Stone B V) (J : Unitary K H) {v v' : K.E}
    (hv : Graph B.operator v v') (t : ℝ) (P : H.E →L[ℂ] L.E) {M : ℝ}
    (hGap : ∀ s ∈ Icc (0 : ℝ) 1, ∃ a : H.E, Graph A.operator (J (V (t * s) v)) a ∧
      ‖P (U (t - t * s) (J (V (t * s) v') - a))‖ ≤ M) :
    ‖P (J (V t v) - U t (J v))‖ ≤ |t| * M := by
  let F (s : ℝ) := U (t - t * s) (J (V (t * s) v))
  have hD (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ∃ d, HasDerivAt (fun q => P (F q)) d s ∧ ‖d‖ ≤ |t| * M := by
    obtain ⟨a, ha, hGap'⟩ := hGap s hs
    have hLin : HasDerivAt (fun q : ℝ => t * q) t s := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul t
    have hLin' : HasDerivAt (fun q : ℝ => t - t * q) (-t) s := hLin.const_sub t
    have hV' := (orbit_graph hV (response_stone_group hV) hv (t * s)).1.scomp s hLin
    let JL := J.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
    have hJV := JL.hasFDerivAt.comp_hasDerivAt s hV'
    have hU' := (orbit_graph hU (response_stone_group hU) ha (t - t * s)).1.scomp s hLin'
    have hCont (z : H.E) : ContinuousAt (fun q => U (t - t * q) z) s :=
      ((response_stone_continuous hU z).comp (by fun_prop)).continuousAt
    have hd := response_moving_clock_deriv (fun q => U (t - t * q)) hCont hJV hU'
    let e := U (t - t * s) (J (V (t * s) v') - a)
    have hd' : HasDerivAt F (t • (Complex.I • e)) s := by
      change HasDerivAt F ((-t) • (Complex.I • U (t - t * s) a) +
        U (t - t * s) (J (t • (Complex.I • V (t * s) v')))) s at hd
      convert hd using 1
      dsimp only [e]
      rw [map_real_smul J J.continuous, map_real_smul (U _) (U _).continuous,
        map_smul, map_smul, map_sub, smul_sub, smul_sub, neg_smul]
      abel
    refine ⟨P (t • (Complex.I • e)), (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hd', ?_⟩
    rw [map_real_smul P P.continuous, map_smul, norm_smul, Real.norm_eq_abs, norm_smul,
      Complex.norm_I, one_mul]
    exact mul_le_mul_of_nonneg_left hGap' (abs_nonneg _)
  have hBound : ‖P (F 1) - P (F 0)‖ ≤ |t| * M :=
    norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f' := deriv (fun q => P (F q)))
      (fun s hs => (hD s hs).choose_spec.1.deriv ▸ (hD s hs).choose_spec.1.hasDerivWithinAt)
      (fun s hs => by
        obtain ⟨d, hd, hn⟩ := hD s (Ico_subset_Icc_self hs)
        rwa [hd.deriv])
  simpa only [F, ← map_sub P, mul_one, mul_zero, sub_self, sub_zero,
    group_zero (response_stone_group hU), group_zero (response_stone_group hV)] using hBound

private theorem response_uniform_cuts_graph {H : Hilbert} (C : Spectrum H)
    {g : ℝ → ℂ} (hg : Measurable g) (v : H.E) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ n, ‖C.bounded (cut g n) v‖ ≤ M) :
    ∃ w, Graph (C.mult g) v w ∧ ‖w‖ ≤ M := by
  let μ := C.law v
  let f (n : ℕ) (e : ℝ) := ENNReal.ofReal (‖cut g n e‖ ^ 2)
  have hf (n : ℕ) : Measurable (f n) := ((cutBB hg n).1.norm.pow_const 2).ennreal_ofReal
  have hfmono : Monotone f := by
    intro n m hnm e
    dsimp only [f]
    by_cases he : e ∈ band g n
    · have he' : e ∈ band g m := (show ‖g e‖ ≤ (n : ℝ) from he).trans (Nat.cast_le.mpr hnm)
      rw [cut, indicator_of_mem he, cut, indicator_of_mem he']
    · simp [cut, he]
  have hsup : (fun e => ENNReal.ofReal (‖g e‖ ^ 2)) = fun e => ⨆ n, f n e := by
    funext e
    obtain ⟨n, hn⟩ := exists_nat_ge ‖g e‖
    apply le_antisymm
    · exact (show ENNReal.ofReal (‖g e‖ ^ 2) = f n e by
        simp only [f, cut, indicator_of_mem (show e ∈ band g n from hn)]).le.trans
        (le_iSup (fun m => f m e) n)
    · apply iSup_le
      intro k
      by_cases he : e ∈ band g k <;> simp [f, cut, he]
  have hl (n : ℕ) : ∫⁻ e, f n e ∂μ ≤ ENNReal.ofReal (M ^ 2) := by
    have hcut := graphBounded C (cutBB hg n) v
    have hn := graphNorm C (cutBB hg n).1 hcut
    have hi : Integrable (fun e => ‖cut g n e‖ ^ 2) μ := (C.domain _ (cutBB hg n).1 _).mp hcut.choose
    dsimp only [f]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _), ← hn]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (h n) 2)
  have hlim : ∫⁻ e, ENNReal.ofReal (‖g e‖ ^ 2) ∂μ ≤ ENNReal.ofReal (M ^ 2) := by
    rw [hsup, lintegral_iSup hf hfmono]
    exact iSup_le hl
  have hi : Integrable (fun e => ‖g e‖ ^ 2) μ := by
    refine ⟨(hg.norm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hlim.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨w, hw⟩ := graphExists.mp ((C.domain g hg v).mpr hi)
  refine ⟨w, hw, (sq_le_sq₀ (norm_nonneg _) hM).mp ?_⟩
  rw [graphNorm C hg hw, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hi.1]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlim).trans_eq (ENNReal.toReal_ofReal (sq_nonneg _))

/-- A uniform weighted bound on the generator defect after the remaining
    signed exact flight gives the weighted endpoint error. The conclusion
    constructs the maximal output graph from bounded spectral cuts. -/
theorem response_weighted_stone_wait_comparison {H K L : Hilbert}
    {A : Spectrum H} {B : Spectrum K} {U : ℝ → Unitary H H} {V : ℝ → Unitary K K}
    (hU : Stone A U) (hV : Stone B V) (J : Unitary K H) (I : Unitary H L)
    (C : Spectrum L) {g : ℝ → ℂ} (hg : Measurable g) {v v' : K.E}
    (hv : Graph B.operator v v') (t : ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hGap : ∀ s ∈ Icc (0 : ℝ) 1, ∃ a : H.E, Graph A.operator (J (V (t * s) v)) a ∧
      ∃ y, Graph (C.mult g) (I (U (t - t * s) (J (V (t * s) v') - a))) y ∧ ‖y‖ ≤ M) :
    ∃ w, Graph (C.mult g) (I (J (V t v) - U t (J v))) w ∧ ‖w‖ ≤ |t| * M := by
  apply response_uniform_cuts_graph C hg _ (mul_nonneg (abs_nonneg _) hM)
  intro n
  let P := (C.bounded (cut g n)).comp I.toLinearIsometry.toContinuousLinearMap
  apply response_stone_wait_comparison_after hU hV J hv t P
  intro s hs
  obtain ⟨a, ha, y, hy, hyn⟩ := hGap s hs
  refine ⟨a, ha, ?_⟩
  change ‖C.bounded (cut g n) (I (U (t - t * s) (J (V (t * s) v') - a)))‖ ≤ M
  rw [(graphBandIff C hg).mp hy n, ← boundedInd C (bandMeas hg n)]
  have hnorm : ‖C.bounded (ind (band g n))‖ ≤ 1 :=
    boundedNorm C (indBB (bandMeas hg n)) zero_le_one (fun e => by
      by_cases he : e ∈ band g n <;> simp [ind, he])
  exact (C.bounded _).le_of_opNorm_le hnorm y |>.trans (by simpa only [one_mul] using hyn)

/-- The weighted signed comparison in the physical cut frame, with
    the physical `1 / c.hbar` conversion. -/
theorem response_weighted_cut_wait_comparison {c : Constants} (x : Realized c)
    {g : ℝ → ℂ} (hg : Measurable g) {v v' : x.H.E}
    (hv : Graph x.F.energy.operator v v') (t : ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hGap : ∀ s ∈ Icc (0 : ℝ) 1, ∃ a : x.H.E,
      Graph x.D.energy.operator (x.J (x.F.free (t * s) v)) a ∧
      ∃ y, Graph (x.F.energy.mult g)
        (x.J.symm (x.wait (t - t * s) (x.J (x.F.free (t * s) v') - a))) y ∧ ‖y‖ ≤ M) :
    ∃ w, Graph (x.F.energy.mult g) (x.F.free t v - x.J.symm (x.wait t (x.J v))) w ∧
      ‖w‖ ≤ |t| / c.hbar * M := by
  let U (s : ℝ) := x.wait (-c.hbar * s)
  let V (s : ℝ) := unitaryPhase x.F.energy (waveBB s)
    (by rw [← waveNeg, ← waveAdd, neg_add_cancel, waveZero])
  have hPhase (s : ℝ) : forward c.hbar (-c.hbar * s) = wave s := by
    rw [waveForward c.quantum]
    congr 1
    ring
  have hU : Stone x.D.energy U := by
    apply stoneOfGroup
    intro s u
    change x.wait (-c.hbar * s) u = _
    rw [Realized.wait, x.D.wait, hPhase]
  have hV : Stone x.F.energy V := stoneOfGroup _ fun _ _ => rfl
  have hFlight (s : ℝ) (u : x.H.E) : V s u = x.F.free (-c.hbar * s) u := by
    change x.F.energy.bounded (wave s) u = x.F.energy.bounded (forward c.hbar (-c.hbar * s)) u
    rw [hPhase]
  let τ := -t / c.hbar
  have hTime (s : ℝ) : -c.hbar * (τ * s) = t * s := by
    dsimp only [τ]
    field_simp [c.quantum.ne']
  have hEnd : -c.hbar * τ = t := by simpa only [mul_one] using hTime 1
  have hRemaining (s : ℝ) : -c.hbar * (τ - τ * s) = t - t * s := by
    rw [mul_sub, hEnd, hTime]
  have hGap' (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ∃ a : x.H.E,
      Graph x.D.energy.operator (x.J (V (τ * s) v)) a ∧
      ∃ y, Graph (x.F.energy.mult g) (x.J.symm (U (τ - τ * s) (x.J (V (τ * s) v') - a))) y ∧
        ‖y‖ ≤ M := by
    simpa only [U, hFlight, hTime, hRemaining] using hGap s hs
  obtain ⟨w, hw, hn⟩ := response_weighted_stone_wait_comparison hU hV x.J x.J.symm
    x.F.energy hg hv τ hM hGap'
  refine ⟨w, ?_, ?_⟩
  · simpa only [U, hFlight, hEnd, map_sub, LinearIsometryEquiv.symm_apply_apply] using hw
  · simpa only [τ, abs_div, abs_neg, abs_of_pos c.quantum] using hn

end QG.Scalar.Fields
