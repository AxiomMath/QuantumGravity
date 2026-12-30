import QG.Scalar.Fields.Reconstruction.QuantizedReading
import QG.Scalar.Fields.Returns.Laws.CountLimit
import QG.Spectral.Translations
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Signed integration of the actual source on the marked waits. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition

variable {c : Constants} {x : Realized c} {n : ℕ}

private theorem realized_wait_zero (v : x.H.E) : x.wait 0 v = v := by
  rw [Realized.wait, x.D.wait, forwardWave, neg_zero, zero_div, waveZero, boundedOne]

/-- A nonzero stored wait splits from the exact kicked history at its zero date. -/
theorem run_atDate_wait (w : Field x) (L : ℝ) (d : History) (i : ℕ)
    (hi : i < d.length) (hτ : waitTime d i ≠ 0) (t : ℝ) (v : x.H.E) :
    run w L (atDate d i t) v = x.wait (L * t) (run w L (atDate d i 0) v) := by
  have hd : waitTime d i = d[i].2 := by simp [waitTime, hi]
  have hprefix (s : ℝ) : atDate d i s = d.take i ++ [(d[i].1, s)] := by
    simp only [atDate, prefixAt, List.take_one_drop_eq_of_lt_length hi, List.map_cons,
      List.map_nil, List.get_eq_getElem, hd]
    rw [div_mul_cancel₀ _ (hd ▸ hτ)]
  rw [hprefix t, hprefix 0]
  simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil,
    LinearIsometryEquiv.trans_apply, mul_zero, realized_wait_zero]

private theorem idealResponseNorm (f : Amp) (hf : Amplitude f) {L : ℝ} (hL : 0 < L) :
    normAmp (responseProbe L f) = |L⁻¹| * normAmp f := by
  have hvalid := dilate_valid hL hf
  have hnorm : normAmp (dilate L f) = normAmp f := by
    simp only [normAmp, dilate_pair hL]
  have he : (L⁻¹ : ℝ) • dilate L f = (↑(L⁻¹) : ℂ) • dilate L f := rfl
  rw [responseProbe, he, ← ampLp_norm (amplitude_smul _ hvalid), ampLp_smul _ hvalid,
    norm_smul, Complex.norm_real, Real.norm_eq_abs, ampLp_norm hvalid, hnorm]

private theorem responseW_tendsto_idle (w : Field x) {f : Amp} (hf : Amplitude f)
    (v : x.H.E) : Tendsto (fun L : ℝ => w.W (responseProbe L f) v) atTop (𝓝 v) := by
  have hzero : w.W 0 v = v := by
    have h := (w.physical 0 zero_amplitude).1 0 v
    simp only [zero_smul, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
    rw [h, show (fun _ : ℝ => (1 : ℂ)) = 1 from rfl, boundedOne]
  apply tendsto_iff_seq_tendsto.mpr
  intro L hL
  have hpos : ∀ᶠ j in atTop, 0 < L j := hL.eventually (eventually_gt_atTop 0)
  have hnear : Tendsto (fun y : ℝ => |y⁻¹| * normAmp f) atTop (𝓝 0) := by
    simpa only [abs_zero, zero_mul] using tendsto_inv_atTop_zero.abs.mul_const (normAmp f)
  conv_rhs => rw [← hzero]
  apply w.strong _ _ _ v
  refine ⟨zero_amplitude, hpos.mono fun j hj => line_valid (dilate_valid hj hf) _,
    (hnear.comp hL).congr' ?_⟩
  filter_upwards [hpos] with j hj
  simp only [sub_zero, Function.comp_apply, idealResponseNorm f hf hj]

private theorem responseGaussian_tendsto (q : ℝ) :
    Tendsto (fun L : ℝ => Real.exp (-q ^ 2 / (2 * L ^ 2))) atTop (𝓝 1) := by
  have h : Tendsto (fun L : ℝ => -q ^ 2 / (2 * L ^ 2)) atTop (𝓝 0) := by
    have h' := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).const_mul (-q ^ 2 / 2)
    simp only [zero_pow two_ne_zero, mul_zero] at h'
    refine h'.congr fun L => ?_
    simp only [inv_pow, div_eq_mul_inv, mul_inv_rev]
    ring
  simpa only [Function.comp_def, Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp h

/-- The vacuum term vanishes uniformly for zero-input symbols. This uses the
physical extension's strong continuity and the same Fourier majorant as the marked source. -/
theorem quantized_zero_input_uniform {I : Type*} (w : Field x)
    {b : ℕ → Amp} (hb : XBasis b) (A : I → (Fin n → ℝ) → ℝ)
    (Q : ℝ → I → Op x.H) (B : (Fin n → ℝ) → ℝ) (hB : Integrable B)
    (hmajor : ∀ p ξ, ‖fourierWeight (A p) ξ‖ ≤ B ξ)
    (hQ : ∀ᶠ L in atTop, ∀ p, PositiveQuant w b L (A p) (Q L p))
    (hAz : ∀ p, A p 0 = 0) :
    ∀ ε > 0, ∀ᶠ L in atTop, ∀ p, ‖Q L p x.o‖ < ε := by
  intro ε hε
  by_contra hbad
  simp only [eventually_atTop, not_exists, not_forall, not_lt] at hbad
  obtain ⟨L₀, h₀⟩ := eventually_atTop.mp hQ
  have hseq (j : ℕ) : ∃ L p, max L₀ (j : ℝ) ≤ L ∧ ε ≤ ‖Q L p x.o‖ := by
    obtain ⟨L, hL, p, hp⟩ := hbad (max L₀ (j : ℝ))
    exact ⟨L, p, hL, hp⟩
  choose L p hL hp using hseq
  have hLtop : Tendsto L atTop atTop :=
    tendsto_atTop_mono (fun j => (le_max_right _ _).trans (hL j)) tendsto_natCast_atTop_atTop
  have hQL (j : ℕ) := h₀ (L j) ((le_max_left _ _).trans (hL j)) (p j)
  let g (j : ℕ) (ξ : Fin n → ℝ) := Real.exp (-normAmp (rankTest c b ξ) ^ 2 / (2 * L j ^ 2))
  let V (j : ℕ) (ξ : Fin n → ℝ) :=
    (g j ξ : ℂ) • w.W (responseProbe (L j) (rankTest c b ξ)) x.o
  let F (j : ℕ) (ξ : Fin n → ℝ) := fourierWeight (A (p j)) ξ • (V j ξ - x.o)
  have hV (j : ℕ) (ξ : Fin n → ℝ) : ‖V j ξ‖ ≤ 1 := by
    dsimp only [V]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
      LinearIsometryEquiv.norm_map, vacuum_norm, mul_one]
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hbound (j : ℕ) (ξ : Fin n → ℝ) : ‖F j ξ‖ ≤ 2 * B ξ := by
    dsimp only [F]
    rw [norm_smul, mul_comm]
    exact mul_le_mul ((norm_sub_le _ _).trans (by rw [vacuum_norm]; linarith [hV j ξ]))
      (hmajor (p j) ξ) (norm_nonneg _) (by norm_num)
  have hlim (ξ : Fin n → ℝ) : Tendsto (fun j => ‖F j ξ‖) atTop (𝓝 0) := by
    have hw := (responseW_tendsto_idle w (rankTest_probe c hb ξ).1 x.o).comp hLtop
    have hg := (responseGaussian_tendsto (normAmp (rankTest c b ξ))).comp hLtop
    have hvv : Tendsto (fun j => V j ξ) atTop (𝓝 x.o) := by
      have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp hg).smul hw
      simpa only [V, g, Function.comp_apply, Complex.ofReal_one, one_smul] using h
    have hnorm := ((hvv.sub_const x.o).norm).const_mul (B ξ)
    refine squeeze_zero (g := fun j => B ξ * ‖V j ξ - x.o‖)
      (fun _ => norm_nonneg _) (fun j => ?_) ?_
    · dsimp only [F]
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hmajor (p j) ξ) (norm_nonneg _)
    · simpa only [sub_self, norm_zero, mul_zero] using hnorm
  let G (j : ℕ) (ξ : Fin n → ℝ) :=
    (fourierWeight (A (p j)) ξ * (g j ξ : ℂ)) •
      w.W (responseProbe (L j) (rankTest c b ξ)) x.o
  let K (j : ℕ) (ξ : Fin n → ℝ) := fourierWeight (A (p j)) ξ • x.o
  have hGK (j : ℕ) : F j = fun ξ => G j ξ - K j ξ := by
    ext ξ
    simp only [F, G, K, V, smul_sub, mul_smul]
  have hG (j : ℕ) : Integrable (G j) := ((hQL j).2.2.2 x.o).1
  have hK (j : ℕ) : Integrable (K j) :=
    (fourierWeight_integrable (hQL j).1 (hQL j).2.1).smul_const x.o
  have hF (j : ℕ) : Integrable (F j) := by
    rw [hGK]
    exact (hG j).sub (hK j)
  have hEq (j : ℕ) : Q (L j) (p j) x.o = ∫ ξ, F j ξ := by
    have hz := fourierWeight_inversion (hQL j).1 (hQL j).2.1 (0 : Fin n → ℝ)
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, cis, Complex.ofReal_zero,
      Complex.exp_zero, mul_one, hAz] at hz
    rw [hGK, integral_sub (hG j) (hK j)]
    have hi : (∫ ξ, K j ξ) = 0 := by
      dsimp only [K]
      rw [integral_smul_const, hz, zero_smul]
    rw [hi, sub_zero]
    exact ((hQL j).2.2.2 x.o).2
  have hconv := tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ))
    (fun ξ => 2 * B ξ) (fun j => (hF j).norm.aestronglyMeasurable)
    (hB.const_mul 2) (fun j => Eventually.of_forall fun ξ =>
      by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbound j ξ)
    (Eventually.of_forall hlim)
  rw [integral_zero] at hconv
  obtain ⟨j, hj⟩ := (hconv.eventually_lt_const hε).exists
  have hle : ‖Q (L j) (p j) x.o‖ ≤ ∫ ξ, ‖F j ξ‖ := by
    rw [hEq j]
    exact norm_integral_le_integral_norm _
  exact (not_lt_of_ge (hp j)) (hle.trans_lt hj)


open QG.Spectral in
private theorem actualWait_continuous (v : x.H.E) : Continuous (fun t => x.wait t v) := by
  simp only [Realized.wait, Dynamics.wait]
  apply continuous_iff_continuousAt.mpr
  intro t
  refine boundedTendsto x.D.energy (forwardBB c.hbar) (forwardBB c.hbar t) v (C := 1)
    (Eventually.of_forall fun s => Eventually.of_forall fun e => by rw [forwardWave, waveNorm]) ?_
  filter_upwards with e
  have hc : Continuous (fun s => forward c.hbar s e) := by unfold forward; fun_prop
  exact hc.continuousAt

private theorem actualWait_symm (t : ℝ) (v : x.H.E) : (x.wait t).symm v = x.wait (-t) v := by
  apply (x.wait t).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  change v = x.D.S.act (.wait t) (x.D.S.act (.wait (-t)) v)
  rw [x.D.S.wait_add, add_neg_cancel]
  exact (realized_wait_zero v).symm

private theorem moving_unitary_continuous {U : ℝ → Unitary x.H x.H}
    (hU : ∀ v, Continuous (fun t => U t v)) {z : ℝ → x.H.E} (hz : Continuous z) :
    Continuous (fun t => U t (z t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h₁ := tendsto_iff_dist_tendsto_zero.mp (hz.continuousAt (x := t))
  have h₂ := tendsto_iff_dist_tendsto_zero.mp ((hU (z t)).continuousAt (x := t))
  refine squeeze_zero (fun _ => dist_nonneg) (fun s => ?_) (by
    simpa only [zero_add] using h₁.add h₂)
  calc
    _ ≤ dist (U s (z s)) (U s (z t)) + dist (U s (z t)) (U t (z t)) :=
      dist_triangle _ _ _
    _ = _ := by rw [(U s).isometry.dist_eq]

private theorem wait_conjugate_continuous (L : ℝ) {Q : ℝ → Op x.H} (hQ : Continuous Q)
    (v : x.H.E) :
    Continuous (fun s => (x.wait (L * s)).symm (Q s (x.wait (L * s) v))) := by
  apply moving_unitary_continuous (U := fun s => (x.wait (L * s)).symm)
  · intro u
    simp only [actualWait_symm]
    exact (actualWait_continuous u).comp (continuous_const.mul continuous_id).neg
  · exact hQ.clm_apply ((actualWait_continuous v).comp (continuous_const.mul continuous_id))

private theorem aemeasurable_signed_interior (τ : ℝ) :
    ∀ᵐ s ∂(volume.restrict (uIoc 0 τ)), s ∈ uIoo 0 τ := by
  rw [ae_restrict_iff' measurableSet_uIoc]
  have hnull : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ max 0 τ := by
    rw [ae_iff]
    simpa only [not_not, ofPred_eq_eq_singleton] using measure_singleton (μ := volume) (max 0 τ)
  filter_upwards [hnull] with s hs hs'
  exact ⟨hs'.1, lt_of_le_of_ne hs'.2 hs⟩

private theorem signed_source_difference_bound (L τ δ : ℝ) {Q : ℝ → Op x.H}
    (hQ : Continuous Q) {R : Op x.H}
    (hR : ∀ v, R v = (-2 : ℝ) • ∫ s in (0 : ℝ)..τ,
      (x.wait (L * s)).symm (Q s (x.wait (L * s) v)))
    (v : x.H.E) (J : ℝ → ℝ) (hJ : IntervalIntegrable J volume 0 τ)
    (hh : ∀ s ∈ uIoo 0 τ,
      ‖(-2 : ℝ) • Q s (x.wait (L * s) v) - J s • x.wait (L * s) v‖ ≤ 2 * δ) :
    ‖R v - (∫ s in (0 : ℝ)..τ, J s) • v‖ ≤ 2 * δ * |τ| := by
  let K (s : ℝ) := (x.wait (L * s)).symm (Q s (x.wait (L * s) v))
  have hk : IntervalIntegrable (fun s => (-2 : ℝ) • K s) volume 0 τ :=
    ((wait_conjugate_continuous L hQ v).const_smul (-2 : ℝ)).intervalIntegrable 0 τ
  have hj : IntervalIntegrable (fun s => J s • v) volume 0 τ :=
    ⟨hJ.1.smul_const v, hJ.2.smul_const v⟩
  have he : R v - (∫ s in (0 : ℝ)..τ, J s) • v =
      ∫ s in (0 : ℝ)..τ, (-2 : ℝ) • K s - J s • v := by
    rw [intervalIntegral.integral_sub hk hj, intervalIntegral.integral_smul_const,
      intervalIntegral.integral_smul, hR]
  rw [he]
  have hbound : ∀ᵐ s ∂(volume.restrict (uIoc 0 τ)), ‖(-2 : ℝ) • K s - J s • v‖ ≤ 2 * δ := by
    filter_upwards [aemeasurable_signed_interior τ] with s hs
    have h := hh s hs
    rw [← LinearIsometryEquiv.norm_map (x.wait (L * s)).symm] at h
    simpa only [K, ← Complex.coe_smul, map_sub, map_smul,
      LinearIsometryEquiv.symm_apply_apply] using h
  simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const_ae
    ((ae_restrict_iff' measurableSet_uIoc).mp hbound)

private def signedStressDensity (e : Background x) (m : Metric4) (d : History) (i : ℕ)
    (s : ℝ) : ℝ :=
  ∫ r, contract (m (s, r))
    (raise (waitMetric e d i (s, r)) (stress (waitMetric e d i) (waitScalar e d i) (s, r))) *
    massElement (waitMetric e d i (s, r))

/-- Data on the strict interior of each actual marked wait are enough for the
signed integral, since the endpoints have zero Lebesgue measure. -/
private abbrev InteriorMark (D : Set History) (i : ℕ) :=
  {p : History × ℝ // p.1 ∈ D ∧ p.2 ∈ interior p.1 i}

/-- A uniform marked RMS limit and an interval-integrable classical readout
give the signed, vacuum-subtracted response on the initial state. -/
theorem oriented_response_of_integrable_readout (w : Field x) (b : ℕ → Amp)
    (hb : XBasis b)
    (D : Set History) (i : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (hbound : ∀ d ∈ D, |waitTime d i| ≤ T) (hi : ∀ d ∈ D, i < d.length)
    (A : ℝ → (Fin n → ℝ) → ℝ) (Q R : ℝ → ℝ → Op x.H)
    (u : History → ℝ → Fin n → ℝ) (B : (Fin n → ℝ) → ℝ) (hB : Integrable B)
    (hmajor : ∀ s ∈ Icc (-T) T, ∀ ξ, ‖fourierWeight (A s) ξ‖ ≤ B ξ)
    (hAz : ∀ s ∈ Icc (-T) T, A s 0 = 0)
    (hQ : ∀ᶠ L in atTop, (∀ s, PositiveQuant w b L (A s) (Q L s)) ∧ Continuous (Q L))
    (hR : ∀ᶠ L in atTop, ∀ t v, R L t v = (-2 : ℝ) • ∫ s in (0 : ℝ)..t,
      (x.wait (L * s)).symm (Q L s (x.wait (L * s) v)))
    (hrms : ∀ ξ : Fin n → ℝ, ∀ δ > 0, ∀ᶠ L in atTop, ∀ d ∈ D,
      ∀ s ∈ interior d i,
        rms (w.Φ (responseProbe L (rankTest c b ξ))) (run w L (atDate d i s) x.o)
          (∑ j, ξ j * u d s j) δ)
    (J : History → ℝ → ℝ)
    (hJ : ∀ d ∈ D, IntervalIntegrable (J d) volume 0 (waitTime d i))
    (hread : ∀ d ∈ D, ∀ s ∈ interior d i, (-2 : ℝ) * A s (u d s) = J d s) :
    ∀ ε > 0, ∀ᶠ L in atTop, ∀ d ∈ D,
      let v := run w L (atDate d i 0) x.o
      let t := waitTime d i
      ‖R L t v - (ev x.o (R L t) + (Complex.ofReal (∫ s in (0 : ℝ)..t, J d s))) • v‖ < ε := by
  have htime (d : History) (hd : d ∈ D) :
      uIcc 0 (waitTime d i) ⊆ Icc (-T) T :=
    uIcc_subset_Icc ⟨by linarith, hT⟩ (abs_le.mp (hbound d hd))
  let I := InteriorMark D i
  let K := Icc (-T) T
  have hAmajor (p : I) (ξ : Fin n → ℝ) : ‖fourierWeight (A p.1.2) ξ‖ ≤ B ξ :=
    hmajor p.1.2 (htime p.1.1 p.2.1 (Ioo_subset_Icc_self p.2.2)) ξ
  have htransfer_mark := positiveQuant_uniform_of_rms (I := I) w hb (fun p => A p.1.2) (fun L p => Q L p.1.2)
    (fun L p => run w L (atDate p.1.1 i p.1.2) x.o) (fun p => u p.1.1 p.1.2)
    B hB hAmajor (hQ.mono fun _ h p => h.1 p.1.2)
    (Eventually.of_forall fun _ _ => by rw [LinearIsometryEquiv.norm_map, vacuum_norm])
    (fun ξ δ hδ => (hrms ξ δ hδ).mono fun _ h p => h p.1.1 p.2.1 p.1.2 p.2.2)
  have hvac := quantized_zero_input_uniform w hb (fun s : K => A s.1)
    (fun L s => Q L s.1) B hB (fun s ξ => hmajor s.1 s.2 ξ)
    (hQ.mono fun _ h s => h.1 s.1) (fun s => hAz s.1 s.2)
  intro ε hε
  let δ := ε / (4 * (T + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδT : 4 * δ * T < ε := by
    have heq : 4 * δ * (T + 1) = ε := by
      dsimp [δ]
      field_simp
    nlinarith
  filter_upwards [hQ, hR, htransfer_mark δ hδ, hvac δ hδ] with L hQL hRL hmark hvacL
  intro d hd
  let v := run w L (atDate d i 0) x.o
  let τ := waitTime d i
  have hv : ‖v‖ = 1 := by
    dsimp only [v]
    rw [LinearIsometryEquiv.norm_map, vacuum_norm]
  have hi' : i < d.length := hi d hd
  have hJd : IntervalIntegrable (J d) volume 0 τ := hJ d hd
  have hread' (s : ℝ) (hs : s ∈ uIoo 0 τ) :
      ‖(-2 : ℝ) • Q L s (x.wait (L * s) v) - J d s • x.wait (L * s) v‖ ≤ 2 * δ := by
    have hτ : τ ≠ 0 := by
      intro h
      simp [h] at hs
    have hm := hmark ⟨(d, s), hd, hs⟩
    change ‖Q L s (run w L (atDate d i s) x.o) -
      A s (u d s) • run w L (atDate d i s) x.o‖ < δ at hm
    rw [run_atDate_wait w L d i hi' hτ] at hm
    rw [← hread d hd s hs, ← smul_smul, ← smul_sub, norm_smul]
    norm_num [Real.norm_eq_abs]
    exact hm.le
  let readout := ∫ s in (0 : ℝ)..τ, J d s
  have hmarked : ‖R L τ v - readout • v‖ ≤ 2 * δ * |τ| :=
    signed_source_difference_bound L τ δ hQL.2 (hRL τ) v (J d) hJd hread'
  have hvacv : ‖R L τ x.o‖ ≤ 2 * δ * |τ| := by
    have hz (s : ℝ) : x.wait (L * s) x.o = x.o := x.D.S.stationary _
    have hvacbound : ‖∫ s in (0 : ℝ)..τ,
        (x.wait (L * s)).symm (Q L s x.o)‖ ≤ δ * |τ| := by
      simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := τ) (f := fun s => (x.wait (L * s)).symm (Q L s x.o)) (C := δ)
        (fun s hs => by
          rw [LinearIsometryEquiv.norm_map]
          exact (hvacL ⟨s, htime d hd (uIoc_subset_uIcc hs)⟩).le)
    rw [hRL τ x.o, norm_smul]
    simp_rw [hz]
    simpa only [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      mul_assoc] using mul_le_mul_of_nonneg_left hvacbound (by norm_num : (0 : ℝ) ≤ 2)
  have hEv : ‖ev x.o (R L τ) • v‖ ≤ 2 * δ * |τ| := by
    rw [norm_smul, hv, mul_one, ev]
    exact (norm_inner_le_norm _ _).trans (by rw [vacuum_norm, one_mul]; exact hvacv)
  change ‖R L τ v - (ev x.o (R L τ) + (readout : ℂ)) • v‖ < ε
  rw [add_comm, add_smul, Complex.coe_smul, ← sub_sub]
  calc
    _ ≤ ‖R L τ v - readout • v‖ + ‖ev x.o (R L τ) • v‖ :=
      norm_sub_le _ _
    _ ≤ 2 * δ * |τ| + 2 * δ * |τ| := add_le_add hmarked hEv
    _ = 4 * δ * |τ| := by ring
    _ ≤ 4 * δ * T := mul_le_mul_of_nonneg_left (hbound d hd) (by positivity)
    _ < ε := hδT

/-- The exact integrated response converges on the initially reached state, with vacuum
subtraction, uniformly over bounded positive, negative and zero waits. The source operator
satisfies the signed integral identity from source flight. -/
theorem oriented_response_of_marked_rms (w : Field x) (e : Background x) (b : ℕ → Amp)
    (hb : XBasis b)
    (D : Set History) (i : ℕ) (m : Metric4) {T : ℝ} (hT : 0 ≤ T)
    (hbound : ∀ d ∈ D, |waitTime d i| ≤ T) (hi : ∀ d ∈ D, i < d.length)
    (A : ℝ → (Fin n → ℝ) → ℝ) (Q R : ℝ → ℝ → Op x.H)
    (u : History → ℝ → Fin n → ℝ) (B : (Fin n → ℝ) → ℝ) (hB : Integrable B)
    (hmajor : ∀ s ∈ Icc (-T) T, ∀ ξ, ‖fourierWeight (A s) ξ‖ ≤ B ξ)
    (hAz : ∀ s ∈ Icc (-T) T, A s 0 = 0)
    (hQ : ∀ᶠ L in atTop, (∀ s, PositiveQuant w b L (A s) (Q L s)) ∧ Continuous (Q L))
    (hR : ∀ᶠ L in atTop, ∀ t v, R L t v = (-2 : ℝ) • ∫ s in (0 : ℝ)..t,
      (x.wait (L * s)).symm (Q L s (x.wait (L * s) v)))
    (hrms : ∀ ξ : Fin n → ℝ, ∀ δ > 0, ∀ᶠ L in atTop, ∀ d ∈ D,
      ∀ s ∈ interior d i,
        rms (w.Φ (responseProbe L (rankTest c b ξ))) (run w L (atDate d i s) x.o)
          (∑ j, ξ j * u d s j) δ)
    (hstress : ∀ d ∈ D, IntervalIntegrable (signedStressDensity e m d i) volume 0 (waitTime d i))
    (hread : ∀ d ∈ D, ∀ s ∈ interior d i, (-2 : ℝ) * A s (u d s) = signedStressDensity e m d i s) :
    ∀ ε > 0, ∀ᶠ L in atTop, ∀ d ∈ D,
      let v := run w L (atDate d i 0) x.o
      let t := waitTime d i
      ‖R L t v - (ev x.o (R L t) + (orientedStress e m d i : ℂ)) • v‖ < ε :=
  oriented_response_of_integrable_readout w b hb D i hT hbound hi A Q R u B hB hmajor
    hAz hQ hR hrms (signedStressDensity e m · i) hstress hread

end QG.Scalar.Fields
