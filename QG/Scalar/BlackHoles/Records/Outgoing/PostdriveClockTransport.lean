import QG.Scalar.BlackHoles.Records.Outgoing.PostdriveClockProfile

/-! Elapsed-time differentiation and the physical tick of the translated
postdrive column on the installed engine. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition Witness

open private initialClockProfile_smooth from QG.Scalar.BlackHoles.Records.Outgoing.InitialClockPacket
open private postdriveClockProfile_fderiv_continuous from QG.Scalar.BlackHoles.Records.Outgoing.PostdriveClockProfile

variable {R : ℝ} {K : Hilbert}

/-- Both elapsed time and the physical clock act through the offset.
The material path also changes explicitly with elapsed time. -/
theorem postdriveClockProfile_fderiv_apply (ξ : Dial R) {v : ℝ × ℝ → K.E}
    (hv : ContDiff ℝ 1 v) (s q a b : ℝ) :
    fderiv ℝ (postdriveClockProfile ξ v) (s, q) (a, b) =
      initialClockProfile ξ (q - s) • fderiv ℝ v (s, q - s) (a, b - a) +
      ((b - a) • deriv (initialClockProfile ξ) (q - s)) • v (s, q - s) := by
  have hfst := hasFDerivAt_fst (𝕜 := ℝ) (p := (s, q))
  have hsnd := hasFDerivAt_snd (𝕜 := ℝ) (p := (s, q))
  have hsub : HasFDerivAt (fun z : ℝ × ℝ => z.2 - z.1)
      (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ) (s, q) :=
    hsnd.sub hfst
  have henv₀ : HasDerivAt (initialClockProfile ξ) (deriv (initialClockProfile ξ) (q - s))
      ((fun z : ℝ × ℝ => z.2 - z.1) (s, q)) :=
    ((initialClockProfile_smooth ξ 1).differentiable (by norm_num) (q - s)).hasDerivAt
  have henv := henv₀.hasFDerivAt.comp (s, q) hsub
  have hpath := ((hv.differentiable (by norm_num) (s, q - s)).hasFDerivAt).comp
    (s, q) (hfst.prodMk hsub)
  have he := congrArg (fun L : (ℝ × ℝ) →L[ℝ] K.E => L (a, b)) (henv.smul hpath).fderiv
  exact he

/-- The envelope and the offset derivative cancel along the physical
transport direction. Only the elapsed-time derivative at fixed offset remains. -/
theorem postdriveClockProfile_transport (ξ : Dial R) {v : ℝ × ℝ → K.E}
    (hv : ContDiff ℝ 1 v) (s q : ℝ) :
    fderiv ℝ (postdriveClockProfile ξ v) (s, q) (1, 0) +
        fderiv ℝ (postdriveClockProfile ξ v) (s, q) (0, 1) =
      initialClockProfile ξ (q - s) • fderiv ℝ v (s, q - s) (1, 0) := by
  rw [← map_add]
  change fderiv ℝ (postdriveClockProfile ξ v) (s, q) (1 + 0, 0 + 1) = _
  simp [postdriveClockProfile_fderiv_apply, hv]

private theorem postdriveClockProfile_elapsed_hasDerivAt (ξ : Dial R) {v : ℝ × ℝ → K.E}
    (hv : ContDiff ℝ 1 v) (s q : ℝ) :
    HasDerivAt (fun t => postdriveClockProfile ξ v (t, q))
      (fderiv ℝ (postdriveClockProfile ξ v) (s, q) (1, 0)) s := by
  have hF := ((postdriveClockProfile_contDiff ξ hv).differentiable (by norm_num)
    (s, q)).hasFDerivAt
  exact hF.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s q))

/-- The elapsed derivative exists in the whole-line Lebesgue L² norm.
For a neighborhood of each date the difference quotient is supported
on one compact interval, and the first derivative is uniformly continuous
on the corresponding compact rectangle in elapsed time and clock position. -/
theorem postdriveClockVector_hasDerivAt (ξ : Dial R) (hR : 0 < R) {v : ℝ × ℝ → K.E}
    (hv : ContDiff ℝ 1 v) (s : ℝ) :
    HasDerivAt (postdriveClockVector ξ hR hv)
      (postdriveClockVectorDerivative ξ hR hv s (1, 0)) s := by
  let S := Icc (s - 1 - width R) (s + 1 + width R)
  let J := Icc (s - 1) (s + 1)
  let F := postdriveClockProfile ξ v
  let D (z : ℝ × ℝ) := fderiv ℝ F z (1, 0)
  let scale : ℝ := (volume : Measure ℝ).real S ^ (1 / (2 : ℝ≥0∞).toReal)
  have hscale : 0 ≤ scale := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hfinite : (volume : Measure ℝ) S ≠ ∞ := isCompact_Icc.measure_lt_top.ne
  have hsupport {t : ℝ} (ht : t ∈ J) {q : ℝ} (hq : q ∉ S) :
      F (t, q) = 0 ∧ D (t, q) = 0 := by
    have hqc : q ∉ Icc (t - width R) (t + width R) := by
      rintro ⟨hl, hu⟩
      exact hq ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨postdriveClockProfile_zero ξ hR v (fun h => hqc (Ioo_subset_Icc_self h)), ?_⟩
    simp [D, F, postdriveClockProfile_fderiv_zero ξ hR v hqc]
  have hsJ : s ∈ J := ⟨by linarith, by linarith⟩
  have hD : Continuous D := (postdriveClockProfile_fderiv_continuous ξ hv).clm_apply
    continuous_const
  have hRect : IsCompact (J ×ˢ S) := isCompact_Icc.prod isCompact_Icc
  have hUc := hRect.uniformContinuousOn_of_continuous hD.continuousOn
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let e := ε / (1 + scale)
  have he : 0 < e := div_pos hε (by linarith)
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff.mp hUc e he
  have hrad : (0 : ℝ) < min 1 δ := lt_min zero_lt_one hδ
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hrad] with u hu
  have hu' : |u| < min 1 δ := by simpa [Real.dist_eq] using hu
  have htJ : s + u ∈ J := by
    obtain ⟨hl, hr⟩ := abs_lt.mp (hu'.trans_le (min_le_left 1 δ))
    exact ⟨by linarith, by linarith⟩
  have hpoint (q : ℝ) (hq : q ∈ S) :
      ‖F (s + u, q) - F (s, q) - u • D (s, q)‖ ≤ e * ‖u‖ := by
    let g (t : ℝ) := F (t, q) - (t - s) • D (s, q)
    have hd (t : ℝ) : HasDerivAt g (D (t, q) - D (s, q)) t := by
      have h := (postdriveClockProfile_elapsed_hasDerivAt ξ hv t q).sub
        (((hasDerivAt_id' t).sub_const s).smul_const (D (s, q)))
      simp only [one_smul] at h
      exact h
    have hb (t : ℝ) (ht : t ∈ uIcc s (s + u)) : ‖D (t, q) - D (s, q)‖ ≤ e := by
      have htJ' : t ∈ J := (uIcc_subset_Icc hsJ htJ) ht
      have htu : |t - s| ≤ |u| := by
        rcases le_total (0 : ℝ) u with h | h
        · rw [uIcc_of_le (by linarith : s ≤ s + u)] at ht
          rw [abs_of_nonneg h, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith [ht.2]
        · rw [uIcc_of_ge (by linarith : s + u ≤ s)] at ht
          rw [abs_of_nonpos h, abs_of_nonpos (sub_nonpos.mpr ht.2)]
          linarith [ht.1]
      have hdist : dist (t, q) (s, q) < δ := by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq]
        exact ⟨htu.trans_lt (hu'.trans_le (min_le_right 1 δ)), by simpa using hδ⟩
      rw [← dist_eq_norm]
      exact (hU (t, q) ⟨htJ', hq⟩ (s, q) ⟨hsJ, hq⟩ hdist).le
    have hm := (convex_uIcc s (s + u)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (hd t).differentiableAt)
      (fun t ht => by rw [(hd t).deriv]; exact hb t ht)
      (left_mem_uIcc) (right_mem_uIcc)
    simpa [g, sub_add_cancel_left, sub_right_comm] using hm
  let b := indicatorConstLp (μ := volume) 2 (isClosed_Icc.measurableSet : MeasurableSet S)
    hfinite (e * ‖u‖)
  let V := postdriveClockVector ξ hR hv
  let W := postdriveClockVectorDerivative ξ hR hv s (1, 0)
  let A := V (s + u) - V s - u • W
  have hA : ‖A‖ ≤ ‖b‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (V (s + u) - V s) (u • W), Lp.coeFn_sub (V (s + u)) (V s),
      Lp.coeFn_smul u W, postdriveClockVector_ae ξ hR hv (s + u),
      postdriveClockVector_ae ξ hR hv s, postdriveClockVectorDerivative_ae ξ hR hv s (1, 0),
      (show (b : ℝ → ℝ) =ᵐ[volume] S.indicator (fun _ => e * ‖u‖) from indicatorConstLp_coeFn)]
      with q h₀ h₁ h₂ h₃ h₄ h₅ hb
    change ‖(V (s + u) - V s - u • W) q‖ ≤ ‖b q‖
    rw [h₀, Pi.sub_apply, h₁, Pi.sub_apply, h₂, Pi.smul_apply, h₃, h₄, h₅, hb]
    by_cases hq : q ∈ S
    · rw [indicator_of_mem hq, Real.norm_of_nonneg (mul_nonneg he.le (norm_nonneg u))]
      exact hpoint q hq
    · rw [indicator_of_notMem hq]
      change ‖F (s + u, q) - F (s, q) - u • D (s, q)‖ ≤ ‖(0 : ℝ)‖
      rw [(hsupport htJ hq).1, (hsupport hsJ hq).1, (hsupport hsJ hq).2,
        sub_zero, smul_zero, sub_zero, norm_zero, norm_zero]
  have hb : ‖b‖ ≤ (e * ‖u‖) * scale := by
    simpa only [b, scale, Real.norm_of_nonneg (mul_nonneg he.le (norm_nonneg u))]
      using (norm_indicatorConstLp_le (c := e * ‖u‖) (hμs := hfinite)
        (hs := isClosed_Icc.measurableSet) (p := 2))
  have hb' : e * scale ≤ ε := by
    have hh : 0 < 1 + scale := by linarith
    dsimp [e]
    rw [div_mul_eq_mul_div, div_le_iff₀ hh]
    nlinarith
  exact hA.trans (hb.trans (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hb' (norm_nonneg u)))

/-- Lebesgue L² cancellation for the physical momentum and the elapsed
derivative. The right side is the prepared envelope times the ordinary
fixed-offset elapsed derivative. -/
theorem postdriveClockVector_transport_ae (ξ : Dial R) (hR : 0 < R)
    {v : ℝ × ℝ → K.E} (hv : ContDiff ℝ 1 v) (s : ℝ) :
    (Complex.I • postdriveClockVectorDerivative ξ hR hv s (1, 0) -
        (-Complex.I) • postdriveClockVectorDerivative ξ hR hv s (0, 1) :
        (ClockL2 K).E) =ᵐ[volume] fun q =>
      Complex.I • (initialClockProfile ξ (q - s) • fderiv ℝ v (s, q - s) (1, 0)) := by
  let D := postdriveClockVectorDerivative ξ hR hv s (1, 0)
  let P := postdriveClockVectorDerivative ξ hR hv s (0, 1)
  filter_upwards [Lp.coeFn_sub (Complex.I • D) ((-Complex.I) • P),
    Lp.coeFn_smul Complex.I D, Lp.coeFn_smul (-Complex.I) P,
    postdriveClockVectorDerivative_ae ξ hR hv s (1, 0),
    postdriveClockVectorDerivative_ae ξ hR hv s (0, 1)] with q h₀ h₁ h₂ h₃ h₄
  rw [h₀, Pi.sub_apply, h₁, h₂, Pi.smul_apply, Pi.smul_apply, h₃, h₄,
    neg_smul, sub_neg_eq_add, ← smul_add, postdriveClockProfile_transport ξ hv]

variable {c : Constants} {x : Realized c} {d : Mesh} {E : Base x d R}

/-- The mounted Fourier adjoint differentiates the exact elapsed column.
The seam-free clock column supplies the tick, so the same cancellation
holds after compression on the installed engine carrier. -/
theorem postdriveClock_projected_transport (Y : Engine E) (hR : 1 ≤ R)
    (U : Iso Y.H (ClockL2 E.kit.H))
    (hU : ∀ a w, (U (Y.parts.pair w a) : ℝ → E.kit.H.E) =ᵐ[volume]
      fun q => dialFourierIso Y.dial (Y.dial.T / 2) 0 a q • w)
    {v : ℝ × ℝ → E.kit.H.E} (hv : ContDiff ℝ 1 v) {s : ℝ}
    (hs : s ∈ Icc (loadTime R) Y.stop) :
    let hr := zero_lt_one.trans_le hR
    let A := U.toContinuousLinearMap.adjoint
    let φ := postdriveClockVector Y.dial hr hv
    let D := postdriveClockVectorDerivative Y.dial hr hv s (1, 0)
    let P := (-Complex.I) • postdriveClockVectorDerivative Y.dial hr hv s (0, 1)
    HasDerivAt (fun t => A (φ t)) (A D) s ∧
      A P = clockTick Y (A (φ s)) ∧
      Complex.I • A D - clockTick Y (A (φ s)) = A (Complex.I • D - P) := by
  dsimp only
  have hp := (postdriveClock_periodic Y hR hs hv).project_tick Y U hU
  refine ⟨(U.toContinuousLinearMap.adjoint.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
    (postdriveClockVector_hasDerivAt Y.dial (zero_lt_one.trans_le hR) hv s), hp, ?_⟩
  simp only [← hp, map_sub, map_smul]

/-- Select the mounted Fourier embedding that compresses the literal
schedule, with the elapsed derivative and tick on every postdrive date. -/
theorem postdriveClock_autonomous_projection (Y : Engine E) (hR : 1 ≤ R) {C : ℝ}
    (hC : ∀ q, ‖Y.schedule q‖ ≤ C) {v : ℝ × ℝ → E.kit.H.E} (hv : ContDiff ℝ 1 v) :
    ∃ U : Iso Y.H (ClockL2 E.kit.H),
      Y.control = sandwich U.toContinuousLinearMap (clockMultiply Y.schedule Y.positive.2.1 hC) ∧
      ∀ s ∈ Icc (loadTime R) Y.stop,
        let hr := zero_lt_one.trans_le hR
        let A := U.toContinuousLinearMap.adjoint
        let φ := postdriveClockVector Y.dial hr hv
        let D := postdriveClockVectorDerivative Y.dial hr hv s (1, 0)
        let P := (-Complex.I) • postdriveClockVectorDerivative Y.dial hr hv s (0, 1)
        HasDerivAt (fun t => A (φ t)) (A D) s ∧
          A P = clockTick Y (A (φ s)) ∧
          Complex.I • A D - clockTick Y (A (φ s)) = A (Complex.I • D - P) := by
  obtain ⟨U, hU, hK⟩ := autonomous_fourier_compression Y hC
  exact ⟨U, hK, fun _ hs => postdriveClock_projected_transport Y hR U hU hv hs⟩

end QG.Scalar.Records
