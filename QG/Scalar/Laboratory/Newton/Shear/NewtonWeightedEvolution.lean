import QG.Scalar.Laboratory.Newton.Shear.NewtonWeightedIncrements

/-! Strong differentiation in a weighted amplitude norm with a uniform velocity tail. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Canonical.BH.RegularFlow
open private weighted_amp_mono bounded_weight_amplitude bounded_weight_map bounded_weight_map_apply
  from QG.Scalar.Laboratory.Newton.Shear.NewtonWeightedIncrements
open private xWeight_zero_eq from QG.Scalar.Geometry.Flow.AmplitudeCurve

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

/-- A uniform tail bound on the weighted velocity promotes the bounded
multiplier derivatives to the full weighted amplitude derivative. -/
theorem newton_weighted_evolution {T M : ℝ} {y v : ℝ → Amp} {w : Space3 → ℝ}
    (hw : Measurable w) (hn : ∀ k, 0 ≤ w k) (hM : 0 ≤ M)
    (hy : ∀ t, |t| ≤ T → X 0 (y t)) (hv : ∀ t, |t| ≤ T → X 0 (v t))
    (hd : ∀ t, |t| ≤ T → HasDerivAt (fun s => coordinates 0 (y s)) (coordinates 0 (v t)) t)
    (hb : ∀ t, |t| ≤ T → Amplitude (weightAmp w (v t)) ∧ normAmp (weightAmp w (v t)) ≤ M)
    (initial : Amplitude (weightAmp w (y 0)))
    (tail : ∀ ε > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ t, |t| ≤ T →
      normAmp (weightAmp (fun k => w k - min K (w k)) (v t)) ≤ ε) :
    ∀ t, |t| < T → HasDerivAt (fun s => ampLp (weightAmp w (y s))) (ampLp (weightAmp w (v t))) t := by
  intro t ht
  have hT : 0 ≤ T := (abs_nonneg t).trans ht.le
  have hY (s : ℝ) (hs : |s| ≤ T) : Amplitude (weightAmp w (y s)) := by
    have hinc := (newton_weighted_increments hw hn hM hy hv hd hb s hs 0 (by simpa)).1
    simpa only [weightAmp_sub, sub_add_cancel] using amplitude_add hinc initial
  have hNear : ∀ᶠ s : ℝ in 𝓝 t, |s| ≤ T := by
    have hOpen : IsOpen {s : ℝ | |s| < T} := isOpen_lt continuous_abs continuous_const
    have hEventually : ∀ᶠ s : ℝ in 𝓝 t, |s| < T := hOpen.mem_nhds ht
    exact hEventually.mono fun _ hs => hs.le
  let F (s : ℝ) := ampLp (weightAmp w (y s))
  let V := ampLp (weightAmp w (v t))
  let q (h : ℝ) := h⁻¹ • (F (t + h) - F t)
  change HasDerivAt F V t
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  change Tendsto q (𝓝[≠] 0) (𝓝 V)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε₄ : 0 < ε / 4 := by positivity
  obtain ⟨K, hK, hTail⟩ := tail (ε / 4) hε₄
  let c (k : Space3) := min K (w k)
  let e (k : Space3) := w k - c k
  have hc : Measurable c := measurable_const.min hw
  have hc₀ (k : Space3) : 0 ≤ c k := le_min hK (hn k)
  have hcK (k : Space3) : |c k| ≤ K := by
    rw [abs_of_nonneg (hc₀ k)]
    exact min_le_left _ _
  have he : Measurable e := hw.sub hc
  have he₀ (k : Space3) : 0 ≤ e k := sub_nonneg.mpr (min_le_right _ _)
  have hew (k : Space3) : |e k| ≤ |w k| := by
    rw [abs_of_nonneg (he₀ k), abs_of_nonneg (hn k)]
    exact sub_le_self _ (hc₀ k)
  have hTailVel (s : ℝ) (hs : |s| ≤ T) :
      Amplitude (weightAmp e (v s)) ∧ normAmp (weightAmp e (v s)) ≤ ε / 4 := by
    have hA : Amplitude (v s) := by simpa only [X, xWeight_zero_eq] using hv s hs
    exact ⟨(weighted_amp_mono hA he (hb s hs).1 hew).1, hTail s hs⟩
  have hTailY (s : ℝ) (hs : |s| ≤ T) : Amplitude (weightAmp e (y s)) := by
    have hA : Amplitude (y s) := by simpa only [X, xWeight_zero_eq] using hy s hs
    exact (weighted_amp_mono hA he (hY s hs) hew).1
  have hSplit (f : Amp) (hf : Amplitude (weightAmp w f)) (hfC : Amplitude (weightAmp c f)) :
      ampLp (weightAmp w f) - ampLp (weightAmp c f) = ampLp (weightAmp e f) := by
    rw [← ampLp_sub hf hfC]
    congr 1
    funext k
    simp only [e, weightAmp, Pi.sub_apply, Complex.ofReal_sub, sub_smul]
  let G (s : ℝ) := ampLp (weightAmp c (y s))
  let U := ampLp (weightAmp c (v t))
  let qC (h : ℝ) := h⁻¹ • (G (t + h) - G t)
  let L := bounded_weight_map hc hcK
  have hG : HasDerivAt G U t := by
    have h := L.hasFDerivAt.comp_hasDerivAt t (hd t ht.le)
    rw [show L (coordinates 0 (v t)) = U from bounded_weight_map_apply hc hcK (hv t ht.le)] at h
    exact h.congr_of_eventuallyEq (hNear.mono fun s hs =>
      (bounded_weight_map_apply hc hcK (hy s hs)).symm)
  have hNear' : ∀ᶠ h : ℝ in 𝓝[≠] (0 : ℝ), |t + h| ≤ T := by
    have hTranslate : Continuous (fun h : ℝ => t + h) := continuous_const.add continuous_id
    have hcont : Tendsto (fun h : ℝ => t + h) (𝓝 (0 : ℝ)) (𝓝 t) := by
      simpa only [add_zero] using hTranslate.tendsto 0
    exact nhdsWithin_le_nhds (hcont.eventually hNear)
  have hV : dist U V ≤ ε / 4 := by
    rw [dist_comm, dist_eq_norm]
    change ‖ampLp (weightAmp w (v t)) - ampLp (weightAmp c (v t))‖ ≤ _
    rw [hSplit (v t) (hb t ht.le).1 (bounded_weight_amplitude hc hcK (hv t ht.le)),
      ampLp_norm (hTailVel t ht.le).1]
    exact (hTailVel t ht.le).2
  have hQ : ∀ᶠ h in 𝓝[≠] (0 : ℝ), dist (qC h) U < ε / 4 :=
    Metric.tendsto_nhds.mp hG.tendsto_slope_zero _ hε₄
  filter_upwards [hQ, hNear', self_mem_nhdsWithin] with h hq hs hne
  have hne' : h ≠ 0 := hne
  obtain ⟨hAmp, hInc⟩ := newton_weighted_increments he he₀ hε₄.le hy hv hd hTailVel (t + h) hs t ht.le
  have hQC : q h - qC h = h⁻¹ • ampLp (weightAmp e (y (t + h) - y t)) := by
    change h⁻¹ • (ampLp (weightAmp w (y (t + h))) - ampLp (weightAmp w (y t))) -
      h⁻¹ • (ampLp (weightAmp c (y (t + h))) - ampLp (weightAmp c (y t))) = _
    rw [← smul_sub, sub_sub_sub_comm,
      hSplit _ (hY _ hs) (bounded_weight_amplitude hc hcK (hy _ hs)),
      hSplit _ (hY _ ht.le) (bounded_weight_amplitude hc hcK (hy _ ht.le)),
      ← ampLp_sub (hTailY _ hs) (hTailY _ ht.le), ← weightAmp_sub]
  have hdist : dist (q h) (qC h) ≤ ε / 4 := by
    rw [dist_eq_norm, hQC, norm_smul, Real.norm_eq_abs, ampLp_norm hAmp]
    calc
      _ ≤ |h⁻¹| * (ε / 4 * |t + h - t|) := mul_le_mul_of_nonneg_left hInc (abs_nonneg _)
      _ = ε / 4 := by
        rw [add_sub_cancel_left, abs_inv, mul_left_comm, inv_mul_cancel₀ (abs_ne_zero.mpr hne'), mul_one]
  exact (dist_triangle4 (q h) (qC h) U V).trans_lt (by linarith only [hdist, hq, hV, hε])

end QG.Scalar.Laboratory
