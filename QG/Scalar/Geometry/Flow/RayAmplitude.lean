import QG.Scalar.Geometry.Flow.AmplitudeLimit
import QG.Scalar.Geometry.Flow.AmplitudeCurve
import QG.Scalar.Geometry.Flow.TangentAmplitude
import QG.Scalar.Geometry.Flow.AmplitudeCore

/-! Physical amplitude limits for rays of initial data. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet.PhaseGradient
open ScalarModel Boson Canonical Canonical.BH.RegularFlow Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 3200000

variable {c : Constants} {B : StationaryEnergy c}

private theorem toAmp_sub_eq (c : Constants) (f g : Amp) :
    toAmp c (f - g) = toAmp c f - toAmp c g := by
  funext k
  exact smul_sub _ _ _

private theorem toAmp_congr (c : Constants) {f g : Amp} (h : f =ᵐ[volume] g) :
    toAmp c f =ᵐ[volume] toAmp c g := by
  filter_upwards [h] with k hk
  simp only [toAmp, weightedAmp, hk]

private theorem amplitude_congr {f g : Amp} (h : f =ᵐ[volume] g) (hf : Amplitude f) : Amplitude g := by
  refine ⟨fun i => (memLp_congr_ae (h.fun_comp fun z => z i)).mp (hf.1 i), ?_⟩
  filter_upwards [h, hf.2] with k hk hs
  exact hk ▸ hs

private theorem vectorField_sub_eq (f g : Amp) :
    vectorField (f - g) = vectorField f - vectorField g := by
  funext k i
  simp only [vectorField, Pi.sub_apply, mul_sub]

private theorem vectorField_quotient (a : ℝ) (f g : Amp) :
    vectorField (variationQuotient a f g) = variationQuotient a (vectorField f) (vectorField g) := by
  funext k i
  simp only [vectorField, variationQuotient, Pi.sub_apply, Pi.smul_apply, Complex.real_smul]
  ring

private theorem quotient_time_derivative {r T : ℝ} {grad : Amp → Amp} {x y : Amp} {u v : ℝ → Amp}
    (hu : solves r grad x u T) (hv : solves r grad y v T) (a : ℝ) {t : ℝ} (ht : t ∈ Icc (-T) T) :
    HasDerivAt (fun τ => coordinates 0 (variationQuotient a (u τ) (v τ)))
      (coordinates 0 (vectorField (variationQuotient a (grad (u t)) (grad (v t))))) t := by
  have hdu := solves_coordinates_hasDerivAt hu 0 t ht
  have hdv := solves_coordinates_hasDerivAt hv 0 t ht
  have hU := ((hu.2 t ht).2.2 0).1
  have hV := ((hv.2 t ht).2.2 0).1
  rw [vectorField_quotient, variationQuotient, coordinates_smul _ (x_sub hU hV), coordinates_sub hU hV]
  apply ((hdu.sub hdv).const_smul a⁻¹).congr_of_eventuallyEq
  filter_upwards [solves_eventually_X hu 0 ht, solves_eventually_X hv 0 ht] with τ hU' hV'
  rw [variationQuotient, coordinates_smul _ (x_sub hU' hV'), coordinates_sub hU' hV']
  rfl

/-- A physical initial quotient limit propagates along a solved ray when
the solution quotients converge in the order-two phase coordinates to a tangent. -/
theorem ray_amplitude (G : PhaseGradient B) {r T ρ : ℝ} {x : ℝ → Amp} {u : ℝ → ℝ → Amp}
    {w : Amp} {v : ℝ → Amp} (hr : r ≤ G.radius) (hρ : 0 < ρ)
    (hu : ∀ h : ℝ, |h| ≤ ρ → solves r G.grad (x h) (u h) T) (hvt : G.Tangent (u 0) v T)
    (hw : AmpCore c w) (hi : v 0 =ᵐ[volume] w)
    (hinit : L2Limit (𝓝[≠] (0 : ℝ)) (fun h => toAmp c (variationQuotient h (x h) (x 0))) (toAmp c w))
    (hlim : TendstoUniformlyOn (fun h t => coordinates 2 (variationQuotient h (u h t) (u 0 t)))
      (coordinates 2 ∘ v) (𝓝[≠] 0) (Icc (-T) T)) :
    ∀ t, |t| ≤ T → L2Limit (𝓝[≠] (0 : ℝ))
      (fun h => toAmp c (variationQuotient h (u h t) (u 0 t))) (toAmp c (v t)) := by
  intro t ht
  let J := Icc (-T) T
  let q (h s : ℝ) := variationQuotient h (u h s) (u 0 s)
  let g (h s : ℝ) := variationQuotient h (G.grad (u h s)) (G.grad (u 0 s))
  let V (s : ℝ) := G.linearization (u 0 s) (v s)
  let E (h s : ℝ) := g h s - V s
  have htJ : t ∈ J := abs_le.mp ht
  have hzJ : (0 : ℝ) ∈ J := abs_le.mp (abs_zero.le.trans ((abs_nonneg t).trans ht))
  have hzero : |(0 : ℝ)| ≤ ρ := abs_zero.le.trans hρ.le
  have hstep : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |h| ≤ ρ := by
    have hnear : ∀ᶠ h in 𝓝[≠] (0 : ℝ), h ∈ Metric.ball (0 : ℝ) ρ :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hρ)
    exact hnear.mono fun h hh =>
      (show |h| < ρ by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hh).le
  have h0 := hu 0 hzero
  have hv (s : ℝ) (hs : s ∈ J) := hvt s (abs_le.mpr hs)
  have hq (h : ℝ) (hh : |h| ≤ ρ) (s : ℝ) (hs : s ∈ J) (m : ℕ) : X m (q h s) :=
    variationQuotient_X h (((hu h hh).2 s hs).2.1 m) ((h0.2 s hs).2.1 m)
  have hq₀ (h : ℝ) (hh : |h| ≤ ρ) : q h 0 =ᵐ[volume] variationQuotient h (x h) (x 0) := by
    filter_upwards [(hu h hh).1, h0.1] with k hk hk₀
    simp only [q, variationQuotient, Pi.sub_apply, Pi.smul_apply, hk, hk₀]
  obtain ⟨hgLim, _⟩ := G.gradient_quotient_limit hr hρ hu hlim
  have hgX (h s : ℝ) : X 2 (g h s) := variationQuotient_X h (G.grad_X _) (G.grad_X _)
  have hVX (s : ℝ) : X 2 (V s) := G.linearization_X _ _
  let C := Real.sqrt (Fintype.card Component)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hvA : Amplitude (toAmp c (v t)) :=
    (G.tangent_amplitude hr h0 hvt (amplitude_congr (toAmp_congr c hi.symm) hw.2)).1 t ht
  have herr (ε : ℝ) (hε : 0 < ε) : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      Amplitude (toAmp c (q h t - v t)) ∧ normAmp (toAmp c (q h t - v t)) < ε := by
    let K := C * (Real.sqrt c.hbar)⁻¹ * |t|
    have hK : 0 ≤ K := mul_nonneg (mul_nonneg hC (inv_nonneg.mpr (Real.sqrt_nonneg _))) (abs_nonneg _)
    have hden : 0 < K * C + 1 := by positivity
    let η := (ε / 2) / (K * C + 1)
    have hη : 0 < η := div_pos (half_pos hε) hden
    have hiSmall : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
        normAmp (toAmp c (variationQuotient h (x h) (x 0)) - toAmp c w) < ε / 2 :=
      hinit.2.2.eventually (gt_mem_nhds (half_pos hε))
    filter_upwards [hstep, hinit.2.1, hiSmall, Metric.tendstoUniformlyOn_iff.mp hgLim η hη]
      with h hh hiA hiClose he
    let f (s : ℝ) := q h s - v s
    have hE (s : ℝ) (hs : s ∈ J) : X 2 (E h s) ∧ xNorm 2 (E h s) ≤ C * η := by
      have hX := x_sub (hgX h s) (hVX s)
      refine ⟨hX, (xNorm_le_coordinates hX).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
      change ‖coordinates 2 (g h s - V s)‖ ≤ η
      rw [coordinates_sub (hgX h s) (hVX s), ← dist_eq_norm, dist_comm]
      exact (he s hs).le
    have hfd (s : ℝ) (hs : s ∈ J) :
        HasDerivWithinAt (coordinates 0 ∘ f) (coordinates 0 (vectorField (E h s))) J s := by
      have hqD := (quotient_time_derivative (hu h hh) h0 h hs).hasDerivWithinAt (s := J)
      have hvD := ((hv s hs).2 0).hasDerivWithinAt (s := J)
      have hG := vectorField_X0 (hgX h s)
      have hV := vectorField_X0 (hVX s)
      dsimp only [E]
      rw [vectorField_sub_eq, coordinates_sub hG hV]
      apply (hqD.sub hvD).congr
      · exact fun τ hτ => coordinates_sub (hq h hh τ hτ 0) ((hv τ hτ).1 0)
      · exact coordinates_sub (hq h hh s hs 0) ((hv s hs).1 0)
    obtain ⟨hinc, hnorm⟩ := amplitude_of_velocity_bound_within c (f := f) (g := E h)
      (fun s hs => x_sub (hq h hh s hs 0) ((hv s hs).1 0)) hE hfd t 0 htJ hzJ
    have hf₀ : toAmp c (f 0) =ᵐ[volume] toAmp c (variationQuotient h (x h) (x 0)) - toAmp c w := by
      rw [show f 0 = q h 0 - v 0 from rfl, toAmp_sub_eq]
      filter_upwards [toAmp_congr c (hq₀ h hh), toAmp_congr c hi] with k hk hk'
      simp only [Pi.sub_apply, hk, hk']
    have hf₀A := amplitude_congr hf₀.symm (amplitude_sub hiA hinit.1)
    have hf₀Small : normAmp (toAmp c (f 0)) < ε / 2 := by
      rw [normAmp, realFrame_pair_congr hf₀ hf₀]
      exact hiClose
    have hsum : toAmp c (f t - f 0) + toAmp c (f 0) = toAmp c (f t) := by
      rw [toAmp_sub_eq, sub_add_cancel]
    have hadd := amplitude_add hinc hf₀A
    refine ⟨hsum ▸ hadd, ?_⟩
    have htriangle : normAmp (toAmp c (f t)) ≤
        normAmp (toAmp c (f t - f 0)) + normAmp (toAmp c (f 0)) := by
      rw [← hsum, ← ampLp_norm hadd, ampLp_add hinc hf₀A, ← ampLp_norm hinc, ← ampLp_norm hf₀A]
      exact norm_add_le _ _
    have hincSmall : normAmp (toAmp c (f t - f 0)) < ε / 2 := by
      calc
        _ ≤ C * ((Real.sqrt c.hbar)⁻¹ * (C * η)) * |t - 0| := hnorm
        _ = (K * C) * η := by rw [sub_zero]; dsimp only [K]; ring
        _ < (K * C + 1) * η := mul_lt_mul_of_pos_right (lt_add_one _) hη
        _ = ε / 2 := mul_div_cancel₀ _ hden.ne'
    exact htriangle.trans_lt ((add_lt_add hincSmall hf₀Small).trans_eq (add_halves ε))
  refine ⟨hvA, ?_, ?_⟩
  · filter_upwards [herr 1 zero_lt_one] with h hh
    have h := amplitude_add hh.1 hvA
    rw [toAmp_sub_eq, sub_add_cancel] at h
    exact h
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [herr ε hε] with h hh
    rw [Real.dist_eq, sub_zero]
    change |normAmp (toAmp c (q h t) - toAmp c (v t))| < ε
    have hnonneg : 0 ≤ normAmp (toAmp c (q h t) - toAmp c (v t)) := Real.sqrt_nonneg _
    rw [abs_of_nonneg hnonneg, ← toAmp_sub_eq]
    exact hh.2

end QG.Scalar.Geometry.Dirichlet.PhaseGradient
