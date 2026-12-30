import QG.Scalar.Geometry.Normalization.WeakSlope
import QG.Scalar.Geometry.Normalization.DifferenceCalculus

/-! Strong differentiation of returned station columns from continuous
physical velocities, tested against all amplitude directions. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Scalar.Geometry.Dirichlet QG.Scalar.Geometry.DifferenceProof

set_option autoImplicit false

private theorem stationNorm_le_of_skew {f : Amp} (hf : Amplitude f) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ a, Amplitude a → |(pairAmp f a).im| ≤ M * normAmp a) : normAmp f ≤ M := by
  have hi := h (Complex.I • f) (amplitude_smul _ hf)
  rw [pair_smul_right, Complex.I_mul_im, pairSelfRe hf, abs_of_nonneg (sq_nonneg _),
    ← ampLp_norm (amplitude_smul _ hf), ampLp_smul _ hf, norm_smul, Complex.norm_I, one_mul,
    ampLp_norm hf] at hi
  by_contra! hn
  exact (not_lt_of_ge hi) (by rw [pow_two]; exact mul_lt_mul_of_pos_right hn (hM.trans_lt hn))

private theorem stationSlope_skew {g v : ℝ → Amp} {t s ε : ℝ}
    (hs : s ≠ 0) {U : Set ℝ} (hU : Convex ℝ U) (ht : t ∈ U) (hu : t+s ∈ U)
    (hg : ∀ u, Amplitude (g u)) (hv : ∀ u, Amplitude (v u))
    (he : ∀ u ∈ U, normAmp (v u - v t) ≤ ε)
    (hd : ∀ u ∈ U, ∀ a, Amplitude a → HasDerivAt
      (fun p => (pairAmp (g p) a).im) (pairAmp (v u) a).im u)
    (a : Amp) (ha : Amplitude a) :
    |(pairAmp (s⁻¹ • (g (t+s) - g t) - v t) a).im| ≤ ε * normAmp a := by
  let f (u : ℝ) := (pairAmp (g u) a).im - u * (pairAmp (v t) a).im
  let d (u : ℝ) := (pairAmp (v u - v t) a).im
  have hder (u : ℝ) (h : u ∈ U) : HasDerivWithinAt f (d u) U u := by
    rw [show d u = (pairAmp (v u) a).im - (pairAmp (v t) a).im from
      by unfold d; rw [pair_sub_left (hv u) (hv t) ha, Complex.sub_im]]
    apply HasDerivAt.hasDerivWithinAt
    simpa only [one_mul] using!
      (hd u h a ha).sub ((hasDerivAt_id' u).mul_const (pairAmp (v t) a).im)
  have hbound (u : ℝ) (h : u ∈ U) : ‖d u‖ ≤ ε * normAmp a := by
    rw [Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm _).trans ((pair_bound (amplitude_sub (hv u) (hv t)) ha).trans
      (mul_le_mul_of_nonneg_right (he u h) (Real.sqrt_nonneg _)))
  have hm := hU.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound ht hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at hm
  rw [pair_sub_left (amplitudeReal _ (amplitude_sub (hg _) (hg _))) (hv t) ha, pairRealLeft,
    pair_sub_left (hg _) (hg _) ha, Complex.sub_im, Complex.im_ofReal_mul, Complex.sub_im]
  have hid : s⁻¹ * ((pairAmp (g (t+s)) a).im - (pairAmp (g t) a).im) -
      (pairAmp (v t) a).im = s⁻¹ * (f (t+s) - f t) := by
    unfold f
    field_simp
    ring
  rw [hid, abs_mul, abs_inv]
  exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq
    (by rw [mul_left_comm, inv_mul_cancel₀ (abs_ne_zero.mpr hs), mul_one])

theorem stationStrongDerivative_of_skew {g v : ℝ → Amp} {t : ℝ}
    (hg : ∀ u, Amplitude (g u)) (hv : ∀ u, Amplitude (v u))
    (hc : ContinuousAt (fun u => ampLp (v u)) t)
    (hd : ∀ᶠ u in 𝓝 t, ∀ a, Amplitude a → HasDerivAt
      (fun p => (pairAmp (g p) a).im) (pairAmp (v u) a).im u) :
    L2Limit (𝓝[≠] (0 : ℝ)) (fun s => s⁻¹ • (g (t+s) - g t)) (v t) := by
  have hs (s : ℝ) := amplitudeReal s⁻¹ (amplitude_sub (hg (t+s)) (hg t))
  refine ⟨hv t,.of_forall hs,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp
    ((Metric.tendsto_nhds.mp hc (ε/2) (half_pos hε)).and hd)
  have hnear : ∀ᶠ s in 𝓝[≠] (0 : ℝ), s ∈ Metric.ball 0 r :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr)
  filter_upwards [hnear, self_mem_nhdsWithin] with s hs' hne
  have hu : t + s ∈ Metric.ball t r := by
    simpa only [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, sub_zero] using hs'
  have he (u : ℝ) (hu : u ∈ Metric.ball t r) : normAmp (v u - v t) ≤ ε / 2 := by
    rw [← ampLp_norm (amplitude_sub (hv u) (hv t)), ampLp_sub (hv u) (hv t), ← dist_eq_norm]
    exact (h hu).1.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ normAmp (s⁻¹ • (g (t+s)-g t) - v t) from Real.sqrt_nonneg _)]
  exact lt_of_le_of_lt (stationNorm_le_of_skew (amplitude_sub (hs s) (hv t)) (half_pos hε).le
    (stationSlope_skew hne (convex_ball t r) (Metric.mem_ball_self hr) hu hg hv he
      (fun _ hq => (h hq).2))) (half_lt_self hε)

end QG.Scalar.Measurements.Stations
