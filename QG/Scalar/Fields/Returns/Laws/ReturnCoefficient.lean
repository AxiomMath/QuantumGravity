import QG.Canonical.Returns
import QG.Scalar.Fields.Operators.Continuity
import Mathlib.Analysis.Calculus.Taylor

/-! Identification and almost-everywhere uniqueness of the quadratic return coefficient. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields
open ScalarModel Boson

private theorem weightedAmp_quadratic_sub (w : Space3 → ℝ) (y r : Amp) (b : ℝ) :
    weightedAmp (y - b ^ 2 • r) w = weightedAmp y w - b ^ 2 • weightedAmp r w := by
  funext k
  change w k • (y k - b ^ 2 • r k) = w k • y k - b ^ 2 • (w k • r k)
  rw [smul_sub, smul_comm (w k)]

private theorem toAmp_toEnergy_ae (c : Constants) (r : Amp) :
    toAmp c (toEnergy c r) =ᵐ[volume] r := by
  filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
  have hn : 0 < Real.sqrt (c.hbar * ‖k‖) :=
    Real.sqrt_pos.2 (mul_pos c.quantum (norm_pos_iff.mpr hk))
  simp only [toAmp, toEnergy, weightedAmp, smul_smul, inv_mul_cancel₀ hn.ne', one_smul]

private theorem amplitude_of_ae_eq {f g : Amp} (hf : Amplitude f) (h : f =ᵐ[volume] g) :
    Amplitude g := by
  refine ⟨fun i => (hf.1 i).ae_eq (h.mono fun _ hk => congrFun hk i), ?_⟩
  filter_upwards [hf.2, h] with k hk he
  rwa [← he]

private theorem normAmp_ae_eq {f g : Amp} (h : f =ᵐ[volume] g) : normAmp f = normAmp g := by
  rw [normAmp, normAmp, realFrame_pair_congr h h]

private theorem normAmp_real_smul (a : ℝ) {f : Amp} (hf : Amplitude f) :
    normAmp (a • f) = |a| * normAmp f := by
  change normAmp ((a : ℂ) • f) = _
  rw [← ampLp_norm (amplitude_smul _ hf), ampLp_smul _ hf, norm_smul,
    Complex.norm_real, Real.norm_eq_abs, ampLp_norm hf]

private theorem normalized_quadratic_l2 {u : ℝ → Amp} {r : Amp} (hr : Amplitude r)
    {B : ℝ} (h : ∀ᶠ b in 𝓝[≠] (0 : ℝ),
      Amplitude (u b - b ^ 2 • r) ∧ normAmp (u b - b ^ 2 • r) ≤ B * |b| ^ 3) :
    L2Limit (𝓝[≠] (0 : ℝ)) (fun b => (b ^ 2)⁻¹ • u b) r := by
  have hdiff : ∀ᶠ b in 𝓝[≠] (0 : ℝ),
      Amplitude ((b ^ 2)⁻¹ • u b - r) ∧ normAmp ((b ^ 2)⁻¹ • u b - r) ≤ B * |b| := by
    filter_upwards [h, self_mem_nhdsWithin] with b hb hn
    have hne : b ≠ 0 := hn
    have he : (b ^ 2)⁻¹ • u b - r = (b ^ 2)⁻¹ • (u b - b ^ 2 • r) := by
      rw [smul_sub, inv_smul_smul₀ (pow_ne_zero 2 hne)]
    rw [he]
    refine ⟨line_valid hb.1 _, ?_⟩
    rw [normAmp_real_smul _ hb.1, abs_inv, abs_pow]
    calc
      _ ≤ (|b| ^ 2)⁻¹ * (B * |b| ^ 3) :=
        mul_le_mul_of_nonneg_left hb.2 (by positivity)
      _ = _ := by field_simp [abs_ne_zero.mpr hne]
  refine ⟨hr, hdiff.mono (fun b hb => ?_), ?_⟩
  · change Amplitude ((b ^ 2)⁻¹ • u b)
    rw [← sub_add_cancel ((b ^ 2)⁻¹ • u b) r]
    exact amplitude_add hb.1 hr
  have habs : Tendsto (fun b : ℝ => |b|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa only [abs_zero] using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  exact squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) (hdiff.mono fun _ hb => hb.2)
    (by simpa only [mul_zero] using habs.const_mul B)

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {d : History} {r s : Amp}

/-- The ordinary amplitude of a return wave has the given quadratic coefficient. -/
theorem return_amplitude_l2 (hr : Canonical.ReturnWave e d r) :
    L2Limit (𝓝[≠] (0 : ℝ)) (fun b => (b ^ 2)⁻¹ • toAmp c (Canonical.follow e (scaled b d))) r := by
  obtain ⟨B, hB⟩ := hr.2.2 0
  apply normalized_quadratic_l2 (B := B) hr.1
  filter_upwards [hB] with b hb
  let y := Canonical.follow e (scaled b d)
  let u := y - b ^ 2 • toEnergy c r
  obtain ⟨_, hu, _, hn⟩ := hb
  have he : toAmp c u =ᵐ[volume] toAmp c y - b ^ 2 • r := by
    change weightedAmp (y - b ^ 2 • toEnergy c r) _ =ᵐ[volume] toAmp c y - b ^ 2 • r
    rw [weightedAmp_quadratic_sub]
    filter_upwards [toAmp_toEnergy_ae c r] with k hk
    change toAmp c y k - b ^ 2 • toAmp c (toEnergy c r) k = toAmp c y k - b ^ 2 • r k
    rw [hk]
  refine ⟨amplitude_of_ae_eq hu he, ?_⟩
  change normAmp (toAmp c y - b ^ 2 • r) ≤ _
  rw [← normAmp_ae_eq he]
  exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hn

/-- The same quadratic coefficient appears in every fixed weighted energy norm. -/
theorem return_weighted_l2 (hr : Canonical.ReturnWave e d r) (n : ℕ) :
    L2Limit (𝓝[≠] (0 : ℝ))
      (fun b => (b ^ 2)⁻¹ • xWeight n (Canonical.follow e (scaled b d)))
      (xWeight n (toEnergy c r)) := by
  obtain ⟨B, hB⟩ := hr.2.2 n
  apply normalized_quadratic_l2 (B := B) (hr.2.1 n)
  filter_upwards [hB] with b hb
  let y := Canonical.follow e (scaled b d)
  let u := y - b ^ 2 • toEnergy c r
  obtain ⟨_, _, hu, hn⟩ := hb
  have he : xWeight n u = xWeight n y - b ^ 2 • xWeight n (toEnergy c r) :=
    weightedAmp_quadratic_sub _ _ _ _
  refine ⟨he ▸ hu, ?_⟩
  change normAmp (xWeight n y - b ^ 2 • xWeight n (toEnergy c r)) ≤ _
  rw [← he]
  exact (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hn

private theorem l2_tendsto_ampLp {ι : Type} {l : Filter ι} {u : ι → Amp} {f : Amp}
    (h : L2Limit l u f) : Tendsto (fun i => ampLp (u i)) l (𝓝 (ampLp f)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine h.2.2.congr' (h.2.1.mono fun i hi => ?_)
  change normAmp (u i - f) = dist (ampLp (u i)) (ampLp f)
  rw [dist_eq_norm, ← ampLp_sub hi h.1, ampLp_norm (amplitude_sub hi h.1)]

/-- Any other coefficient obtained by the quadratic amplitude limit agrees
with the return wave almost everywhere. -/
theorem return_coefficient_unique (hr : Canonical.ReturnWave e d r)
    (hs : L2Limit (𝓝[≠] (0 : ℝ))
      (fun b => (b ^ 2)⁻¹ • toAmp c (Canonical.follow e (scaled b d))) s) :
    r =ᵐ[volume] s := by
  have he := tendsto_nhds_unique (l2_tendsto_ampLp (return_amplitude_l2 hr)) (l2_tendsto_ampLp hs)
  have hrep := frameRep_ampLp hr.1
  rw [he] at hrep
  exact hrep.symm.trans (frameRep_ampLp hs.1)

theorem return_wave_unique (hr : Canonical.ReturnWave e d r) (hs : Canonical.ReturnWave e d s) :
    r =ᵐ[volume] s :=
  return_coefficient_unique hr (return_amplitude_l2 hs)

theorem return_wave_tensorOnly_iff (hr : Canonical.ReturnWave e d r)
    (hs : Canonical.ReturnWave e d s) : TensorOnly r ↔ TensorOnly s := by
  have he := return_wave_unique hr hs
  constructor
  · intro ht
    filter_upwards [he, ht] with k hk ht
    rwa [← hk]
  · intro ht
    filter_upwards [he, ht] with k hk ht
    rwa [hk]

/-- For a twice continuously differentiable ordinary amplitude curve, the
quadratic return coefficient is half its second derivative in amplitude L². -/
theorem return_half_second_deriv (hr : Canonical.ReturnWave e d r)
    (hC : ContDiffAt ℝ 2 (fun b : ℝ => ampLp (toAmp c (Canonical.follow e (scaled b d)))) 0) :
    ampLp r = (2 : ℝ)⁻¹ • iteratedDeriv 2
      (fun b : ℝ => ampLp (toAmp c (Canonical.follow e (scaled b d)))) 0 := by
  let u (b : ℝ) := toAmp c (Canonical.follow e (scaled b d))
  let F (b : ℝ) := ampLp (u b)
  change ContDiffAt ℝ 2 F 0 at hC
  change ampLp r = (2 : ℝ)⁻¹ • iteratedDeriv 2 F 0
  have hu : L2Limit (𝓝[≠] (0 : ℝ)) (fun b => (b ^ 2)⁻¹ • u b) r := return_amplitude_l2 hr
  have hquot : Tendsto (fun b : ℝ => (b ^ 2)⁻¹ • F b) (𝓝[≠] (0 : ℝ)) (𝓝 (ampLp r)) := by
    refine (l2_tendsto_ampLp hu).congr' ?_
    filter_upwards [hu.2.1, self_mem_nhdsWithin] with b hb hn
    have hne : b ≠ 0 := hn
    have hv : Amplitude (u b) := by
      rw [← smul_inv_smul₀ (pow_ne_zero 2 hne) (u b)]
      exact line_valid hb _
    exact ampLp_smul (((b ^ 2)⁻¹ : ℝ) : ℂ) hv
  have ht : Tendsto (fun b : ℝ => b) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hF0 : Tendsto F (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hlim := (ht.pow 2).smul hquot
    rw [zero_pow (by decide : 2 ≠ 0), zero_smul] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with b hn
    have hne : b ≠ 0 := hn
    exact smul_inv_smul₀ (pow_ne_zero 2 hne) (F b)
  have hzero : F 0 = 0 :=
    tendsto_nhds_unique (hC.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hF0
  have hder : HasDerivAt F 0 0 := by
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    simp only [zero_add, hzero, sub_zero]
    have hlim := ht.smul hquot
    rw [zero_smul] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with b hn
    have hne : b ≠ 0 := hn
    change b • ((b ^ 2)⁻¹ • F b) = b⁻¹ • F b
    rw [smul_smul]
    congr 1
    field_simp [hne]
  obtain ⟨t, htmem, htC⟩ := hC.contDiffOn (m := 2) le_rfl (by norm_num)
  obtain ⟨δ, hδ, hδt⟩ := Metric.mem_nhds_iff.mp htmem
  let q := Metric.ball (0 : ℝ) δ
  have hq : Convex ℝ q := convex_ball _ _
  have hq0 : (0 : ℝ) ∈ q := Metric.mem_ball_self hδ
  have hqd : UniqueDiffOn ℝ q := Metric.isOpen_ball.uniqueDiffOn
  have hfilter : (𝓝[≠] (0 : ℝ)) ≤ 𝓝[q] 0 :=
    le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hq0)))
  let m := (2 : ℝ)⁻¹ • iteratedDeriv 2 F 0
  have he (b : ℝ) : taylorWithinEval F 2 q 0 b = b ^ 2 • m := by
    have hi := iteratedDerivWithin_eq_iteratedDeriv (n := 1) hqd (hC.of_le (by norm_num)) hq0
    rw [taylorWithinEval_succ F 1, taylorWithinEval_succ F 0, taylor_within_zero_eval,
      hi, iteratedDeriv_one, hder.deriv, hzero, smul_zero, add_zero,
      iteratedDerivWithin_eq_iteratedDeriv hqd hC hq0]
    dsimp only [m]
    rw [smul_smul]
    norm_num [mul_comm]
  have hTaylor := (taylor_tendsto hq hq0 (htC.mono hδt)).mono_left hfilter
  simp only [sub_zero, he] at hTaylor
  have hrem : Tendsto (fun b : ℝ => (b ^ 2)⁻¹ • F b - m) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    refine hTaylor.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with b hn
    have hne : b ≠ 0 := hn
    change (b ^ 2)⁻¹ • (F b - b ^ 2 • m) = _
    rw [smul_sub, inv_smul_smul₀ (pow_ne_zero 2 hne)]
  exact sub_eq_zero.mp (tendsto_nhds_unique (hquot.sub_const m) hrem)

end QG.Scalar.Fields
