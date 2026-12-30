import QG.Canonical.Evolution
import QG.Boson.Cut

/-! Propagation of the unweighted amplitude norm along a canonical wait. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal
namespace QG.Scalar.Fields

open ScalarModel Boson

private def pointMul (w : Space3 → ℂ) (f : Amp) : Amp := fun k => w k • f k

private theorem pointMul_sub (w : Space3 → ℂ) (f g : Amp) :
    pointMul w (f - g) = pointMul w f - pointMul w g := by
  funext k
  exact smul_sub _ _ _

private theorem pointMul_real_smul (w : Space3 → ℂ) (t : ℝ) (f : Amp) :
    pointMul w (t • f) = t • pointMul w f := by
  funext k
  change w k • (t • f k) = t • (w k • f k)
  exact smul_comm _ _ _

private theorem pointMul_one (f : Amp) : pointMul (fun _ => 1) f = f := by
  funext k
  exact one_smul _ _

private theorem pointMul_comp (w v : Space3 → ℂ) (f : Amp) :
    pointMul w (pointMul v f) = pointMul (fun k => w k * v k) f := by
  funext k
  exact (mul_smul _ _ _).symm

private theorem pointMul_meas {w : Space3 → ℂ} (hw : Measurable w)
    {f : Amp} (hf : Amplitude f) (a : Component) :
    AEStronglyMeasurable (fun k => pointMul w f k a) volume :=
  hw.aestronglyMeasurable.mul (hf.1 a).aestronglyMeasurable

private theorem pointMul_bound {f : Amp} (hf : Amplitude f) {v w : Space3 → ℂ}
    (hw : Measurable w) (hv : Amplitude (pointMul v f)) {K : ℝ}
    (hK : ∀ k, ‖w k‖ ≤ K * ‖v k‖) :
    Amplitude (pointMul w f) ∧ normAmp (pointMul w f) ≤ K * normAmp (pointMul v f) := by
  have hvalid : Amplitude (pointMul w f) := by
    refine ⟨fun a => ((hv.1 a).norm.const_mul K).mono' (pointMul_meas hw hf a)
      (Eventually.of_forall fun k => ?_), ?_⟩
    · simp only [pointMul, Pi.smul_apply, smul_eq_mul, norm_mul]
      exact (mul_le_mul_of_nonneg_right (hK k) (norm_nonneg _)).trans_eq (mul_assoc _ _ _)
    · exact hf.2.mono fun k hk => screen_smul (w k) hk
  refine ⟨hvalid, ?_⟩
  rw [← ampLp_norm hvalid, ← ampLp_norm hv]
  classical
  simp only [ampLp, dite_eq_left hvalid, dite_eq_left hv]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(packFrame_memLp _ hvalid).coeFn_toLp, (packFrame_memLp _ hv).coeFn_toLp]
    with k hk hk'
  rw [hk, hk']
  change ‖WithLp.toLp 2 (w k • f k)‖ ≤ K * ‖WithLp.toLp 2 (v k • f k)‖
  simp only [WithLp.toLp_smul, norm_smul]
  exact (mul_le_mul_of_nonneg_right (hK k) (norm_nonneg _)).trans_eq (mul_assoc _ _ _)

private theorem pointMul_apply_bound {f : Amp} (hf : Amplitude f) {w : Space3 → ℂ}
    (hw : Measurable w) {K : ℝ} (hK : ∀ k, ‖w k‖ ≤ K) :
    Amplitude (pointMul w f) ∧ normAmp (pointMul w f) ≤ K * normAmp f := by
  have hv : Amplitude (pointMul (fun _ => 1) f) := by rwa [pointMul_one]
  simpa only [pointMul_one] using
    pointMul_bound hf hw hv (fun k => by simpa only [norm_one, mul_one] using hK k)

private def irWeight (c : Constants) (k : Space3) : ℝ := (Real.sqrt (c.hbar * ‖k‖))⁻¹

private def irCut (c : Constants) (n : ℕ) (k : Space3) : ℂ :=
  (min (n : ℝ) (irWeight c k) : ℝ)

private theorem irWeight_nonneg (c : Constants) (k : Space3) : 0 ≤ irWeight c k := by
  exact inv_nonneg.mpr (Real.sqrt_nonneg _)

private theorem irWeight_meas (c : Constants) : Measurable (irWeight c) :=
  ((Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_norm)).inv)

private theorem irCut_meas (c : Constants) (n : ℕ) : Measurable (irCut c n) :=
  Complex.continuous_ofReal.measurable.comp (measurable_const.min (irWeight_meas c))

private theorem irCut_norm (c : Constants) (n : ℕ) (k : Space3) :
    ‖irCut c n k‖ = min (n : ℝ) (irWeight c k) := by
  simp only [irCut, Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_nonneg (le_min (Nat.cast_nonneg _) (irWeight_nonneg c k))

private theorem irCut_valid {c : Constants} (n : ℕ) {f : Amp} (hf : Amplitude f) :
    Amplitude (pointMul (irCut c n) f) :=
  (pointMul_apply_bound hf (irCut_meas c n) (fun k => by rw [irCut_norm]; exact min_le_left _ _)).1

private theorem irWeight_velocity (c : Constants) (k : Space3) :
    irWeight c k * ‖k‖ = (Real.sqrt c.hbar)⁻¹ * Real.sqrt ‖k‖ := by
  have hr : (Real.sqrt ‖k‖)⁻¹ * ‖k‖ = Real.sqrt ‖k‖ := by
    by_cases hk : ‖k‖ = 0
    · simp [hk]
    · have hs : Real.sqrt ‖k‖ ≠ 0 :=
        (Real.sqrt_pos.2 (lt_of_le_of_ne (norm_nonneg k) (Ne.symm hk))).ne'
      calc
        _ = (Real.sqrt ‖k‖)⁻¹ * (Real.sqrt ‖k‖ * Real.sqrt ‖k‖) := by
          rw [← pow_two, Real.sq_sqrt (norm_nonneg k)]
        _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  rw [irWeight, Real.sqrt_mul c.quantum.le, mul_inv_rev]
  calc
    _ = (Real.sqrt c.hbar)⁻¹ * ((Real.sqrt ‖k‖)⁻¹ * ‖k‖) := by ring
    _ = _ := by rw [hr]

private theorem irCut_velocity_bound (c : Constants) (n : ℕ) (k : Space3) :
    ‖irCut c n k * (-Complex.I * (‖k‖ : ℂ))‖ ≤
      (Real.sqrt c.hbar)⁻¹ * ‖((bracket k ^ 2 : ℝ) : ℂ)‖ := by
  simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (norm_nonneg k), abs_of_nonneg (sq_nonneg (bracket k)),
    irCut_norm]
  calc
    _ ≤ irWeight c k * ‖k‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
    _ = (Real.sqrt c.hbar)⁻¹ * Real.sqrt ‖k‖ := irWeight_velocity c k
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
      rw [bracket, Real.sq_sqrt (by positivity)]
      apply (Real.sqrt_le_iff).mpr
      constructor
      · positivity
      · nlinarith [sq_nonneg (‖k‖ - 1 / 2), sq_nonneg (‖k‖ ^ 2)]

private theorem irCut_vectorField_bound {c : Constants} (n : ℕ) {f : Amp}
    (hf : Amplitude f) (hX : X 2 f) :
    normAmp (pointMul (irCut c n) (vectorField f)) ≤ (Real.sqrt c.hbar)⁻¹ * xNorm 2 f := by
  have hg : vectorField f = pointMul (fun k => -Complex.I * (‖k‖ : ℂ)) f := rfl
  have hv : xWeight 2 f = pointMul (fun k => ((bracket k ^ 2 : ℝ) : ℂ)) f := by
    funext k a
    simp only [xWeight, weightedAmp, pointMul, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  have hmeas : Measurable (fun k : Space3 => irCut c n k * (-Complex.I * (‖k‖ : ℂ))) :=
    (irCut_meas c n).mul (measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_norm))
  rw [hg, pointMul_comp, xNorm, hv]
  exact (pointMul_bound hf hmeas (hv ▸ hX) (irCut_velocity_bound c n)).2

private theorem weight_zero (f : Amp) : xWeight 0 f = f := by
  funext k
  simp [xWeight, weightedAmp]

private theorem raw_amp_of_X_two {f : Amp} (hf : X 2 f) : Amplitude f := by
  have hrep : f = pointMul (fun k => ((bracket k ^ 2 : ℝ)⁻¹ : ℝ)) (xWeight 2 f) := by
    funext k a
    have hk : bracket k ^ 2 ≠ 0 := by rw [bracket, Real.sq_sqrt (by positivity)]; positivity
    simp only [pointMul, xWeight, weightedAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hk, Complex.ofReal_one, one_mul]
  rw [hrep]
  apply (pointMul_apply_bound hf _ (K := 1) _).1
  · exact Complex.continuous_ofReal.measurable.comp
      (((Real.continuous_sqrt.measurable.comp
        (measurable_const.add (measurable_norm.pow_const 2))).pow_const 2).inv)
  · intro k
    have hk : 1 ≤ bracket k ^ 2 := by
      rw [bracket, Real.sq_sqrt (by positivity)]
      exact le_add_of_nonneg_right (sq_nonneg ‖k‖)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg (bracket k)))]
    exact inv_le_one_of_one_le₀ hk

private theorem amp_real_smul (t : ℝ) (f : Amp) : (t : ℂ) • f = t • f := by
  funext k a
  simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]

private theorem ampLp_real_smul (t : ℝ) {f : Amp} (hf : Amplitude f) :
    ampLp (t • f) = t • ampLp f := by
  rw [← amp_real_smul, ampLp_smul _ hf]
  rfl

private theorem irCut_hasDerivAt {c : Constants} (n : ℕ) {F : ℝ → Amp} {s : ℝ} {v : Amp}
    (hs : Amplitude (F s))
    (h : L2Limit (𝓝[≠] (0 : ℝ)) (fun t => t⁻¹ • (F (s + t) - F s)) v) :
    HasDerivAt (fun t => ampLp (pointMul (irCut c n) (F t)))
      (ampLp (pointMul (irCut c n) v)) s := by
  let q (t : ℝ) := t⁻¹ • (F (s + t) - F s)
  let w := irCut c n
  have hcut (k : Space3) : ‖w k‖ ≤ (n : ℝ) := by
    rw [irCut_norm]
    exact min_le_left _ _
  have hvalid : ∀ᶠ t in 𝓝[≠] (0 : ℝ), Amplitude (q t) := h.2.1
  have hnorm : Tendsto (fun t => normAmp (pointMul w (q t - v))) (𝓝[≠] 0) (𝓝 0) := by
    have hlim := (tendsto_const_nhds (x := (n : ℝ))).mul h.2.2
    apply squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) _ (by simpa using hlim)
    exact hvalid.mono fun t ht =>
      (pointMul_apply_bound (amplitude_sub ht h.1) (irCut_meas c n) hcut).2
  have hLp : Tendsto (fun t => ampLp (pointMul w (q t))) (𝓝[≠] 0)
      (𝓝 (ampLp (pointMul w v))) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine hnorm.congr' (hvalid.mono fun t ht => ?_)
    change normAmp (pointMul w (q t - v)) =
      dist (ampLp (pointMul w (q t))) (ampLp (pointMul w v))
    rw [dist_eq_norm, ← ampLp_sub (irCut_valid n ht) (irCut_valid n h.1), ← pointMul_sub,
      ampLp_norm (irCut_valid n (amplitude_sub ht h.1))]
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  refine hLp.congr' ?_
  filter_upwards [hvalid, (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ∈ ({0} : Set ℝ)ᶜ)]
    with t ht ht₀
  have hne : t ≠ 0 := ht₀
  have hF : Amplitude (F (s + t)) := by
    have hrep : F (s + t) = t • q t + F s := by
      change F (s + t) = t • (t⁻¹ • (F (s + t) - F s)) + F s
      rw [smul_inv_smul₀ hne, sub_add_cancel]
    rw [hrep, ← amp_real_smul]
    exact amplitude_add (amplitude_smul _ ht) hs
  change ampLp (pointMul w (t⁻¹ • (F (s + t) - F s))) =
    t⁻¹ • (ampLp (pointMul w (F (s + t))) - ampLp (pointMul w (F s)))
  rw [pointMul_real_smul, pointMul_sub,
    ampLp_real_smul _ (amplitude_sub (irCut_valid n hF) (irCut_valid n hs)),
    ampLp_sub (irCut_valid n hF) (irCut_valid n hs)]

private theorem toAmp_pointMul (c : Constants) (f : Amp) :
    toAmp c f = pointMul (fun k => (irWeight c k : ℂ)) f := by
  funext k a
  simp only [toAmp, weightedAmp, pointMul, irWeight, Pi.smul_apply, Complex.real_smul, smul_eq_mul]

private theorem packFrame_pointMul (w : Space3 → ℂ) (f : Amp) (k : Space3) :
    packFrame (pointMul w f) k = w k • packFrame f k := rfl

private theorem toAmp_of_irCut_bound {c : Constants} {f : Amp} (hf : Amplitude f)
    {K : ℝ} (hK : ∀ n : ℕ, normAmp (pointMul (irCut c n) f) ≤ K) :
    Amplitude (toAmp c f) ∧ normAmp (toAmp c f) ≤ K := by
  rw [toAmp_pointMul]
  let w (k : Space3) : ℂ := irWeight c k
  have hm : AEStronglyMeasurable (packFrame (pointMul w f)) volume := by
    simp_rw [show packFrame (pointMul w f) = fun k => w k • packFrame f k from
      funext (packFrame_pointMul w f)]
    exact (Complex.continuous_ofReal.measurable.comp (irWeight_meas c)).aestronglyMeasurable.smul
      (packFrame_memLp _ hf).aestronglyMeasurable
  have hp (n : ℕ) : MemLp (packFrame (pointMul (irCut c n) f)) 2 volume :=
    packFrame_memLp _ (irCut_valid n hf)
  have hb (n : ℕ) : eLpNorm (packFrame (pointMul (irCut c n) f)) 2 volume ≤ ENNReal.ofReal K := by
    rw [← (eLpNorm_congr_ae (hp n).coeFn_toLp), ← Lp.enorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (by
      have hn := hK n
      rw [← ampLp_norm (irCut_valid n hf)] at hn
      simpa only [ampLp, dite_eq_left (irCut_valid n hf)] using hn)
  have hlim : ∀ᵐ k ∂volume,
      Tendsto (fun n : ℕ => packFrame (pointMul (irCut c n) f) k) atTop
        (𝓝 (packFrame (pointMul w f) k)) := by
    refine Eventually.of_forall fun k => tendsto_const_nhds.congr' ?_
    refine (eventually_ge_atTop ⌈irWeight c k⌉₊).mono fun n hn => ?_
    have hle := (Nat.le_ceil (irWeight c k)).trans (Nat.cast_le.mpr hn)
    simp only [packFrame_pointMul, irCut, min_eq_right hle, w]
  have hbound : eLpNorm (packFrame (pointMul w f)) 2 volume ≤ ENNReal.ofReal K :=
    Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hb)
      (fun n => (hp n).aestronglyMeasurable) hm hlim
  have hmem : MemLp (packFrame (pointMul w f)) 2 volume :=
    hbound.trans_lt ENNReal.ofReal_lt_top
  have hv : Amplitude (pointMul w f) :=
    ⟨fun a => (PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) a).comp_memLp' hmem,
      hf.2.mono fun k hk => screen_smul (w k) hk⟩
  refine ⟨hv, ?_⟩
  rw [← ampLp_norm hv]
  simp only [ampLp, dite_eq_left hv, Lp.norm_def]
  rw [eLpNorm_congr_ae (packFrame_memLp _ hv).coeFn_toLp]
  have hK₀ : 0 ≤ K := (Real.sqrt_nonneg _).trans (hK 0)
  simpa only [ENNReal.toReal_ofReal hK₀] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound

/-- The infrared amplitude norm grows at most linearly over the full signed wait. -/
theorem flow_toAmp_bound {c : Constants} {C : Chart c} (e : Canonical.Evolution C)
    {y : Amp} {δ t : ℝ} (hy : SmoothEnergy y) (hs : xNorm 6 y ≤ δ)
    (hδ : δ ∈ Set.Ioc 0 e.small) (hin : Amplitude (toAmp c y)) (ht : |t| ≤ e.time / δ) :
    Amplitude (toAmp c (e.flow y t)) ∧
      normAmp (toAmp c (e.flow y t)) ≤
        normAmp (toAmp c y) + ((Real.sqrt c.hbar)⁻¹ * (e.bound * e.radius)) * |t| := by
  let T := e.time / δ
  let I := Set.Icc (-T) T
  have hT : 0 ≤ T := (div_pos e.positive.2.2.1 hδ.1).le
  have ht' : t ∈ I := abs_le.mp ht
  have hzero : (0 : ℝ) ∈ I := ⟨neg_nonpos.mpr hT, hT⟩
  have hsol := (e.evolution y δ hy hs hδ).1
  have hav (s : ℝ) (hs : s ∈ I) : Amplitude (e.flow y s) := by
    simpa only [X, weight_zero] using (hsol.2 s hs).2.1 0
  have hy0 : Amplitude y := by simpa only [X, weight_zero] using hy 0
  have hb : 0 ≤ e.bound := zero_le_one.trans e.positive.2.2.2.1
  let B := (Real.sqrt c.hbar)⁻¹ * (e.bound * e.radius)
  apply toAmp_of_irCut_bound (hav t ht') (K := normAmp (toAmp c y) + B * |t|)
  intro n
  let F (s : ℝ) := ampLp (pointMul (irCut c n) (e.flow y s))
  have hderiv (s : ℝ) (hs : s ∈ I) : HasDerivWithinAt F
      (ampLp (pointMul (irCut c n) (vectorField (e.grad (e.flow y s))))) I s := by
    apply (irCut_hasDerivAt n (hav s hs) _).hasDerivWithinAt
    simpa only [weight_zero] using (hsol.2 s hs).2.2 0
  have hderiv_bound (s : ℝ) (hs : s ∈ I) :
      ‖ampLp (pointMul (irCut c n) (vectorField (e.grad (e.flow y s))))‖ ≤ B := by
    have hvelocity : Amplitude (vectorField (e.grad (e.flow y s))) := by
      have h := ((hsol.2 s hs).2.2 0).1
      rwa [weight_zero] at h
    rw [ampLp_norm (irCut_valid n hvelocity)]
    have hb' := (hsol.2 s hs).1
    have ha := e.analytic _ hb'
    refine (irCut_vectorField_bound n (raw_amp_of_X_two ha.1) ha.1).trans ?_
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
    exact ((le_add_of_nonneg_left (abs_nonneg _)).trans ha.2.1).trans
      (mul_le_mul_of_nonneg_left hb'.2.le hb)
  have hstep : ‖F t - F 0‖ ≤ B * |t| := by
    simpa only [sub_zero, Real.norm_eq_abs] using
      (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hderiv_bound hzero ht'
  have hstart : ‖F 0‖ ≤ normAmp (toAmp c y) := by
    have heq : F 0 = ampLp (pointMul (irCut c n) y) :=
      ampLp_congr (irCut_valid n (hav 0 hzero)) (irCut_valid n hy0)
        (hsol.1.mono fun k hk => congrArg (fun g : Fibre => irCut c n k • g) hk)
    rw [heq, ampLp_norm (irCut_valid n hy0), toAmp_pointMul]
    rw [toAmp_pointMul] at hin
    simpa only [one_mul] using
      (pointMul_bound hy0 (irCut_meas c n) hin (K := 1) (fun k => by
        rw [irCut_norm, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (irWeight_nonneg c k)]
        exact min_le_right _ _)).2
  rw [← ampLp_norm (irCut_valid n (hav t ht'))]
  change ‖F t‖ ≤ _
  calc
    _ = ‖(F t - F 0) + F 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖F t - F 0‖ + ‖F 0‖ := norm_add_le _ _
    _ ≤ B * |t| + normAmp (toAmp c y) := add_le_add hstep hstart
    _ = _ := add_comm _ _

theorem flow_toAmp {c : Constants} {C : Chart c} (e : Canonical.Evolution C)
    {y : Amp} {δ t : ℝ} (hy : SmoothEnergy y) (hs : xNorm 6 y ≤ δ)
    (hδ : δ ∈ Set.Ioc 0 e.small) (hin : Amplitude (toAmp c y)) (ht : |t| ≤ e.time / δ) :
    Amplitude (toAmp c (e.flow y t)) :=
  (flow_toAmp_bound e hy hs hδ hin ht).1

end QG.Scalar.Fields
