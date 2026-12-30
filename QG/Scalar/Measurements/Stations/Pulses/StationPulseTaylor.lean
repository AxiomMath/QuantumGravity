import QG.Scalar.Measurements.Stations.Pulses.StationPulseWriter
import QG.Boson.AmpSpace

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter
open QG.ScalarModel QG.Boson QG.Canonical.StationFlags Set
open scoped Classical Topology
open private real_smul_amp from QG.Scalar.Fields.Operators.ShiftPlane

set_option autoImplicit false
set_option maxHeartbeats 1800000

private theorem stationPulseTaylor_residuals {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f f₁ f₂ f₃ : ℝ → E) {σ K₁ K₂ K₃ : ℝ}
    (hd : ∀ t ∈ Icc (-σ) σ,
      HasDerivAt f (f₁ t) t ∧ HasDerivAt f₁ (f₂ t) t ∧ HasDerivAt f₂ (f₃ t) t)
    (hb : ∀ t ∈ Icc (-σ) σ, ‖f₁ t‖ ≤ K₁ ∧ ‖f₂ t‖ ≤ K₂ ∧ ‖f₃ t‖ ≤ K₃)
    (hK₂ : 0 ≤ K₂) (hK₃ : 0 ≤ K₃) {s : ℝ} (hs : s ∈ Icc (-σ) σ) :
    ‖f s - f 0‖ ≤ K₁*|s| ∧
    ‖f s - f 0 - s • f₁ 0‖ ≤ K₂*|s|^2 ∧
    ‖f s - f 0 - (s • f₁ 0 + s^2 • ((1/2:ℝ) • f₂ 0))‖ ≤ K₃*|s|^3 := by
  let J := Icc (-|s|) |s|
  have hJ : J ⊆ Icc (-σ) σ := by
    intro t ht
    exact ⟨(neg_le_neg (abs_le.mpr hs)).trans ht.1, ht.2.trans (abs_le.mpr hs)⟩
  have hzero : 0 ∈ J := ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
  have hself : s ∈ J := ⟨neg_abs_le _, le_abs_self _⟩
  have hMVT {F F' : ℝ → E} {K : ℝ}
      (hF : ∀ t ∈ J, HasDerivAt F (F' t) t) (hK : ∀ t ∈ J, ‖F' t‖ ≤ K)
      {t : ℝ} (ht : t ∈ J) : ‖F t - F 0‖ ≤ K*|t| := by
    simpa only [sub_zero, Real.norm_eq_abs] using
      (convex_Icc (-|s|) |s|).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t ht => (hF t ht).hasDerivWithinAt) hK hzero ht
  have hLinearDeriv {F : ℝ → E} {V V₀ : E} {t : ℝ} (hF : HasDerivAt F V t) :
      HasDerivAt (fun x => F x - F 0 - x • V₀) (V - V₀) t := by
    simpa only [one_smul, Pi.sub_def] using
      (hF.sub_const (F 0)).sub ((hasDerivAt_id' t).smul_const V₀)
  have hL₁ (t : ℝ) (ht : t ∈ J) : ‖f₁ t - f₁ 0‖ ≤ K₂*|s| := by
    have h₂ := hMVT (fun x hx => (hd x (hJ hx)).2.1) (fun x hx => (hb x (hJ hx)).2.1) ht
    exact h₂.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hK₂)
  have hL₂ (t : ℝ) (ht : t ∈ J) : ‖f₂ t - f₂ 0‖ ≤ K₃*|s| := by
    have h₃ := hMVT (fun x hx => (hd x (hJ hx)).2.2) (fun x hx => (hb x (hJ hx)).2.2) ht
    exact h₃.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hK₃)
  have hR₁ (t : ℝ) (ht : t ∈ J) : ‖f₁ t - f₁ 0 - t • f₂ 0‖ ≤ K₃*|s|^2 := by
    have h := hMVT (fun x hx => hLinearDeriv ((hd x (hJ hx)).2.1)) hL₂ ht
    calc
      _ ≤ (K₃*|s|)*|t| := by simpa only [sub_self, zero_smul, sub_zero] using h
      _ ≤ (K₃*|s|)*|s| := mul_le_mul_of_nonneg_left (abs_le.mpr ht)
        (mul_nonneg hK₃ (abs_nonneg _))
      _ = _ := by ring
  have hQuadratic (t : ℝ) (ht : t ∈ J) :
      HasDerivAt (fun x => f x - f 0 - (x • f₁ 0 + x^2 • ((1/2:ℝ) • f₂ 0)))
        (f₁ t - f₁ 0 - t • f₂ 0) t := by
    have hp : HasDerivAt (fun x : ℝ => x^2) (2*t) t := by
      change HasDerivAt ((fun x : ℝ => x)^2) (2*t) t
      simpa using (hasDerivAt_id' t).pow 2
    have hq := hp.smul_const ((1/2:ℝ) • f₂ 0)
    rw [smul_smul, show (2*t)*(1/2:ℝ) = t by ring] at hq
    have h := ((hd t (hJ ht)).1.sub_const (f 0)).sub
      (((hasDerivAt_id' t).smul_const (f₁ 0)).add hq)
    simpa only [one_smul, ← sub_sub, Pi.sub_def] using h
  refine ⟨hMVT (fun t ht => (hd t (hJ ht)).1) (fun t ht => (hb t (hJ ht)).1) hself, ?_, ?_⟩
  · have h := hMVT (fun t ht => hLinearDeriv (V₀ := f₁ 0) (hd t (hJ ht)).1) hL₁ hself
    simpa only [sub_self, zero_smul, sub_zero, pow_two, mul_assoc] using h
  · have h := hMVT hQuadratic hR₁ hself
    simpa only [sub_self, zero_smul, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero, sub_zero,
      show (3:ℕ) = 2+1 by decide, pow_succ, mul_assoc] using h

private theorem stationPulseTaylor_smul (r : ℝ) {f : Amp} (hf : Amplitude f) :
    Amplitude (r • f) ∧ ampLp (r • f) = r • ampLp f := by
  rw [real_smul_amp r f]
  exact ⟨amplitude_smul (r : ℂ) hf, ampLp_smul (r : ℂ) hf⟩

private theorem stationPulseTaylor_limit {σ K : ℝ} (hσ : 0 < σ) (n : ℕ)
    (f : ℝ → Amp) {v : Amp} (hv : Amplitude v)
    (hf : ∀ s ∈ Icc (-σ) σ, Amplitude (f s))
    (h : ∀ s ∈ Icc (-σ) σ, normAmp (f s - s^n • v) ≤ K*|s|^(n+1)) :
    L2Limit (𝓝[≠] (0:ℝ)) (fun s => (s^n)⁻¹ • f s) v := by
  have hNear : ∀ᶠ s in 𝓝[≠] (0:ℝ), s ∈ Icc (-σ) σ :=
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (neg_lt_zero.mpr hσ) hσ)
  refine ⟨hv, hNear.mono (fun s hs => (stationPulseTaylor_smul _ (hf s hs)).1), ?_⟩
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hSmall : Tendsto (fun s => K*|s|) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    simpa only [abs_zero, mul_zero, Function.comp_def] using ((continuous_abs.tendsto (0:ℝ)).comp ht).const_mul K
  refine squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_ hSmall
  filter_upwards [hNear, self_mem_nhdsWithin] with s hs hs₀
  have hne : s ≠ 0 := hs₀
  have he : (s^n)⁻¹ • f s - v = (s^n)⁻¹ • (f s - s^n • v) := by
    rw [smul_sub, inv_smul_smul₀ (pow_ne_zero _ hne)]
  have hAmp := amplitude_sub (hf s hs) (stationPulseTaylor_smul (s^n) hv).1
  calc
    _ = |(s^n)⁻¹| * normAmp (f s - s^n • v) := by
      rw [he, ← ampLp_norm (stationPulseTaylor_smul ((s^n)⁻¹) hAmp).1,
        (stationPulseTaylor_smul ((s^n)⁻¹) hAmp).2,
        norm_smul, Real.norm_eq_abs, ampLp_norm hAmp]
    _ ≤ |(s^n)⁻¹| * (K*|s|^(n+1)) := mul_le_mul_of_nonneg_left (h s hs) (abs_nonneg _)
    _ = ((|s|^n)⁻¹ * |s|^n) * (K*|s|) := by rw [abs_inv, abs_pow, pow_succ]; ring
    _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero _ (abs_ne_zero.mpr hne)), one_mul]

theorem stationPulseTaylor_of_derivatives {ι : Type} [Fintype ι]
    (g u v w : ℝ → AxisIndex ι → Amp) {σ ω m : ℝ} (hσ : 0 < σ)
    (hω : 0 ≤ ω) (hm : 0 ≤ m)
    (hg : ∀ s, Shift (fun i => g s (i,false)) (fun i => g s (i,true)))
    (ha : ∀ s ∈ Icc (-σ) σ, ∀ i, Amplitude (u s i) ∧ Amplitude (v s i) ∧ Amplitude (w s i))
    (hd : ∀ s ∈ Icc (-σ) σ, ∀ i,
      HasDerivAt (fun t => ampLp (g t i)) (ampLp (u s i)) s ∧
      HasDerivAt (fun t => ampLp (u t i)) (ampLp (v s i)) s ∧
      HasDerivAt (fun t => ampLp (v t i)) (ampLp (w s i)) s)
    (hb : ∀ s ∈ Icc (-σ) σ, stationSynthesisBound (g s) m ∧
      stationSynthesisBound (u s) (m*ω) ∧ stationSynthesisBound (v s) (m*ω^2) ∧
      stationSynthesisBound (w s) (m*ω^3)) :
    StationPulseTaylor g σ ω m := by
  have h₀ : (0:ℝ) ∈ Icc (-σ) σ := ⟨neg_nonpos.mpr hσ.le, hσ.le⟩
  have hgA (s : ℝ) := stationAxis_valid (hg s)
  have huA (s : ℝ) (hs : s ∈ Icc (-σ) σ) := fun i => (ha s hs i).1
  have hvA (s : ℝ) (hs : s ∈ Icc (-σ) σ) := fun i => (ha s hs i).2.1
  have hwA (s : ℝ) (hs : s ∈ Icc (-σ) σ) := fun i => (ha s hs i).2.2
  let q : AxisIndex ι → Amp := (1/2:ℝ) • v 0
  have hqA (i : AxisIndex ι) : Amplitude (q i) := (stationPulseTaylor_smul _ (hvA 0 h₀ i)).1
  let lift (f : AxisIndex ι → Amp) : AxisIndex ι → RealFrameAmbient := fun i => ampLp (f i)
  let synth (a : AxisIndex ι → ℝ) : (AxisIndex ι → RealFrameAmbient) →ₗ[ℝ] RealFrameAmbient :=
    { toFun f := ∑ i, a i • f i
      map_add' f f' := by simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
      map_smul' r f := by
        simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl (fun i _ => smul_comm (a i) r (f i)) }
  have hLiftSub {f f' : AxisIndex ι → Amp} (hf : ∀ i, Amplitude (f i))
      (hf' : ∀ i, Amplitude (f' i)) : lift (f-f') = lift f - lift f' :=
    funext fun i => ampLp_sub (hf i) (hf' i)
  have hLiftAdd {f f' : AxisIndex ι → Amp} (hf : ∀ i, Amplitude (f i))
      (hf' : ∀ i, Amplitude (f' i)) : lift (f+f') = lift f + lift f' :=
    funext fun i => ampLp_add (hf i) (hf' i)
  have hLiftSMul (r : ℝ) {f : AxisIndex ι → Amp} (hf : ∀ i, Amplitude (f i)) :
      lift (r • f) = r • lift f := funext fun i => (stationPulseTaylor_smul r (hf i)).2
  have hNorm (a : AxisIndex ι → ℝ) {f : AxisIndex ι → Amp} (hf : ∀ i, Amplitude (f i)) :
      normAmp (∑ i, a i • f i) = ‖synth a (lift f)‖ := by
    obtain ⟨hA, hLp⟩ := stationAxis_sum f hf a
    exact (ampLp_norm hA).symm.trans (congrArg norm hLp)
  have hDates (s : ℝ) (hs : s ∈ Icc (-σ) σ) :
      stationSynthesisBound (g s - g 0) (m*(ω*|s|)) ∧
      stationSynthesisBound (g s - g 0 - s • u 0) (m*(ω*|s|)^2) ∧
      stationSynthesisBound (g s - g 0 - (s • u 0 + s^2 • q)) (m*(ω*|s|)^3) := by
    have hEach (a : AxisIndex ι → ℝ) :
        normAmp (∑ i, a i • (g s - g 0) i) ≤ m*(ω*|s|)*Real.sqrt (∑ i, (a i)^2) ∧
        normAmp (∑ i, a i • (g s - g 0 - s • u 0) i) ≤ m*(ω*|s|)^2*Real.sqrt (∑ i, (a i)^2) ∧
        normAmp (∑ i, a i • (g s - g 0 - (s • u 0 + s^2 • q)) i) ≤
          m*(ω*|s|)^3*Real.sqrt (∑ i, (a i)^2) := by
      let F (t : ℝ) := synth a (lift (g t))
      let U (t : ℝ) := synth a (lift (u t))
      let V (t : ℝ) := synth a (lift (v t))
      let W (t : ℝ) := synth a (lift (w t))
      let d := Real.sqrt (∑ i, (a i)^2)
      have hD (t : ℝ) (ht : t ∈ Icc (-σ) σ) :
          HasDerivAt F (U t) t ∧ HasDerivAt U (V t) t ∧ HasDerivAt V (W t) t :=
        ⟨HasDerivAt.fun_sum fun i _ => (hd t ht i).1.const_smul (a i),
          HasDerivAt.fun_sum fun i _ => (hd t ht i).2.1.const_smul (a i),
          HasDerivAt.fun_sum fun i _ => (hd t ht i).2.2.const_smul (a i)⟩
      have hB (t : ℝ) (ht : t ∈ Icc (-σ) σ) :
          ‖U t‖ ≤ (m*ω)*d ∧ ‖V t‖ ≤ (m*ω^2)*d ∧ ‖W t‖ ≤ (m*ω^3)*d :=
        ⟨(hNorm a (huA t ht)) ▸ (hb t ht).2.1 a,
          (hNorm a (hvA t ht)) ▸ (hb t ht).2.2.1 a,
          (hNorm a (hwA t ht)) ▸ (hb t ht).2.2.2 a⟩
      have hd₀ : 0 ≤ d := Real.sqrt_nonneg _
      obtain ⟨hFirst, hSecond, hThird⟩ := stationPulseTaylor_residuals F U V W hD hB
        (mul_nonneg (mul_nonneg hm (pow_nonneg hω 2)) hd₀)
        (mul_nonneg (mul_nonneg hm (pow_nonneg hω 3)) hd₀) hs
      have hΔA (i : AxisIndex ι) : Amplitude ((g s - g 0) i) :=
        amplitude_sub (hgA s i) (hgA 0 i)
      have hLinearA (i : AxisIndex ι) : Amplitude ((s • u 0) i) :=
        (stationPulseTaylor_smul s (huA 0 h₀ i)).1
      have hSqA (i : AxisIndex ι) : Amplitude ((s^2 • q) i) :=
        (stationPulseTaylor_smul (s^2) (hqA i)).1
      have hSumA (i : AxisIndex ι) : Amplitude ((s • u 0 + s^2 • q) i) :=
        amplitude_add (hLinearA i) (hSqA i)
      have hΔ : synth a (lift (g s-g 0)) = F s - F 0 := by
        rw [hLiftSub (hgA s) (hgA 0), map_sub]
      have hLinear : synth a (lift (s • u 0)) = s • U 0 := by
        rw [hLiftSMul s (huA 0 h₀), map_smul]
      have hSq : synth a (lift (s^2 • q)) = s^2 • ((1/2:ℝ) • V 0) := by
        rw [hLiftSMul (s^2) hqA, map_smul]
        change s^2 • synth a (lift ((1/2:ℝ) • v 0)) = _
        rw [hLiftSMul _ (hvA 0 h₀), map_smul]
      refine ⟨?_, ?_, ?_⟩
      · rw [hNorm a hΔA, hΔ]
        exact hFirst.trans_eq (by dsimp only [d]; ring)
      · rw [hNorm a (f := g s - g 0 - s • u 0) (fun i => amplitude_sub (hΔA i) (hLinearA i)),
          hLiftSub hΔA hLinearA, map_sub, hΔ, hLinear]
        exact hSecond.trans_eq (by dsimp only [d]; ring)
      · rw [hNorm a (f := g s - g 0 - (s • u 0 + s^2 • q))
          (fun i => amplitude_sub (hΔA i) (hSumA i)),
          hLiftSub hΔA hSumA, hLiftAdd hLinearA hSqA, map_sub, map_add, hΔ, hLinear, hSq]
        exact hThird.trans_eq (by dsimp only [d]; ring)
    exact ⟨fun a => (hEach a).1, fun a => (hEach a).2.1, fun a => (hEach a).2.2⟩
  have hQuadraticBound : stationSynthesisBound q (m*ω^2) := by
    intro a
    rw [hNorm a hqA, show lift q = (1/2:ℝ) • lift (v 0) from hLiftSMul _ (hvA 0 h₀),
      map_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans
      ((hNorm a (hvA 0 h₀)) ▸ (hb 0 h₀).2.2.1 a)
  refine ⟨hg, u 0, q, ?_, ?_, (hb 0 h₀).1, (hb 0 h₀).2.1, hQuadraticBound, ?_⟩
  · intro i
    have hAxis (s : ℝ) (hs : s ∈ Icc (-σ) σ) :
        normAmp (g s i - g 0 i - s^1 • u 0 i) ≤ (m*ω^2)*|s|^(1+1) := by
      rw [pow_one]
      exact ((hDates s hs).2.1.axis i).trans_eq (by ring)
    have h := stationPulseTaylor_limit hσ 1 (fun s => g s i - g 0 i) (huA 0 h₀ i)
      (fun s _ => amplitude_sub (hgA s i) (hgA 0 i)) hAxis
    simpa only [pow_one] using h
  · intro i
    refine stationPulseTaylor_limit hσ 2 (fun s => g s i - g 0 i - s • u 0 i) (hqA i)
      (fun s _ => amplitude_sub (amplitude_sub (hgA s i) (hgA 0 i))
        (stationPulseTaylor_smul s (huA 0 h₀ i)).1) (K := m*ω^3) ?_
    intro s hs
    have h := (hDates s hs).2.2.axis i
    change normAmp (g s i - g 0 i - (s • u 0 i + s^2 • q i)) ≤ _ at h
    rw [← sub_sub] at h
    exact h.trans_eq (by ring)
  · intro s hs ρ
    exact ⟨(hb s hs).1, hDates s hs⟩

end QG.Scalar.Measurements.Stations
