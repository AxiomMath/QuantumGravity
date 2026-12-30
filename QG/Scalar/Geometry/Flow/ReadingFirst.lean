import QG.Scalar.Geometry.Flow.RayAmplitudeAffine
import QG.Scalar.Geometry.Flow.AmplitudeCore
import QG.Scalar.Geometry.Flow.WordNorm

/-! Passing physical first variations to the actual annular readings. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Geometry
open ScalarModel ScalarModel.BH Boson Canonical Canonical.BH.RegularFlow Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2400000

private theorem amp_toEnergy_ae (c : Constants) (v : Amp) :
    toAmp c (toEnergy c v) =ᵐ[volume] v := by
  filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
  have h := (Real.sqrt_pos.mpr (mul_pos c.quantum (norm_pos_iff.mpr hk))).ne'
  simp only [toAmp, toEnergy, weightedAmp, smul_smul, inv_mul_cancel₀ h, one_smul]

private theorem amplitude_congr {f g : Amp} (h : f =ᵐ[volume] g) (hf : Amplitude f) : Amplitude g := by
  refine ⟨fun i => (memLp_congr_ae (h.fun_comp fun a => a i)).mp (hf.1 i), ?_⟩
  filter_upwards [hf.2, h] with k hk he
  exact he ▸ hk

private theorem limit_congr_target {l : Filter ℝ} {q : ℝ → Amp} {v w : Amp}
    (he : v =ᵐ[volume] w) (h : L2Limit l q v) : L2Limit l q w := by
  refine ⟨amplitude_congr he h.1, h.2.1, h.2.2.congr fun a => ?_⟩
  have hh : q a - v =ᵐ[volume] q a - w := by
    filter_upwards [he] with k hk
    simp only [Pi.sub_apply, hk]
  exact congrArg Real.sqrt (congrArg Complex.re (realFrame_pair_congr hh hh))

theorem annular_toAmp {c : Constants} {b : Amp} (hb : Annular b) : Amplitude (toAmp c b) := by
  obtain ⟨hbA, _, a, d, ha, _, hzero⟩ := hb
  let W (k : Space3) := (Real.sqrt (c.hbar * ‖k‖))⁻¹
  let M := (Real.sqrt (c.hbar * a))⁻¹
  let V (k : Space3) := min M (W k)
  have hM : 0 ≤ M := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hbWeight : xWeight 0 b = b := by
    funext k
    simp only [xWeight, pow_zero, weightedAmp, one_smul]
  have hbX : X 0 b := by simpa only [X, hbWeight] using hbA
  have hV : Measurable V := measurable_const.min (by dsimp only [W]; fun_prop)
  have hB (k : Space3) : |V k| ≤ M * bracket k ^ 0 := by
    have hW : 0 ≤ W k := inv_nonneg.mpr (Real.sqrt_nonneg _)
    rw [abs_of_nonneg (le_min hM hW), pow_zero, mul_one]
    exact min_le_left _ _
  have he : toAmp c b = weightedAmp b V := by
    funext k
    change W k • b k = min M (W k) • b k
    by_cases hk : ‖k‖ ∈ Icc a d
    · have hpos := Real.sqrt_pos.mpr (mul_pos c.quantum ha)
      have hle := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hk.1 c.quantum.le)
      rw [min_eq_right (inv_anti₀ hpos hle)]
    · rw [hzero k hk, smul_zero, smul_zero]
  rw [he]
  exact (weighted_amplitude_of_X hbX hV hB).1

private theorem pair_toAmp_left (c : Constants) (f b : Amp) :
    pairAmp (toAmp c f) b = pairAmp f (toAmp c b) := by
  apply integral_congr_ae
  refine Eventually.of_forall fun k => Finset.sum_congr rfl fun i _ => ?_
  simp only [toAmp, weightedAmp, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

private theorem reading_derivative {f : ℝ → Amp} {z b : Amp} (hb : Annular b)
    (h0 : Amplitude (f 0)) (hf : ∀ᶠ a in 𝓝[≠] (0 : ℝ), Amplitude (f a))
    (hl : L2Limit (𝓝[≠] (0 : ℝ)) (fun a => toAmp units (a⁻¹ • (f a - f 0))) z) :
    HasDerivAt (fun a => ell units b (f a)) (2 * (pairAmp z b).im) 0 := by
  let q (a : ℝ) := toAmp units (a⁻¹ • (f a - f 0))
  have hpair : Tendsto (fun a => pairAmp (q a) b) (𝓝[≠] 0) (𝓝 (pairAmp z b)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hU : Tendsto (fun a => normAmp (q a - z) * normAmp b) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [zero_mul] using hl.2.2.mul_const (normAmp b)
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hU
    filter_upwards [hl.2.1] with a ha
    change Amplitude (q a) at ha
    rw [dist_eq_norm, ← pair_sub_left ha hl.1 hb.1]
    exact pair_bound (amplitude_sub ha hl.1) hb.1
  have hread := (Complex.continuous_im.continuousAt.tendsto.comp hpair).const_mul (2 : ℝ)
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply hread.congr'
  have hB := annular_toAmp (c := units) hb
  filter_upwards [hf] with a ha
  change 2 * (pairAmp (q a) b).im = a⁻¹ * (ell units b (f (0 + a)) - ell units b (f 0))
  rw [zero_add]
  dsimp only [q]
  rw [pair_toAmp_left]
  change 2 * (pairAmp (((a⁻¹ : ℝ) : ℂ) • (f a - f 0)) (toAmp units b)).im = _
  rw [pair_smul_left, Complex.conj_ofReal, pair_sub_left ha h0 hB]
  simp only [ell, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im]
  ring

namespace EinsteinFlow

/-- The first and reading fields of `RegularFlow.Jets` hold for any tangent
whose direct action is the derivative on the smooth amplitude core. -/
theorem first_jets_of_core (F : EinsteinFlow units) :
    ∃ d > 0, d ≤ F.size ∧ ∀ {δ : ℝ} {x : Amp} {t : ℝ} {R : Tangent},
      δ ∈ Ioc 0 d → SmoothEnergy x → xNorm 6 x ≤ δ → |t| ≤ F.time / δ →
      (∀ w, AmpCore units w → R.direct (toAmp units w) =ᵐ[volume] toAmp units (F.tangent x w t)) →
      (∀ v, Amplitude v → SmoothEnergy (toEnergy units v) →
        L2Limit (𝓝[≠] (0 : ℝ))
          (fun a => toAmp units (a⁻¹ • (F.flow (ray x v a) t - F.flow x t))) (R.direct v)) ∧
      (∀ v, Amplitude v → SmoothEnergy (toEnergy units v) → ∀ b, Annular b →
        HasDerivAt (fun a => ell units b (F.flow (ray x v a) t)) (2 * (pairAmp (R.direct v) b).im) 0) := by
  obtain ⟨d₁, hd₁, hd₁F, hvar⟩ := F.amplitude_variation
  obtain ⟨d₂, hd₂, _, hfamily⟩ := F.affine_family F.positive
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, (min_le_left _ _).trans hd₁F, ?_⟩
  intro δ x t R hδ hx hsize ht hR
  have hδ₁ : δ ∈ Ioc 0 d₁ := ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
  have hδ₂ : δ ∈ Ioc 0 d₂ := ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩
  have hfirst (v : Amp) (hv : Amplitude v) (hw : SmoothEnergy (toEnergy units v)) :
      L2Limit (𝓝[≠] (0 : ℝ))
        (fun a => toAmp units (a⁻¹ • (F.flow (ray x v a) t - F.flow x t))) (R.direct v) := by
    have he := amp_toEnergy_ae units v
    have hA := amplitude_congr he.symm hv
    have hCore : AmpCore units (toEnergy units v) := ⟨hw, hA⟩
    have hD := (boundedReal_congr R.continuous.1 hA hv he).symm.trans (hR _ hCore)
    exact limit_congr_target hD.symm (hvar hδ₁ hx hsize hw hA t ht)
  refine ⟨hfirst, ?_⟩
  intro v hv hw b hb
  obtain ⟨ρ, hρ, T, hT, _, hu, _, _⟩ := hfamily hδ₂ hx hsize hw
  have ht' : t ∈ Icc (-T) T := abs_le.mp (ht.trans hT.le)
  have huA (a : ℝ) (ha : |a| ≤ ρ) : Amplitude (F.flow (ray x v a) t) :=
    (amplitude_norm_of_order (((hu a ha).2 t ht').2.1 0)).1
  have hray₀ : ray x v 0 = x := by simp only [ray, zero_smul, add_zero]
  have hf : ∀ᶠ a in 𝓝[≠] (0 : ℝ), Amplitude (F.flow (ray x v a) t) :=
    (small_step hρ).mono fun a ha => huA a ha
  apply reading_derivative hb (huA 0 (abs_zero.le.trans hρ.le)) hf
  simpa only [hray₀] using hfirst v hv hw

end EinsteinFlow
end QG.Scalar.Geometry
