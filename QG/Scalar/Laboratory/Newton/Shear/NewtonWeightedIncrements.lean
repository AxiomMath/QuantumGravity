import QG.Scalar.Geometry.Flow.AmplitudeCurve
import QG.Scalar.Fields.Operators.Infrared
import QG.Boson.LabelBounds

/-! Weighted amplitude increments from a bound on the weighted velocity. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Canonical.BH.RegularFlow Geometry.Dirichlet
open private frameCoordinates frameCoordinates_ae from QG.Scalar.Geometry.Dirichlet.PhaseRiesz
open private mulAmp_X mulPhase_apply from QG.Scalar.Geometry.Flow.CutFlowMultiplier
open private xWeight_zero_eq coordinates_zero_ae from QG.Scalar.Geometry.Flow.AmplitudeCurve
open private pointMul_bound from QG.Scalar.Fields.Operators.Infrared

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

private theorem weighted_amp_mono {f : Amp} {w u : Space3 → ℝ} (hf : Amplitude f)
    (hw : Measurable w) (hu : Amplitude (weightAmp u f)) (h : ∀ k, |w k| ≤ |u k|) :
    Amplitude (weightAmp w f) ∧ normAmp (weightAmp w f) ≤ normAmp (weightAmp u f) := by
  have hbound (k : Space3) : ‖(w k : ℂ)‖ ≤ 1 * ‖(u k : ℂ)‖ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, one_mul] using h k
  obtain ⟨hvalid, hnorm⟩ := pointMul_bound (w := fun k => (w k : ℂ))
    (v := fun k => (u k : ℂ)) hf (Complex.continuous_ofReal.measurable.comp hw) hu hbound
  rw [one_mul] at hnorm
  exact ⟨hvalid, hnorm⟩

private theorem bounded_weight_amplitude {w : Space3 → ℝ} {K : ℝ}
    (hw : Measurable w) (hK : ∀ k, |w k| ≤ K) {f : Amp} (hf : X 0 f) :
    Amplitude (weightAmp w f) := by
  have hX : X 0 (weightAmp w f) :=
    mulAmp_X (w := fun k => (w k : ℂ)) (R := K) hf (Complex.continuous_ofReal.measurable.comp hw)
      (fun k => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hK k)
  simpa only [X, xWeight_zero_eq] using hX

private def bounded_weight_map {w : Space3 → ℝ} {K : ℝ}
    (hw : Measurable w) (hK : ∀ k, |w k| ≤ K) : Phase →L[ℝ] RealFrameAmbient :=
  (frameCoordinates.restrictScalars ℝ).comp
    (mulPhase (w := fun k => (w k : ℂ)) (R := K) (Complex.continuous_ofReal.measurable.comp hw)
      (fun k => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hK k))

private theorem bounded_weight_map_apply {w : Space3 → ℝ} {K : ℝ}
    (hw : Measurable w) (hK : ∀ k, |w k| ≤ K) {f : Amp} (hf : X 0 f) :
    bounded_weight_map hw hK (coordinates 0 f) = ampLp (weightAmp w f) := by
  let u := weightAmp w f
  have hu : Amplitude u := bounded_weight_amplitude hw hK hf
  have huX : X 0 u := by rwa [X, xWeight_zero_eq]
  simp only [bounded_weight_map, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', mulPhase_apply _ _ hf]
  change frameCoordinates (coordinates 0 u) = ampLp u
  apply frameRep_ext
  refine (frameCoordinates_ae _).trans (EventuallyEq.trans ?_ (frameRep_ampLp hu).symm)
  filter_upwards [ae_all_iff.mpr (coordinates_zero_ae huX)] with k hk
  exact funext hk

private theorem packFrame_weightAmp (w : Space3 → ℝ) (f : Amp) :
    packFrame (weightAmp w f) = fun k => (w k : ℂ) • packFrame f k := rfl

private theorem amplitude_of_capped_weights {w : Space3 → ℝ} (hw : Measurable w)
    {f : Amp} (hf : Amplitude f) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ N : ℕ, Amplitude (weightAmp (fun k => min (N : ℝ) (w k)) f) ∧
      normAmp (weightAmp (fun k => min (N : ℝ) (w k)) f) ≤ M) :
    Amplitude (weightAmp w f) ∧ normAmp (weightAmp w f) ≤ M := by
  let u := weightAmp w f
  let uN (N : ℕ) := weightAmp (fun k => min (N : ℝ) (w k)) f
  have hmeas : AEStronglyMeasurable (packFrame u) volume := by
    rw [show packFrame u = _ from packFrame_weightAmp w f]
    exact (Complex.continuous_ofReal.measurable.comp hw).aestronglyMeasurable.smul
      (packFrame_memLp f hf).aestronglyMeasurable
  have hp (N : ℕ) : MemLp (packFrame (uN N)) 2 volume := packFrame_memLp _ (hb N).1
  have hcut (N : ℕ) : eLpNorm (packFrame (uN N)) 2 volume ≤ ENNReal.ofReal M := by
    rw [← eLpNorm_congr_ae (hp N).coeFn_toLp, ← Lp.enorm_def, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    have hn := (hb N).2
    rw [← ampLp_norm (hb N).1] at hn
    simpa only [ampLp, dite_eq_left (hb N).1] using hn
  have hlim : ∀ᵐ k ∂volume,
      Tendsto (fun N : ℕ => packFrame (uN N) k) atTop (𝓝 (packFrame u k)) := by
    refine Eventually.of_forall fun k => tendsto_const_nhds.congr' ?_
    refine (eventually_ge_atTop ⌈w k⌉₊).mono fun N hN => ?_
    have hle := (Nat.le_ceil (w k)).trans (Nat.cast_le.mpr hN)
    simp only [uN, u, packFrame_weightAmp, min_eq_right hle]
  have hnorm := Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hcut)
    (fun N => (hp N).aestronglyMeasurable) hmeas hlim
  have hmem : MemLp (packFrame u) 2 volume := hnorm.trans_lt ENNReal.ofReal_lt_top
  have hu : Amplitude u :=
    ⟨fun i => (PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) i).comp_memLp' hmem,
      hf.2.mono fun k hk => screen_smul (w k : ℂ) hk⟩
  refine ⟨hu, ?_⟩
  rw [← ampLp_norm hu]
  simp only [ampLp, dite_eq_left hu, Lp.norm_def]
  rw [eLpNorm_congr_ae (packFrame_memLp _ hu).coeFn_toLp]
  simpa only [ENNReal.toReal_ofReal hM] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm

/-- The physical amplitude of an increment is square integrable after
weighting, with the same Lipschitz constant as the weighted velocity bound. -/
theorem newton_weighted_increments {T M : ℝ} {y v : ℝ → Amp} {w : Space3 → ℝ}
    (hw : Measurable w) (hn : ∀ k, 0 ≤ w k) (hM : 0 ≤ M)
    (hy : ∀ t, |t| ≤ T → X 0 (y t)) (hv : ∀ t, |t| ≤ T → X 0 (v t))
    (hd : ∀ t, |t| ≤ T → HasDerivAt (fun s => coordinates 0 (y s)) (coordinates 0 (v t)) t)
    (hb : ∀ t, |t| ≤ T → Amplitude (weightAmp w (v t)) ∧ normAmp (weightAmp w (v t)) ≤ M) :
    ∀ t, |t| ≤ T → ∀ s, |s| ≤ T →
      Amplitude (weightAmp w (y t - y s)) ∧ normAmp (weightAmp w (y t - y s)) ≤ M * |t - s| := by
  intro t ht s hs
  have hDiff := x_sub (hy t ht) (hy s hs)
  have hDiffAmp : Amplitude (y t - y s) := by
    simpa only [X, xWeight_zero_eq] using hDiff
  apply amplitude_of_capped_weights hw hDiffAmp (mul_nonneg hM (abs_nonneg _))
  intro N
  let c (k : Space3) := min (N : ℝ) (w k)
  have hc : Measurable c := measurable_const.min hw
  have hc₀ (k : Space3) : 0 ≤ c k := le_min (Nat.cast_nonneg _) (hn k)
  have hcN (k : Space3) : |c k| ≤ (N : ℝ) := (abs_of_nonneg (hc₀ k)).trans_le (min_le_left _ _)
  let L := bounded_weight_map hc hcN
  let F (u : ℝ) := L (coordinates 0 (y u))
  let V (u : ℝ) := L (coordinates 0 (v u))
  have hDer (u : ℝ) (hu : u ∈ Icc (-T) T) : HasDerivWithinAt F (V u) (Icc (-T) T) u :=
    (L.hasFDerivAt.comp_hasDerivAt u (hd u (abs_le.mpr hu))).hasDerivWithinAt
  have hVel (u : ℝ) (hu : u ∈ Icc (-T) T) : ‖V u‖ ≤ M := by
    have hu' := abs_le.mpr hu
    have hvA : Amplitude (v u) := by simpa only [X, xWeight_zero_eq] using hv u hu'
    have hle (k : Space3) : |c k| ≤ |w k| := by
      rw [abs_of_nonneg (hc₀ k), abs_of_nonneg (hn k)]
      exact min_le_right _ _
    obtain ⟨hA, hNorm⟩ := weighted_amp_mono hvA hc (hb u hu').1 hle
    change ‖bounded_weight_map hc hcN (coordinates 0 (v u))‖ ≤ M
    rw [bounded_weight_map_apply hc hcN (hv u hu'), ampLp_norm hA]
    exact hNorm.trans (hb u hu').2
  have hStep : ‖F t - F s‖ ≤ M * |t - s| := by
    simpa only [Real.norm_eq_abs] using (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      hDer hVel (abs_le.mp hs) (abs_le.mp ht)
  have hCap := bounded_weight_amplitude hc hcN hDiff
  have hEq : F t - F s = ampLp (weightAmp c (y t - y s)) := by
    dsimp only [F, L]
    rw [← map_sub, ← coordinates_sub (hy t ht) (hy s hs), bounded_weight_map_apply hc hcN hDiff]
  rw [hEq, ampLp_norm hCap] at hStep
  exact ⟨hCap, hStep⟩

end QG.Scalar.Laboratory
