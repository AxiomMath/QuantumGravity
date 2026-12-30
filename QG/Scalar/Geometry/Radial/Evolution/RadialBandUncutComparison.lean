import QG.Scalar.Geometry.Flow.CutFlowMultiplier
import QG.Scalar.Geometry.Radial.Evolution.RadialBandTaper
import QG.Scalar.Geometry.Normalization.WeakSlope

/-! Order-six consistency and stability of signed radial band paths. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology ENNReal

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

open private mulAmp mulAmp_X mulPhase_apply from QG.Scalar.Geometry.Flow.CutFlowMultiplier

private def bandSymbol (a b : ℝ) (k : Space3) : ℂ :=
  radialBandTaper a b k

private theorem bandSymbol_measurable (a b : ℝ) : Measurable (bandSymbol a b) :=
  Complex.continuous_ofReal.measurable.comp (radialBandTaper_smooth a b).continuous.measurable

private theorem bandSymbol_bound (a b : ℝ) (k : Space3) : ‖bandSymbol a b k‖ ≤ 1 := by
  rw [bandSymbol, Complex.norm_real, Real.norm_of_nonneg (radialBandTaper_mem a b k).1]
  exact (radialBandTaper_mem a b k).2

private def bandPhase (a b : ℝ) : Phase →L[ℝ] Phase :=
  mulPhase (bandSymbol_measurable a b) (bandSymbol_bound a b)

private theorem bandPhase_norm (a b : ℝ) : ‖bandPhase a b‖ ≤ 1 :=
  mulPhase_opNorm _ _

private theorem bandPhase_coordinates (a b : ℝ) {m : ℕ} {x : Amp} (hx : X m x) :
    bandPhase a b (coordinates m x) = coordinates m (weightedAmp x (radialBandTaper a b)) := by
  rw [bandPhase, mulPhase_apply _ _ hx]
  rfl

private theorem band_smooth (a b : ℝ) {x : Amp} (hx : SmoothEnergy x) :
    SmoothEnergy (weightedAmp x (radialBandTaper a b)) := by
  intro m
  change X m (mulAmp (bandSymbol a b) x)
  exact mulAmp_X (hx m) (bandSymbol_measurable a b) (bandSymbol_bound a b)

private theorem bandPhase_tendsto {a b : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hInner : Tendsto a atTop (𝓝 0)) (hOuter : Tendsto b atTop atTop)
    (v : Phase) :
    Tendsto (fun n => bandPhase (a n) (b n) v) atTop (𝓝 v) := by
  have hPlateau : ∀ᵐ k ∂volume, ∀ᶠ n in atTop, bandSymbol (a n) (b n) k = 1 := by
    filter_upwards [Measure.ae_ne (volume : Measure Space3) 0] with k hk
    filter_upwards [hInner.eventually_lt_const (half_pos (norm_pos_iff.mpr hk)),
      hOuter.eventually_ge_atTop ‖k‖] with n hn hR
    have h := radialBandTaper_one (ha n) (hb n) (show 2 * a n ≤ ‖k‖ by linarith) hR
    simp only [bandSymbol, h, Complex.ofReal_one]
  rw [tendsto_pi_nhds]
  intro i
  let g : Space3 → ℂ := v i
  have hg : MemLp g 2 volume := Lp.memLp (v i)
  let f (n : ℕ) (k : Space3) := bandSymbol (a n) (b n) k * g k
  have hf (n : ℕ) : MemLp (f n) 2 volume := by
    refine hg.norm.mono' ((bandSymbol_measurable (a n) (b n)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable) (.of_forall fun k => ?_)
    change ‖bandSymbol (a n) (b n) k * g k‖ ≤ ‖g k‖
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (bandSymbol_bound _ _ _)
  have hAE (n : ℕ) : ⇑(bandPhase (a n) (b n) v i) =ᵐ[volume] f n :=
    mulPhase_ae _ _ _ _
  have hLp (n : ℕ) : (hf n).toLp (f n) = bandPhase (a n) (b n) v i :=
    Lp.ext ((hf n).coeFn_toLp.trans (hAE n).symm)
  change Tendsto (fun n => bandPhase (a n) (b n) v i) atTop (𝓝 (v i))
  have hgLp : hg.toLp g = v i := Lp.toLp_coeFn (v i) hg
  rw [← hgLp]
  simp_rw [← hLp]
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).mpr
  let d (n : ℕ) := f n - g
  have hd (n : ℕ) := (hf n).sub hg
  have hFin : (∫⁻ k, ‖g k‖ₑ ^ (2 : ℝ) ∂volume) ≠ ∞ := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hg.aestronglyMeasurable
    change eLpNorm g 2 volume ^ (2 : ℝ) = (∫⁻ k, ‖g k‖ₑ ^ (2 : ℝ) ∂volume) at h
    rw [← h]
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hg.ne
  have hInt : Tendsto (fun n => ∫⁻ k, ‖d n k‖ₑ ^ (2 : ℝ) ∂volume) atTop (𝓝 0) := by
    rw [← lintegral_zero (μ := (volume : Measure Space3))]
    refine tendsto_lintegral_of_dominated_convergence' (F := fun n k => ‖d n k‖ₑ ^ (2 : ℝ))
      (‖g ·‖ₑ ^ (2 : ℝ)) (fun n => (hd n).aestronglyMeasurable.enorm.pow_const _) ?_ hFin ?_
    · intro n
      refine .of_forall fun k => ENNReal.rpow_le_rpow ?_ (by norm_num)
      have hBound : ‖bandSymbol (a n) (b n) k - 1‖ ≤ 1 := by
        rw [bandSymbol, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonpos (sub_nonpos.mpr (radialBandTaper_mem _ _ k).2)]
        linarith [(radialBandTaper_mem (a n) (b n) k).1]
      have hFactor : d n k = (bandSymbol (a n) (b n) k - 1) * g k := by
        simp only [d, f, Pi.sub_apply, sub_mul, one_mul]
      rw [hFactor, enorm_mul]
      exact mul_le_of_le_one_left bot_le
        (by simpa only [ofReal_norm, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hBound)
    · filter_upwards [hPlateau] with k hk
      apply tendsto_const_nhds.congr'
      filter_upwards [hk] with n hn
      simp [d, f, hn]
  have hForm (n : ℕ) :
      eLpNorm (d n) 2 volume = (∫⁻ k, ‖d n k‖ₑ ^ (2 : ℝ) ∂volume) ^ (1/2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)
      (hd n).aestronglyMeasurable]
    norm_num [d]
  change Tendsto (fun n => eLpNorm (d n) 2 volume) atTop (𝓝 0)
  simp_rw [hForm]
  have h := (ENNReal.continuous_rpow_const (y := (1/2 : ℝ))).continuousAt.tendsto.comp hInt
  change Tendsto _ atTop (𝓝 ((0 : ℝ≥0∞) ^ (1/2 : ℝ))) at h
  rwa [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1/2)] at h

private theorem contraction_uniform_on_compact (P : ℕ → Phase →L[ℝ] Phase)
    (hNorm : ∀ n, ‖P n‖ ≤ 1) (hStrong : ∀ p, Tendsto (fun n => P n p) atTop (𝓝 p))
    {K : Set Phase} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p ∈ K, ‖P n p - p‖ < ε := by
  have hThird : 0 < ε / 3 := by positivity
  obtain ⟨G, _, hG, hCover⟩ := hK.finite_cover_balls hThird
  have hPoint : ∀ᶠ n in atTop, ∀ q ∈ G, ‖P n q - q‖ < ε / 3 := by
    apply (eventually_all_finite hG).mpr
    intro q _
    filter_upwards [(hStrong q).eventually (ball_mem_nhds q hThird)] with n hn
    simpa only [dist_eq_norm] using mem_ball.mp hn
  filter_upwards [hPoint] with n hn p hp
  obtain ⟨q, hq, hpq⟩ : ∃ q ∈ G, ‖p - q‖ < ε / 3 := by
    simpa only [Set.mem_iUnion, mem_ball, dist_eq_norm, exists_prop] using hCover hp
  have hMove : ‖P n (p - q)‖ ≤ ‖p - q‖ := by
    simpa only [one_mul] using (P n).le_of_opNorm_le (hNorm n) (p - q)
  calc
    ‖P n p - p‖ = ‖P n (p - q) + ((P n q - q) - (p - q))‖ := by
      rw [map_sub]
      congr 1
      abel
    _ ≤ ‖P n (p - q)‖ + (‖P n q - q‖ + ‖p - q‖) :=
      (norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)
    _ < ε := by linarith [hn q hq]


private theorem band_rate_coordinates (a b : ℝ) {L : Amp → Amp} (B : Phase →L[ℝ] Phase)
    (hL : ∀ y, SmoothEnergy y →
      SmoothEnergy (L y) ∧ B (coordinates 7 y) = coordinates 6 (L y))
    {y : Amp} (hy : SmoothEnergy y) :
    let χ := radialBandTaper a b
    coordinates 6 (weightedAmp (L (weightedAmp y χ)) χ) =
      bandPhase a b (B (bandPhase a b (coordinates 7 y))) := by
  intro χ
  obtain ⟨hSmooth, hRead⟩ := hL _ (band_smooth a b hy)
  rw [← bandPhase_coordinates a b (hSmooth 6), ← hRead, ← bandPhase_coordinates a b (hy 7)]

/-- Both taper defects of the fixed uncut path vanish uniformly. The
input defect is measured in order seven and the output defect in order six. -/
theorem radial_band_generator_defect_uniform {a b : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hInner : Tendsto a atTop (𝓝 0)) (hOuter : Tendsto b atTop atTop)
    {L : ℝ → Amp → Amp} (B : ℝ → Phase →L[ℝ] Phase) {T C : ℝ}
    (hC : 0 ≤ C) (hB : ∀ s ∈ Icc (-T) T, ‖B s‖ ≤ C)
    (hL : ∀ s ∈ Icc (-T) T, ∀ y, SmoothEnergy y →
      SmoothEnergy (L s y) ∧ B s (coordinates 7 y) = coordinates 6 (L s y))
    (u : ℝ → Amp) (hu : ∀ s ∈ Icc (-T) T, SmoothEnergy (u s))
    (hInput : ContinuousOn (fun s => coordinates 7 (u s)) (Icc (-T) T))
    (hOutput : ContinuousOn (fun s => coordinates 6 (L s (u s))) (Icc (-T) T)) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ Icc (-T) T,
      let χ := radialBandTaper (a n) (b n)
      ‖coordinates 6 (weightedAmp (L s (weightedAmp (u s) χ)) χ) -
        coordinates 6 (L s (u s))‖ < ε := by
  intro ε hε
  let P (n : ℕ) := bandPhase (a n) (b n)
  let w (s : ℝ) := coordinates 7 (u s)
  let r (s : ℝ) := coordinates 6 (L s (u s))
  have hStrong := bandPhase_tendsto ha hb hInner hOuter
  have hNorm (n : ℕ) := bandPhase_norm (a n) (b n)
  have hδ : 0 < ε / (2 * (C + 1)) := by positivity
  have hI := contraction_uniform_on_compact P hNorm hStrong
    (isCompact_Icc.image_of_continuousOn hInput) hδ
  have hO := contraction_uniform_on_compact P hNorm hStrong
    (isCompact_Icc.image_of_continuousOn hOutput) (half_pos hε)
  filter_upwards [hI, hO] with n hnI hnO s hs
  intro χ
  have h1 := hnI (w s) ⟨s, hs, rfl⟩
  have h2 := hnO (r s) ⟨s, hs, rfl⟩
  have hRead : B s (w s) = r s := (hL s hs _ (hu s hs)).2
  rw [band_rate_coordinates (a n) (b n) (B s) (hL s hs) (hu s hs)]
  change ‖P n (B s (P n (w s))) - r s‖ < ε
  have hContraction : ‖P n (B s (P n (w s) - w s))‖ ≤ (C + 1) * ‖P n (w s) - w s‖ := by
    calc
      _ ≤ ‖B s (P n (w s) - w s)‖ := by
        simpa only [one_mul] using (P n).le_of_opNorm_le (hNorm n) (B s (P n (w s) - w s))
      _ ≤ _ := (B s).le_of_opNorm_le ((hB s hs).trans (by linarith)) _
  have hSmall : ‖P n (B s (P n (w s) - w s))‖ < ε / 2 := by
    refine hContraction.trans_lt ((mul_lt_mul_of_pos_left h1 (by positivity)).trans_eq ?_)
    field_simp
  calc
    _ = ‖P n (B s (P n (w s) - w s)) + (P n (r s) - r s)‖ := by
      rw [map_sub, map_sub, hRead]
      congr 1
      abel
    _ ≤ _ := norm_add_le _ _
    _ < ε := by linarith

private theorem continuousOn_apply_of_strong {S : Set ℝ} {B : ℝ → Phase →L[ℝ] Phase}
    {C : ℝ} (hC : 0 ≤ C) (hB : ∀ s ∈ S, ‖B s‖ ≤ C)
    (hBc : ∀ p, ContinuousOn (fun s => B s p) S)
    {w : ℝ → Phase} (hw : ContinuousOn w S) :
    ContinuousOn (fun s => B s (w s)) S := by
  apply Metric.continuousOn_iff.mpr
  intro s hs ε hε
  have hε' : 0 < ε / (2 * (C + 1)) := by positivity
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousOn_iff.mp hw s hs _ hε'
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousOn_iff.mp (hBc (w s)) s hs _ (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hts => ?_⟩
  have hs1 := h1 t ht (hts.trans_le (min_le_left _ _))
  have hs2 := h2 t ht (hts.trans_le (min_le_right _ _))
  rw [dist_eq_norm] at hs1 hs2 ⊢
  have hMove : ‖B t (w t - w s)‖ < ε / 2 := by
    calc
      _ ≤ (C+1) * ‖w t - w s‖ := (B t).le_of_opNorm_le ((hB t ht).trans (by linarith)) _
      _ < (C+1) * (ε / (2 * (C+1))) := mul_lt_mul_of_pos_left hs1 (by positivity)
      _ = _ := by field_simp
  calc
    _ = ‖B t (w t - w s) + (B t (w s) - B s (w s))‖ := by
      rw [map_sub]
      congr 1
      abel
    _ ≤ _ := norm_add_le _ _
    _ < ε := by linarith

/-- Uniform forced stability passes the two-sided radial band paths to
the fixed uncut path in order-six energy. The larger smooth slab supplies
a neighborhood for the coordinate derivative at each comparison endpoint. -/
theorem radial_band_paths_converge_to_uncut_at_six {a b : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hInner : Tendsto a atTop (𝓝 0)) (hOuter : Tendsto b atTop atTop)
    {L : ℝ → Amp → Amp} (B : ℝ → Phase →L[ℝ] Phase) {T H C C₀ C₁ : ℝ}
    (hT : 0 ≤ T) (hTH : T < H) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hB : ∀ s ∈ Icc (-T) T, ‖B s‖ ≤ C)
    (hBc : ∀ p, ContinuousOn (fun s => B s p) (Icc (-T) T))
    (hL : ∀ s ∈ Icc (-T) T, ∀ y, SmoothEnergy y →
      SmoothEnergy (L s y) ∧ B s (coordinates 7 y) = coordinates 6 (L s y))
    (u : ℝ → Amp) (v : ℕ → ℝ → Amp)
    (hu : ∀ s ∈ Icc (-H) H, SmoothEnergy (u s)) (hv : ∀ n s, SmoothEnergy (v n s))
    (hUncut : ∀ s ∈ Icc (-T) T, ∀ m,
      HasDerivAt (fun r => coordinates m (u r)) (coordinates m (L s (u s))) s)
    (hBand : ∀ n s, s ∈ Icc (-T) T →
      let χ := radialBandTaper (a n) (b n)
      HasDerivAt (fun r => coordinates 6 (v n r))
        (coordinates 6 (weightedAmp (L s (weightedAmp (v n s) χ)) χ)) s)
    (hStart : ∀ n, v n 0 =ᵐ[volume] weightedAmp (u 0) (radialBandTaper (a n) (b n)))
    (hStable : ∀ n (w : ℝ → Amp) (E : ℝ → Phase) (M : ℝ), 0 ≤ M →
      (∀ s ∈ Icc (-T) T, SmoothEnergy (w s)) →
      (∀ s ∈ Icc (-T) T,
        let χ := radialBandTaper (a n) (b n)
        HasDerivAt (fun r => coordinates 6 (w r))
          (coordinates 6 (weightedAmp (L s (weightedAmp (w s) χ)) χ) + E s) s) →
      (∀ s ∈ Icc (-T) T, ‖E s‖ ≤ M) →
      ∀ s ∈ Icc (-T) T, xNorm 6 (w s)^2 ≤ C₀ * xNorm 6 (w 0)^2 + C₁ * M^2) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ Icc (-T) T, xNorm 6 (v n s - u s) < ε := by
  let S := Icc (-T) T
  let χ (n : ℕ) := radialBandTaper (a n) (b n)
  let w (n : ℕ) (s : ℝ) := v n s - u s
  let E (n : ℕ) (s : ℝ) :=
    coordinates 6 (weightedAmp (L s (weightedAmp (u s) (χ n))) (χ n)) -
      coordinates 6 (L s (u s))
  have hLarger : S ⊆ Ioo (-H) H :=
    Icc_subset_Ioo (by linarith) hTH
  have h0 : (0 : ℝ) ∈ S := ⟨neg_nonpos.mpr hT, hT⟩
  have hu' (s : ℝ) (hs : s ∈ S) : SmoothEnergy (u s) :=
    hu s (Ioo_subset_Icc_self (hLarger hs))
  have hDiff (n : ℕ) (s : ℝ) (hs : s ∈ S) : SmoothEnergy (w n s) :=
    fun m => x_sub (hv n s m) (hu' s hs m)
  have hInput : ContinuousOn (fun s => coordinates 7 (u s)) S :=
    fun s hs => (hUncut s hs 7).continuousAt.continuousWithinAt
  have hOutput : ContinuousOn (fun s => coordinates 6 (L s (u s))) S :=
    (continuousOn_apply_of_strong hC hB hBc hInput).congr
      (fun s hs => (hL s hs _ (hu' s hs)).2.symm)
  have hDefect := radial_band_generator_defect_uniform ha hb hInner hOuter B hC hB hL u hu'
    hInput hOutput
  have hEquation (n : ℕ) (s : ℝ) (hs : s ∈ S) :
      HasDerivAt (fun r => coordinates 6 (w n r))
        (coordinates 6 (weightedAmp (L s (weightedAmp (w n s) (χ n))) (χ n)) + E n s) s := by
    have hNear : (fun r => coordinates 6 (w n r)) =ᶠ[𝓝 s]
        (fun r => coordinates 6 (v n r) - coordinates 6 (u r)) := by
      filter_upwards [isOpen_Ioo.mem_nhds (hLarger hs)] with r hr
      exact coordinates_sub (hv n r 6) (hu r (Ioo_subset_Icc_self hr) 6)
    have h := ((hBand n s hs).sub (hUncut s hs 6)).congr_of_eventuallyEq hNear
    apply h.congr_deriv
    change coordinates 6 (weightedAmp (L s (weightedAmp (v n s) (χ n))) (χ n)) -
        coordinates 6 (L s (u s)) = _
    have hTaper (p : Amp) (hp : SmoothEnergy p) :
        coordinates 6 (weightedAmp (L s (weightedAmp p (χ n))) (χ n)) =
          bandPhase (a n) (b n) (B s (bandPhase (a n) (b n) (coordinates 7 p))) :=
      band_rate_coordinates (a n) (b n) (B s) (hL s hs) hp
    dsimp only [E]
    rw [hTaper _ (hv n s), hTaper _ (hDiff n s hs), hTaper _ (hu' s hs)]
    change _ = bandPhase (a n) (b n)
      (B s (bandPhase (a n) (b n) (coordinates 7 (v n s - u s)))) + _
    simp only [coordinates_sub (hv n s 7) (hu' s hs 7), map_sub]
    abel
  have hInitPhase (n : ℕ) :
      coordinates 6 (w n 0) = bandPhase (a n) (b n) (coordinates 6 (u 0)) - coordinates 6 (u 0) := by
    change coordinates 6 (v n 0 - u 0) = _
    rw [coordinates_sub (hv n 0 6) (hu' 0 h0 6), bandPhase_coordinates (a n) (b n) (hu' 0 h0 6),
      SmallBranch.coordinates_congr (hv n 0 6) (band_smooth (a n) (b n) (hu' 0 h0) 6) (hStart n)]
  have hInitLim : Tendsto (fun n => ‖coordinates 6 (w n 0)‖) atTop (𝓝 0) := by
    simp_rw [hInitPhase]
    have h := ((bandPhase_tendsto ha hb hInner hOuter (coordinates 6 (u 0))).sub
      (tendsto_const_nhds (x := coordinates 6 (u 0)))).norm
    simpa only [sub_self, norm_zero] using h
  intro ε hε
  let D := C₀ + C₁ + 1
  let δ := ε / Real.sqrt D
  have hD : 0 < D := by dsimp [D]; positivity
  have hδ : 0 < δ := div_pos hε (Real.sqrt_pos.mpr hD)
  let K := Real.sqrt (Fintype.card Component)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hSmallInit : ∀ᶠ n in atTop, xNorm 6 (w n 0) < δ := by
    have hRadius : 0 < δ / (K+1) := by positivity
    filter_upwards [hInitLim.eventually_lt_const hRadius] with n hn
    calc
      _ ≤ K * ‖coordinates 6 (w n 0)‖ := xNorm_le_coordinates (hDiff n 0 h0 6)
      _ ≤ (K+1) * ‖coordinates 6 (w n 0)‖ := by gcongr; linarith
      _ < (K+1) * (δ / (K+1)) := mul_lt_mul_of_pos_left hn (by positivity)
      _ = δ := by field_simp
  have hScale : D * δ^2 = ε^2 := by
    rw [show δ^2 = ε^2 / D by
      dsimp only [δ]
      rw [div_pow, Real.sq_sqrt hD.le]]
    field_simp
  filter_upwards [hSmallInit, hDefect δ hδ] with n hn hEn s hs
  have hBound := hStable n (w n) (E n) δ hδ.le (hDiff n) (hEquation n)
    (fun t ht => (hEn t ht).le) s hs
  apply (sq_lt_sq₀ (xNorm_nonneg 6 (w n s)) hε.le).mp
  calc
    _ ≤ C₀ * xNorm 6 (w n 0)^2 + C₁ * δ^2 := hBound
    _ ≤ (C₀ + C₁) * δ^2 := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left
        ((sq_lt_sq₀ (xNorm_nonneg 6 (w n 0)) hδ.le).mpr hn).le hC₀) le_rfl
    _ < D * δ^2 := mul_lt_mul_of_pos_right (by dsimp [D]; linarith) (sq_pos_of_pos hδ)
    _ = ε^2 := hScale

end QG.Scalar.Geometry.Dirichlet
