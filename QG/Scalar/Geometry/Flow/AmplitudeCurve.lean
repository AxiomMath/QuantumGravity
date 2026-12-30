import QG.Scalar.Geometry.Dirichlet.HamiltonianBranch
import QG.Scalar.Geometry.Flow.CutFlowMultiplier

/-! The physical L² amplitude difference of a solved Hamiltonian curve.
Bounded infrared multipliers let us first apply the mean value theorem in
phase space and then pass to the full amplitude multiplier. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Geometry
open ScalarModel Boson Canonical.BH.RegularFlow Dirichlet

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2000000

private def amplitudeWeight (c : Constants) (k : Space3) : ℝ :=
  (Real.sqrt (c.hbar * ‖k‖))⁻¹

private def boundedAmplitudeWeight (c : Constants) (N : ℕ) (k : Space3) : ℝ :=
  min (N : ℝ) (amplitudeWeight c k)

private theorem amplitudeWeight_measurable (c : Constants) : Measurable (amplitudeWeight c) :=
  (Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_norm)).inv

private theorem boundedWeight_measurable (c : Constants) (N : ℕ) :
    Measurable (boundedAmplitudeWeight c N) :=
  measurable_const.min (amplitudeWeight_measurable c)

private theorem boundedWeight_nonneg (c : Constants) (N : ℕ) (k : Space3) :
    0 ≤ boundedAmplitudeWeight c N k :=
  le_min (Nat.cast_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))

private theorem boundedWeight_le (c : Constants) (N : ℕ) (k : Space3) :
    |boundedAmplitudeWeight c N k| ≤ (N : ℝ) := by
  rw [abs_of_nonneg (boundedWeight_nonneg c N k)]
  exact min_le_left _ _

private theorem xWeight_zero_eq (v : Amp) : xWeight 0 v = v := by
  funext k
  simp [xWeight, weightedAmp]

private theorem boundedWeight_valid (c : Constants) (N : ℕ) {v : Amp} (hv : X 0 v) :
    X 0 (weightedAmp v (boundedAmplitudeWeight c N)) := by
  simpa only [X, xWeight_zero_eq] using
    (weighted_amplitude_of_X hv (boundedWeight_measurable c N)
      (fun k => by simpa only [pow_zero, mul_one] using boundedWeight_le c N k)).1

private theorem boundedWeight_complex_bound (c : Constants) (N : ℕ) (k : Space3) :
    ‖(Complex.ofReal ∘ boundedAmplitudeWeight c N) k‖ ≤ (N : ℝ) := by
  simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using boundedWeight_le c N k

private def boundedAmplitudeMap (c : Constants) (N : ℕ) : Phase →L[ℝ] Phase :=
  mulPhase (Complex.continuous_ofReal.measurable.comp (boundedWeight_measurable c N))
    (boundedWeight_complex_bound c N)

private theorem coordinates_zero_ae {v : Amp} (hv : X 0 v) (i : Component) :
    ⇑(coordinates 0 v i) =ᵐ[volume] fun k => v k i := by
  rw [coordinates, dite_eq_left (hv.1 i)]
  simpa only [xWeight_zero_eq] using (hv.1 i).coeFn_toLp

private theorem boundedAmplitudeMap_apply (c : Constants) (N : ℕ) {v : Amp} (hv : X 0 v) :
    boundedAmplitudeMap c N (coordinates 0 v) =
      coordinates 0 (weightedAmp v (boundedAmplitudeWeight c N)) := by
  funext i
  apply Lp.ext
  filter_upwards [mulPhase_ae (Complex.continuous_ofReal.measurable.comp
      (boundedWeight_measurable c N))
      (boundedWeight_complex_bound c N)
      (coordinates 0 v) i, coordinates_zero_ae hv i,
      coordinates_zero_ae (boundedWeight_valid c N hv) i] with k hm hsrc htgt
  change (boundedAmplitudeMap c N (coordinates 0 v) i) k = _ at hm
  rw [hm, hsrc, htgt]
  simp only [Function.comp_apply, weightedAmp, Pi.smul_apply, Complex.real_smul]

private theorem amplitudeWeight_mul_norm (c : Constants) (k : Space3) :
    amplitudeWeight c k * ‖k‖ = (Real.sqrt c.hbar)⁻¹ * Real.sqrt ‖k‖ := by
  have hroot : (Real.sqrt ‖k‖)⁻¹ * ‖k‖ = Real.sqrt ‖k‖ := by
    by_cases hk : ‖k‖ = 0
    · simp [hk]
    · have hp : 0 < Real.sqrt ‖k‖ :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hk))
      calc
        _ = (Real.sqrt ‖k‖)⁻¹ * (Real.sqrt ‖k‖ * Real.sqrt ‖k‖) := by
          rw [← pow_two, Real.sq_sqrt (norm_nonneg _)]
        _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
  rw [amplitudeWeight, Real.sqrt_mul c.quantum.le, mul_inv_rev]
  calc
    _ = (Real.sqrt c.hbar)⁻¹ * ((Real.sqrt ‖k‖)⁻¹ * ‖k‖) := by ring
    _ = _ := by rw [hroot]

private theorem boundedAmplitude_velocity (c : Constants) (N : ℕ) {v : Amp} (hv : X 2 v) :
    normAmp (weightedAmp (vectorField v) (boundedAmplitudeWeight c N)) ≤
      (Real.sqrt c.hbar)⁻¹ * xNorm 2 v := by
  let w (k : Space3) := boundedAmplitudeWeight c N k * ‖k‖
  have hw : Measurable w := (boundedWeight_measurable c N).mul measurable_norm
  have hb (k : Space3) : |w k| ≤ (Real.sqrt c.hbar)⁻¹ * bracket k ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg (boundedWeight_nonneg c N k) (norm_nonneg k))]
    calc
      _ ≤ amplitudeWeight c k * ‖k‖ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg k)
      _ = (Real.sqrt c.hbar)⁻¹ * Real.sqrt ‖k‖ := amplitudeWeight_mul_norm c k
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
        rw [bracket, Real.sq_sqrt (by positivity)]
        exact Real.sqrt_le_iff.mpr ⟨by positivity,
          by nlinarith [sq_nonneg (‖k‖ - 1 / 2), sq_nonneg (‖k‖ ^ 2)]⟩
  obtain ⟨hwv, hnorm⟩ := weighted_amplitude_of_X hv hw hb
  have he : weightedAmp (vectorField v) (boundedAmplitudeWeight c N) =
      (-Complex.I) • weightedAmp v w := by
    funext k i
    simp only [vectorField, weightedAmp, Pi.smul_apply, Complex.real_smul,
      smul_eq_mul, w, Complex.ofReal_mul]
    ring
  rw [he, ← ampLp_norm (amplitude_smul _ hwv), ampLp_smul _ hwv, norm_smul,
    norm_neg, Complex.norm_I, one_mul, ampLp_norm hwv]
  exact hnorm

private theorem packed_weighted (w : Space3 → ℝ) (v : Amp) :
    packFrame (weightedAmp v w) = fun k => w k • packFrame v k := rfl

private theorem amplitude_of_bounded_norms (c : Constants) {v : Amp} (hv : X 0 v)
    {M : ℝ} (hM : ∀ N : ℕ, normAmp (weightedAmp v (boundedAmplitudeWeight c N)) ≤ M) :
    Amplitude (toAmp c v) ∧ normAmp (toAmp c v) ≤ M := by
  change Amplitude (weightedAmp v (amplitudeWeight c)) ∧
    normAmp (weightedAmp v (amplitudeWeight c)) ≤ M
  have hvA : Amplitude v := by simpa only [X, xWeight_zero_eq] using hv
  let a := weightedAmp v (amplitudeWeight c)
  let aN := fun N : ℕ => weightedAmp v (boundedAmplitudeWeight c N)
  have haN (N : ℕ) : Amplitude (aN N) := by
    simpa only [aN, X, xWeight_zero_eq] using boundedWeight_valid c N hv
  have hmeas : AEStronglyMeasurable (packFrame a) volume := by
    dsimp only [a]
    rw [packed_weighted]
    exact (amplitudeWeight_measurable c).aestronglyMeasurable.smul
      (packFrame_memLp _ hvA).aestronglyMeasurable
  have hcut (N : ℕ) : eLpNorm (packFrame (aN N)) 2 volume ≤ ENNReal.ofReal M := by
    rw [← eLpNorm_congr_ae (packFrame_memLp _ (haN N)).coeFn_toLp, ← Lp.enorm_def, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    have hn := hM N
    rw [← ampLp_norm (haN N)] at hn
    simpa only [ampLp, dite_eq_left (haN N)] using hn
  have hlim : ∀ᵐ k ∂volume, Tendsto (fun N => packFrame (aN N) k) atTop (𝓝 (packFrame a k)) := by
    refine Eventually.of_forall fun k => tendsto_const_nhds.congr' ?_
    refine (eventually_ge_atTop ⌈amplitudeWeight c k⌉₊).mono fun N hN => ?_
    have hw := (Nat.le_ceil (amplitudeWeight c k)).trans (Nat.cast_le.mpr hN)
    simp only [aN, a, packed_weighted, boundedAmplitudeWeight, min_eq_right hw]
  have hb := Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hcut)
    (fun N => (packFrame_memLp _ (haN N)).aestronglyMeasurable) hmeas hlim
  have hmem : MemLp (packFrame a) 2 volume := hb.trans_lt ENNReal.ofReal_lt_top
  have ha : Amplitude a :=
    ⟨fun i => (PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) i).comp_memLp' hmem,
      hvA.2.mono fun k hk => by
        simpa only [a, weightedAmp, Complex.coe_smul] using screen_smul (amplitudeWeight c k : ℂ) hk⟩
  refine ⟨ha, ?_⟩
  rw [← ampLp_norm ha]
  simp only [ampLp, dite_eq_left ha, Lp.norm_def]
  rw [eLpNorm_congr_ae (packFrame_memLp _ ha).coeFn_toLp]
  have hM₀ := (Real.sqrt_nonneg _).trans (hM 0)
  simpa only [ENNReal.toReal_ofReal hM₀] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hb

/-- Integrating a Hamiltonian velocity controls the physical amplitude
of increments with a constant independent of the infrared cutoff. -/
theorem amplitude_of_velocity_bound_within (c : Constants) {a b : ℝ} {f g : ℝ → Amp} {M : ℝ}
    (hs : ∀ t ∈ Icc a b, X 0 (f t))
    (hg : ∀ t ∈ Icc a b, X 2 (g t) ∧ xNorm 2 (g t) ≤ M)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt (coordinates 0 ∘ f) (coordinates 0 (vectorField (g t))) (Icc a b) t)
    (t s : ℝ) (ht : t ∈ Icc a b) (hu : s ∈ Icc a b) :
    Amplitude (toAmp c (f t - f s)) ∧ normAmp (toAmp c (f t - f s)) ≤
      Real.sqrt (Fintype.card Component) * ((Real.sqrt c.hbar)⁻¹ * M) * |t - s| := by
  let D := (Real.sqrt c.hbar)⁻¹ * M
  let C := Real.sqrt (Fintype.card Component)
  have hdiff := x_sub (hs t ht) (hs s hu)
  apply amplitude_of_bounded_norms c hdiff
  intro N
  let F (u : ℝ) := boundedAmplitudeMap c N (coordinates 0 (f u))
  let V (u : ℝ) := boundedAmplitudeMap c N (coordinates 0 (vectorField (g u)))
  have hder (u : ℝ) (hu : u ∈ Icc a b) : HasDerivWithinAt F (V u) (Icc a b) u :=
    (boundedAmplitudeMap c N).hasFDerivAt.comp_hasDerivWithinAt u (hd u hu)
  have hbound (u : ℝ) (hu : u ∈ Icc a b) : ‖V u‖ ≤ D := by
    let v := g u
    obtain ⟨hv, hb⟩ := hg u hu
    have hv₀ : X 0 (vectorField v) := vectorField_X0 hv
    rw [show V u = boundedAmplitudeMap c N (coordinates 0 (vectorField v)) from rfl,
      boundedAmplitudeMap_apply c N hv₀]
    apply (coordinates_norm_le_xNorm (boundedWeight_valid c N hv₀)).trans
    rw [xNorm, xWeight_zero_eq]
    apply (boundedAmplitude_velocity c N hv).trans
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
    exact hb
  have hstep : ‖F t - F s‖ ≤ D * |t - s| := by
    simpa only [Real.norm_eq_abs] using (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      hder hbound hu ht
  have he : F t - F s = coordinates 0 (weightedAmp (f t - f s) (boundedAmplitudeWeight c N)) := by
    dsimp only [F]
    rw [← map_sub, ← coordinates_sub (hs t ht) (hs s hu),
      boundedAmplitudeMap_apply c N hdiff]
  rw [he] at hstep
  have hnorm := xNorm_le_coordinates (boundedWeight_valid c N hdiff)
  rw [xNorm, xWeight_zero_eq] at hnorm
  exact hnorm.trans ((mul_le_mul_of_nonneg_left hstep (Real.sqrt_nonneg _)).trans_eq
    (mul_assoc C D _).symm)

theorem amplitude_of_velocity_bound (c : Constants) {a b : ℝ} {f g : ℝ → Amp} {M : ℝ}
    (hs : ∀ t ∈ Icc a b, X 0 (f t))
    (hg : ∀ t ∈ Icc a b, X 2 (g t) ∧ xNorm 2 (g t) ≤ M)
    (hd : ∀ t ∈ Icc a b, HasDerivAt (coordinates 0 ∘ f) (coordinates 0 (vectorField (g t))) t)
    (t s : ℝ) (ht : t ∈ Icc a b) (hu : s ∈ Icc a b) :
    Amplitude (toAmp c (f t - f s)) ∧ normAmp (toAmp c (f t - f s)) ≤
      Real.sqrt (Fintype.card Component) * ((Real.sqrt c.hbar)⁻¹ * M) * |t - s| :=
  amplitude_of_velocity_bound_within c hs hg (fun u h => (hd u h).hasDerivWithinAt) t s ht hu

/-- Uniform control after capping the physical multiplier gives the
same bound for the complete amplitude. -/
theorem amplitude_bound_of_truncations (c : Constants) {v : Amp} (hv : X 0 v)
    {M : ℝ} (hM : ∀ N : ℕ, normAmp (weightedAmp v
      (fun k => min (N : ℝ) (Real.sqrt (c.hbar * ‖k‖))⁻¹)) ≤ M) :
    normAmp (toAmp c v) ≤ M :=
  (amplitude_of_bounded_norms c hv hM).2

variable {c : Constants}

/-- The infrared amplitude of each increment is square integrable on a
solved closed interval, even when the starting amplitude is not. -/
theorem HamiltonianBranch.amplitude_difference (H : HamiltonianBranch c) {y : Amp}
    {f : ℝ → Amp} {T : ℝ} (hf : solves H.radius H.gradient.grad y f T) :
    ∃ K : ℝ, ∀ t s, |t| ≤ T → |s| ≤ T →
      Amplitude (toAmp c (f t - f s)) ∧ normAmp (toAmp c (f t - f s)) ≤ K * |t - s| := by
  let M := H.bound * H.radius
  refine ⟨Real.sqrt (Fintype.card Component) * ((Real.sqrt c.hbar)⁻¹ * M), fun t s ht hs => ?_⟩
  refine amplitude_of_velocity_bound c (g := fun u => H.gradient.grad (f u))
    (fun u hu => (hf.2 u hu).2.1 0) ?_ (fun u hu => solves_coordinates_hasDerivAt hf 0 u hu)
    t s (abs_le.mp ht) (abs_le.mp hs)
  intro u hu
  have h := (hf.2 u hu).1
  obtain ⟨hv, hb, _⟩ := H.analytic (f u) h
  exact ⟨hv, ((le_add_of_nonneg_left (abs_nonneg _)).trans hb).trans
    (mul_le_mul_of_nonneg_left h.2.le (zero_le_one.trans H.bound_ge_one))⟩

end QG.Scalar.Geometry
