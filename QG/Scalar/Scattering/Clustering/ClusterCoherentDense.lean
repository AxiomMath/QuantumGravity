import QG.Scalar.Scattering.Clustering.ClusterEntire

/-! Weighted count density of finite sums of coherent Fock vectors. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition QG.Spectral

open private orderedCount_wave from QG.Scalar.Scattering.Products.OrderedPower

variable {H : Hilbert} (S : Sectors H)

private abbrev clusterCoherentSpan : Submodule ℂ H.E :=
  Submodule.span ℂ {v : H.E | ∃ f, Amplitude f ∧ v = S.expVec f}

private theorem clusterCoherent_count_scale (a : ℂ) {f : Amp} (hf : Amplitude f) (n : ℕ) :
    orderedCount S n (S.expVec (a • f)) = a^n • orderedCount S n (S.expVec f) := by
  apply S.ext
  intro m
  filter_upwards [orderedCount_wave S n m (S.expVec (a • f)),
    orderedCount_wave S n m (S.expVec f), S.exponential (amplitude_smul a hf) m, S.exponential hf m,
    S.wave_smul m (a^n) (orderedCount S n (S.expVec f))]
    with k h₁ h₂ hScaled hBase hSmul
  change S.wave m (a^n • orderedCount S n (S.expVec f)) k =
    a^n • S.wave m (orderedCount S n (S.expVec f)) k at hSmul
  rw [h₁, hSmul, h₂]
  by_cases hm : m = n
  · subst m
    simp only [ite_true, hScaled, hBase, exponential_scale, Pi.smul_apply]
  · simp only [hm, ite_false, smul_zero]

private theorem clusterCoherent_span_scale (a : ℂ) {v : H.E} (hv : v ∈ clusterCoherentSpan S) :
    ∃ w ∈ clusterCoherentSpan S, ∀ n, orderedCount S n w = a^n • orderedCount S n v := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    exact ⟨S.expVec (a • f), Submodule.subset_span ⟨_, amplitude_smul a hf, rfl⟩,
      clusterCoherent_count_scale S a hf⟩
  | zero =>
    exact ⟨0, (clusterCoherentSpan S).zero_mem, fun n => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, hp, hpx⟩ := hx
    obtain ⟨q, hq, hqy⟩ := hy
    exact ⟨p+q, (clusterCoherentSpan S).add_mem hp hq, fun n => by
      simp only [map_add, hpx, hqy, smul_add]⟩
  | smul b x _ hx =>
    obtain ⟨p, hp, hpx⟩ := hx
    exact ⟨b • p, (clusterCoherentSpan S).smul_mem b hp, fun n => by
      rw [map_smul, map_smul, hpx, smul_comm]⟩

private theorem clusterCoherent_unscale {a : ℂ} (ha : a ≠ 0) {u v : H.E}
    (h : ∀ n : ℕ, orderedCount S n v = a^n • orderedCount S n u) (n : ℕ) :
    orderedCount S n u = (a⁻¹)^n • orderedCount S n v := by
  rw [h n, smul_smul, ← mul_pow, inv_mul_cancel₀ ha, one_pow, one_smul]

private theorem clusterCoherent_weight_bound {B : ℝ} (hB : 1 ≤ B) {u v : H.E}
    (h : ∀ n : ℕ, orderedCount S n u = ((((2*B : ℝ) : ℂ)⁻¹)^n) • orderedCount S n v) :
    Summable (fun n : ℕ => B^n * ‖orderedCount S n u‖) ∧ countMass S B u ≤ 2 * ‖v‖ := by
  have hB₂ : 0 < 2*B := by linarith
  have hCoeff (n : ℕ) : B^n * ‖((((2*B : ℝ) : ℂ)⁻¹)^n)‖ = (1/2 : ℝ)^n := by
    rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB₂, ← mul_pow]
    congr 1
    field_simp
  have hDom (n : ℕ) : B^n * ‖orderedCount S n u‖ ≤ (1/2 : ℝ)^n * ‖v‖ := by
    rw [h n, norm_smul, ← mul_assoc, hCoeff]
    exact mul_le_mul_of_nonneg_left
      ((fromSpectral (ShellObservable.number.spectral S)).toEvents.contract
        (measurableSet_singleton _) v)
      (by positivity)
  have hGeom := summable_geometric_two.mul_right ‖v‖
  have hSum := Summable.of_nonneg_of_le
    (fun n : ℕ => mul_nonneg (pow_nonneg (zero_le_one.trans hB) n) (norm_nonneg _)) hDom hGeom
  refine ⟨hSum, (hSum.tsum_le_tsum hDom hGeom).trans_eq ?_⟩
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)]
  norm_num

/-- Every finite sum of coherent vectors is count-entire. -/
theorem countEntire_of_coherentSpan {u : H.E}
    (hu : u ∈ Submodule.span ℂ {v : H.E | ∃ f, Amplitude f ∧ v = S.expVec f}) :
    CountEntire S u := by
  intro B hB
  have hB₂ : (((2*B : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  obtain ⟨v, _, hv⟩ := clusterCoherent_span_scale S ((2*B : ℝ) : ℂ) hu
  exact (clusterCoherent_weight_bound S hB (clusterCoherent_unscale S hB₂ hv)).1

/-- Every exponential vector of a valid amplitude is count-entire. -/
theorem countEntire_expVec {f : Amp} (hf : Amplitude f) : CountEntire S (S.expVec f) :=
  countEntire_of_coherentSpan S (Submodule.subset_span ⟨f, hf, rfl⟩)

private theorem clusterCoherent_upscale {u : H.E} (hu : CountEntire S u)
    {B : ℝ} (hB : 1 ≤ B) :
    ∃ v : H.E, ∀ n : ℕ, orderedCount S n v = (((2*B : ℝ) : ℂ)^n) • orderedCount S n u := by
  let t : ℝ := 2*B
  let v := ∑' n : ℕ, (t : ℂ)^n • orderedCount S n u
  have ht : 1 ≤ t := by dsimp [t]; linarith
  have hSum : Summable (fun n : ℕ => (t : ℂ)^n • orderedCount S n u) := by
    apply Summable.of_norm
    simpa only [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (zero_le_one.trans ht)] using hu t ht
  refine ⟨v, fun n => ?_⟩
  change orderedCount S n (∑' m : ℕ, (t : ℂ)^m • orderedCount S m u) = _
  rw [(orderedCount S n).map_tsum hSum, tsum_eq_single n]
  · rw [map_smul, orderedCount_count, ite_eq_left rfl]
  · intro m hm
    rw [map_smul, orderedCount_count, ite_eq_right hm.symm, smul_zero]

/-- At any fixed exponential count weight, coherent finite sums approximate
every count-entire vector. -/
theorem exists_coherentSpan_countMass_lt {u : H.E} (hu : CountEntire S u)
    {B : ℝ} (hB : 1 ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ Submodule.span ℂ {v : H.E | ∃ f, Amplitude f ∧ v = S.expVec f},
      CountEntire S w ∧ countMass S B (u-w) < ε := by
  have hSet : (S.expVec '' {f | Amplitude f}) =
      {v : H.E | ∃ f, Amplitude f ∧ v = S.expVec f} := by
    ext v
    exact ⟨fun ⟨f, hf, he⟩ => ⟨f, hf, he.symm⟩, fun ⟨f, hf, he⟩ => ⟨f, hf, he.symm⟩⟩
  have hDense : Dense (clusterCoherentSpan S : Set H.E) := by
    simpa only [hSet] using S.expVec_total
  let a : ℂ := ((2*B : ℝ) : ℂ)
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  obtain ⟨U, hU⟩ := clusterCoherent_upscale S hu hB
  obtain ⟨V, hV, hNear⟩ := Metric.mem_closure_iff.mp (hDense U) (ε/2) (by positivity)
  obtain ⟨w, hw, hwScale⟩ := clusterCoherent_span_scale S a⁻¹ hV
  have hDiff (n : ℕ) : orderedCount S n (u-w) =
      (a⁻¹)^n • orderedCount S n (U-V) := by
    rw [map_sub, map_sub, smul_sub, clusterCoherent_unscale S ha hU n, hwScale n]
  refine ⟨w, hw, countEntire_of_coherentSpan S hw,
    ((clusterCoherent_weight_bound S hB hDiff).2).trans_lt ?_⟩
  have hNorm : ‖U-V‖ < ε/2 := by
    simpa only [dist_comm V U, dist_eq_norm] using hNear
  linarith

end QG.Scalar.Scattering
