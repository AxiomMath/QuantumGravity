import QG.Scalar.Fields.Reconstruction.PositiveQuant
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Operator-norm regularity of the exact finite-rank positive quantization. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff FourierTransform NNReal SchwartzMap Topology

namespace QG.Scalar.Fields
open ScalarModel

variable {n : ℕ}

private abbrev Coordinates (n : ℕ) := Fin n → ℝ
private abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def euclideanCoordinates : Euclidean n ≃L[ℝ] Coordinates n :=
  PiLp.continuousLinearEquiv 2 ℝ _

private def sourceFrequency (ξ : Coordinates n) : Euclidean n :=
  (2 * Real.pi)⁻¹ • WithLp.toLp 2 ξ

private theorem fourierWeight_eq_normalized_fourier {A : Coordinates n → ℝ}
    {S : 𝓢(Euclidean n, ℂ)}
    (hS : ∀ z, S z = (A (euclideanCoordinates z) : ℂ)) (ξ : Coordinates n) :
    fourierWeight A ξ = ((2 * Real.pi : ℝ) ^ n)⁻¹ • (𝓕 S) (sourceFrequency ξ) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  have hm := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  have hphase (z : Euclidean n) :
      -2 * Real.pi * inner ℝ z (sourceFrequency ξ) =
        -(∑ i, ξ i * euclideanCoordinates z i) := by
    rw [sourceFrequency, real_inner_smul_right]
    have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [← mul_assoc, show (-2 : ℝ) * Real.pi = -(2 * Real.pi) by ring,
      neg_mul, mul_inv_cancel₀ hπ, neg_one_mul]
    congr 1
  have hi : (∫ z : Euclidean n, Complex.exp (↑(-2 * Real.pi *
      inner ℝ z (sourceFrequency ξ)) * Complex.I) • S z) =
      ∫ z : Coordinates n, A z * cis (-(∑ i, ξ i * z i)) := by
    rw [← hm.integral_comp']
    apply integral_congr_ae
    filter_upwards with z
    rw [hphase, hS z]
    change Complex.exp (↑(-(∑ i, ξ i * euclideanCoordinates z i)) * Complex.I) *
      (A (euclideanCoordinates z) : ℂ) =
      (A (euclideanCoordinates z) : ℂ) *
        Complex.exp (Complex.I * ↑(-(∑ i, ξ i * euclideanCoordinates z i)))
    rw [mul_comm _ Complex.I, mul_comm]
  rw [hi, fourierWeight, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, div_eq_inv_mul]

section Families

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem slice_smooth {F : P → E → ℂ}
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) (p : P) : ContDiff ℝ ∞ (F p) :=
  hF.comp (contDiff_const.prodMk contDiff_id)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℝ E] in
private theorem slice_support {F : P → E → ℂ} {K : Set E} (hK : IsCompact K)
    (hzero : ∀ p z, z ∉ K → F p z = 0) (p : P) : HasCompactSupport (F p) :=
  HasCompactSupport.intro hK (hzero p)

private theorem slice_iteratedFDeriv_continuous {F : P → E → ℂ}
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) (i : ℕ) :
    Continuous (fun pz : P × E => iteratedFDeriv ℝ i (F pz.1) pz.2) := by
  let j : E →L[ℝ] P × E := (0 : E →L[ℝ] P).prod (ContinuousLinearMap.id ℝ E)
  let M := ContinuousMultilinearMap.compContinuousLinearMapL
    (F := ℂ) (fun _ : Fin i => j)
  have hEq (p : P) (z : E) : iteratedFDeriv ℝ i (F p) z =
      M (iteratedFDeriv ℝ i (Function.uncurry F) (p, z)) := by
    let G (q : P × E) := Function.uncurry F ((p, 0) + q)
    have hG : ContDiff ℝ ∞ G := hF.comp (contDiff_const.add contDiff_id)
    have hz (z : E) : (p, (0 : E)) + j z = (p, z) := by
      simp [j, Prod.mk_add_mk]
    have hf : F p = G ∘ j := by
      funext z
      exact congrArg (Function.uncurry F) (hz z) |>.symm
    rw [hf, j.iteratedFDeriv_comp_right hG _ (by simp), iteratedFDeriv_comp_add_left, hz z]
    rfl
  simp_rw [hEq]
  exact M.continuous.comp (hF.continuous_iteratedFDeriv (by simp))

private theorem schwartz_slices_bounded {F : P → E → ℂ}
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) {K : Set E} (hK : IsCompact K)
    (hzero : ∀ p z, z ∉ K → F p z = 0) {T : Set P} (hT : IsCompact T) (k i : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ T,
      SchwartzMap.seminorm ℝ k i ((slice_support hK hzero p).toSchwartzMap (slice_smooth hF p)) ≤ M := by
  have hc : Continuous (fun pz : P × E => ‖pz.2‖ ^ k * ‖iteratedFDeriv ℝ i (F pz.1) pz.2‖) :=
    (continuous_snd.norm.pow k).mul (slice_iteratedFDeriv_continuous hF i).norm
  obtain ⟨M, hM⟩ := (hT.prod hK).bddAbove_image hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun p hp => SchwartzMap.seminorm_le_bound ℝ k i _
    (le_max_right _ _) fun z => ?_⟩
  change ‖z‖ ^ k * ‖iteratedFDeriv ℝ i (F p) z‖ ≤ max M 0
  by_cases hz : z ∈ K
  · exact (hM ⟨(p, z), ⟨hp, hz⟩, rfl⟩).trans (le_max_left _ _)
  · have hts : tsupport (F p) ⊆ K :=
      closure_minimal (fun z hz' => by by_contra hn; exact hz' (hzero p z hn)) hK.isClosed
    have hD : iteratedFDeriv ℝ i (F p) z = 0 := by
      by_contra h
      exact hz (hts (tsupport_iteratedFDeriv_subset i (subset_closure h)))
    simp [hD]

end Families

private theorem fourier_schwartz_seminorm_bound (r i : ℕ) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ≥0, ∀ f : 𝓢(Euclidean n, ℂ),
      SchwartzMap.seminorm ℝ r i (𝓕 f) ≤ (C : ℝ) * ∑ j ∈ S, SchwartzMap.seminorm ℝ j.1 j.2 f := by
  let F := FourierTransform.fourierCLM ℝ 𝓢(Euclidean n, ℂ)
  let q := (SchwartzMap.seminorm ℝ r i).comp F.toLinearMap
  have hq : Continuous q :=
    ((schwartz_withSeminorms ℝ (Euclidean n) ℂ).continuous_seminorm (r, i)).comp F.continuous
  obtain ⟨S, C, _, hC⟩ := Seminorm.bound_sum_of_continuous
    (schwartz_withSeminorms ℝ (Euclidean n) ℂ) q hq
  refine ⟨S, C, fun f => ?_⟩
  have hsum (J : Finset (ℕ × ℕ)) :
      (∑ j ∈ J, schwartzSeminormFamily ℝ (Euclidean n) ℂ j) f =
        ∑ j ∈ J, SchwartzMap.seminorm ℝ j.1 j.2 f := by
    classical
    induction J using Finset.induction_on with
    | empty => simp
    | insert j J hj ih => simp [hj, schwartzSeminormFamily]
  have h := Seminorm.le_def.mp hC f
  rw [smul_apply, hsum] at h
  exact h

/-- A jointly smooth real symbol family with common compact support has a single integrable
majorant for its exact Fourier weights on each compact parameter set. -/
theorem fourierWeight_uniform_majorant {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {A : P → Coordinates n → ℝ}
    (hA : ContDiff ℝ ∞ (Function.uncurry A)) {K : Set (Coordinates n)} (hK : IsCompact K)
    (hzero : ∀ p z, z ∉ K → A p z = 0) {T : Set P} (hT : IsCompact T) :
    ∃ g : Coordinates n → ℝ, Integrable g ∧ (∀ ξ, 0 ≤ g ξ) ∧
      ∀ p ∈ T, ∀ ξ, ‖fourierWeight (A p) ξ‖ ≤ g ξ := by
  let e : Euclidean n ≃L[ℝ] Coordinates n := euclideanCoordinates
  let K' := e.symm '' K
  let F (p : P) (z : Euclidean n) : ℂ := A p (e z)
  have hK' : IsCompact K' := hK.image e.symm.continuous
  have hc : ContDiff ℝ ∞ (Function.uncurry F) :=
    Complex.ofRealCLM.contDiff.comp (hA.comp (contDiff_fst.prodMk (e.contDiff.comp contDiff_snd)))
  have hzero' (p : P) (z : Euclidean n) (hz : z ∉ K') : F p z = 0 := by
    have he : e z ∉ K := fun h => hz ⟨e z, h, e.symm_apply_apply z⟩
    simp [F, hzero p (e z) he]
  let S (p : P) := (slice_support hK' hzero' p).toSchwartzMap (slice_smooth hc p)
  let r := (volume : Measure (Euclidean n)).integrablePower
  have hb (j : ℕ × ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ T, SchwartzMap.seminorm ℝ j.1 j.2 (S p) ≤ M :=
    schwartz_slices_bounded hc hK' hzero' hT j.1 j.2
  choose M hM hMb using hb
  have hf (l : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ T, SchwartzMap.seminorm ℝ l 0 (𝓕 (S p)) ≤ C := by
    obtain ⟨J, C, hC⟩ := fourier_schwartz_seminorm_bound (n := n) l 0
    exact ⟨(C : ℝ) * ∑ j ∈ J, M j, mul_nonneg C.2 (Finset.sum_nonneg fun j _ => hM j), fun p hp =>
      (hC (S p)).trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ => hMb j p hp) C.2)⟩
  obtain ⟨C₀, hC₀, hb₀⟩ := hf 0
  obtain ⟨C₁, hC₁, hb₁⟩ := hf r
  let d : ℝ := ((2 * Real.pi : ℝ) ^ n)⁻¹
  let C : ℝ := d * (2 ^ r * (C₀ + C₁))
  let g (ξ : Coordinates n) := C * (1 + ‖sourceFrequency ξ‖) ^ (-(r : ℝ))
  have hπ : ((2 * Real.pi : ℝ)⁻¹) ≠ 0 := by positivity
  have hi : Integrable g := by
    have hi := (volume : Measure (Euclidean n)).integrable_pow_neg_integrablePower
    exact ((PiLp.volume_preserving_toLp (Fin n)).integrable_comp_of_integrable
      (hi.comp_smul hπ)).const_mul C
  refine ⟨g, hi, fun ξ => by dsimp [g, C, d]; positivity, fun p hp ξ => ?_⟩
  let f : 𝓢(Euclidean n, ℂ) := 𝓕 (S p)
  let z := sourceFrequency ξ
  have h₀ : ‖f z‖ ≤ C₀ := (SchwartzMap.norm_le_seminorm ℝ f z).trans (hb₀ p hp)
  have h₁ : ‖z‖ ^ r * ‖f z‖ ≤ C₁ := by
    simpa only [norm_iteratedFDeriv_zero] using
      (SchwartzMap.le_seminorm ℝ r 0 f z).trans (hb₁ p hp)
  have hd := pow_mul_le_of_le_of_pow_mul_le (k := 0) (l := r) (norm_nonneg z)
    (norm_nonneg (f z)) h₀ (by simpa only [zero_add] using h₁)
  rw [fourierWeight_eq_normalized_fourier (S := S p) (fun _ => rfl), norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ d by dsimp [d]; positivity)]
  simpa only [g, C, z, pow_zero, one_mul, mul_assoc] using
    mul_le_mul_of_nonneg_left hd (show 0 ≤ d by dsimp [d]; positivity)

private theorem fourierWeight_hasDerivAt {A B : ℝ → Coordinates n → ℝ}
    {K : Set (Coordinates n)} (hK : IsCompact K)
    (hAz : ∀ p z, z ∉ K → A p z = 0) (hBz : ∀ p z, z ∉ K → B p z = 0)
    (hAc : ∀ a, Continuous (A a)) (hBc : Continuous (Function.uncurry B))
    (hd : ∀ a z, HasDerivAt (fun p => A p z) (B a z) a) (a : ℝ) (ξ : Coordinates n) :
    HasDerivAt (fun p => fourierWeight (A p) ξ) (fourierWeight (B a) ξ) a := by
  let C (z : Coordinates n) := cis (-(∑ i, ξ i * z i))
  have hC : Continuous C := by unfold C cis; fun_prop
  have hn (z : Coordinates n) : ‖C z‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  let f (p : ℝ) (z : Coordinates n) := (A p z : ℂ) * C z
  let g (p : ℝ) (z : Coordinates n) := (B p z : ℂ) * C z
  have hf (p : ℝ) : Continuous (f p) := (Complex.continuous_ofReal.comp (hAc p)).mul hC
  have hg (p : ℝ) : Continuous (g p) :=
    (Complex.continuous_ofReal.comp (hBc.comp (continuous_const.prodMk continuous_id))).mul hC
  have hfi : Integrable (f a) :=
    (hf a).integrable_of_hasCompactSupport (HasCompactSupport.intro hK fun z hz => by
      simp [f, hAz a z hz])
  let I := Icc (a - 1) (a + 1)
  have hI : I ∈ 𝓝 a := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := a - 1) (b := a + 1)).prod hK).bddAbove_image
    hBc.norm.continuousOn
  let bound := K.indicator (fun _ : Coordinates n => max M 0)
  have hbi : Integrable bound := by
    change Integrable (K.indicator (fun _ : Coordinates n => max M 0))
    rw [integrable_indicator_iff hK.measurableSet]
    exact integrableOn_const hK.measure_ne_top
  have hbound : ∀ᵐ z ∂volume, ∀ p ∈ I, ‖g p z‖ ≤ bound z := Eventually.of_forall (fun z p hp => by
    change ‖(B p z : ℂ) * C z‖ ≤ bound z
    rw [norm_mul, hn, mul_one, Complex.norm_real]
    by_cases hz : z ∈ K
    · simp only [bound, indicator_of_mem hz]
      exact (hM ⟨(p, z), ⟨hp, hz⟩, rfl⟩).trans (le_max_left _ _)
    · simp [hBz p z hz, bound, hz])
  have hdiff : ∀ᵐ z ∂volume, ∀ p ∈ I, HasDerivAt (fun s => f s z) (g p z) p :=
    Eventually.of_forall (fun z p _ => by
      have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p (hd p z)
      simpa only [f, g, smul_eq_mul, mul_comm, Pi.smul_def, Function.comp_apply, Complex.ofRealCLM_apply] using h.const_smul (C z))
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hI
    (Eventually.of_forall fun p => (hf p).aestronglyMeasurable) hfi (hg a).aestronglyMeasurable
    hbound hbi hdiff).2.const_smul ((↑(2 * Real.pi) : ℂ) ^ n)⁻¹
  simpa only [Pi.smul_def, smul_eq_mul, ← div_eq_inv_mul, f, g, C, fourierWeight] using h

private theorem norm_diff_le_derivative_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F F' : ℝ → E} {a b M : ℝ} (hd : ∀ t ∈ uIcc a b, HasDerivAt F (F' t) t)
    (hM : ∀ t ∈ uIcc a b, ‖F' t‖ ≤ M) :
    ‖F b - F a‖ ≤ M * |b - a| := by
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hd t ht).hasDerivWithinAt) hM (convex_uIcc (𝕜 := ℝ) a b)
    left_mem_uIcc right_mem_uIcc

private abbrev SymbolFamily (n : ℕ) := (ℝ × ℝ) → Coordinates n → ℝ

private def symbolDirection (A : SymbolFamily n) (e : ℝ × ℝ) : SymbolFamily n :=
  fun p z => fderiv ℝ (Function.uncurry A) (p, z) (e, 0)

private theorem symbolDirection_smooth {A : SymbolFamily n}
    (hA : ContDiff ℝ ∞ (Function.uncurry A)) (e : ℝ × ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (symbolDirection A e)) :=
  (hA.contDiff_fderiv_apply (m := ∞) (by simp)).comp (contDiff_id.prodMk contDiff_const)

private theorem symbolDirection_zero {A : SymbolFamily n} {K : Set (Coordinates n)}
    (hK : IsCompact K) (hz : ∀ p z, z ∉ K → A p z = 0) (e : ℝ × ℝ) :
    ∀ p z, z ∉ K → symbolDirection A e p z = 0 := by
  intro p z h
  have hs : tsupport (Function.uncurry A) ⊆ Prod.snd ⁻¹' K :=
    closure_minimal (fun q hq => by
      by_contra hK'; exact hq (hz q.1 q.2 hK')) (hK.isClosed.preimage continuous_snd)
  have hf : fderiv ℝ (Function.uncurry A) (p, z) = 0 := by
    by_contra hh
    exact h (hs (tsupport_fderiv_subset ℝ (subset_closure hh)))
  simp [symbolDirection, hf]

private theorem symbolDirection_apply_real {A : SymbolFamily n}
    (hA : ContDiff ℝ ∞ (Function.uncurry A)) (p e : ℝ × ℝ)
    (z : Coordinates n) (a : ℝ) :
    HasDerivAt (fun s => A (p + s • e) z) (symbolDirection A e (p + a • e) z) a := by
  have h := (hA.differentiable (by simp) (p + a • e, z)).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => (p + s • e, z)) (e, 0) a := by
    simpa only [zero_add, one_smul, Pi.add_apply, id_eq] using
      ((hasDerivAt_const a p).add ((hasDerivAt_id a).smul_const e)).prodMk (hasDerivAt_const a z)
  exact h.comp_hasDerivAt a hl

private theorem fourier_direction {A : SymbolFamily n} (hA : ContDiff ℝ ∞ (Function.uncurry A))
    {K : Set (Coordinates n)} (hK : IsCompact K) (hz : ∀ p z, z ∉ K → A p z = 0)
    (p e : ℝ × ℝ) (a : ℝ) (ξ : Coordinates n) :
    HasDerivAt (fun s => fourierWeight (A (p + s • e)) ξ)
      (fourierWeight (symbolDirection A e (p + a • e)) ξ) a := by
  refine fourierWeight_hasDerivAt
    (A := fun s => A (p + s • e)) (B := fun s => symbolDirection A e (p + s • e))
    hK (fun _ => hz _) (fun _ => symbolDirection_zero hK hz e _)
    (fun s => (hA.comp (contDiff_const.prodMk contDiff_id) :
      ContDiff ℝ ∞ (A (p + s • e))).continuous) ?_
    (fun s z => symbolDirection_apply_real hA p e z s) a ξ
  have hh : Continuous (fun q : ℝ × Coordinates n => (p + q.1 • e, q.2)) := by fun_prop
  exact (symbolDirection_smooth hA e).continuous.comp hh

private theorem fourier_sourceDeriv {A : SymbolFamily n}
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    {K : Set (Coordinates n)} (hK : IsCompact K) (hz : ∀ p z, z ∉ K → A p z = 0)
    (a t : ℝ) (ξ : Coordinates n) :
    HasDerivAt (fun s => fourierWeight (A (s, t)) ξ)
      (fourierWeight (symbolDirection A (1, 0) (a, t)) ξ) a := by
  simpa only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, zero_add, add_zero]
    using fourier_direction hA hK hz (0, t) (1, 0) a ξ

private theorem fourier_timeDeriv {A : SymbolFamily n}
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    {K : Set (Coordinates n)} (hK : IsCompact K) (hz : ∀ p z, z ∉ K → A p z = 0)
    (a t : ℝ) (ξ : Coordinates n) :
    HasDerivAt (fun s => fourierWeight (A (a, s)) ξ)
      (fourierWeight (symbolDirection A (0, 1) (a, t)) ξ) t := by
  simpa only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, zero_add, add_zero]
    using fourier_direction hA hK hz (a, 0) (0, 1) t ξ

variable {c : Constants} {x : Realized c}

/-- The physical Gaussian-Weyl quantization contracts the Fourier L¹ difference on real symbols. -/
theorem positiveQuant_scaled_sub_bound (w : Field x) {b : ℕ → Amp} {L : ℝ}
    {A B : Coordinates n → ℝ} {Q T : Op x.H}
    (hQ : PositiveQuant w b L A Q) (hT : PositiveQuant w b L B T) (r : ℝ) :
    ‖r • Q - T‖ ≤ ∫ ξ, ‖r • fourierWeight A ξ - fourierWeight B ξ‖ := by
  let F (ξ : Coordinates n) := r • fourierWeight A ξ - fourierWeight B ξ
  let G (ξ : Coordinates n) := Real.exp (-normAmp (rankTest c b ξ) ^ 2 / (2 * L ^ 2))
  have hF : Integrable F :=
    ((fourierWeight_integrable hQ.1 hQ.2.1).smul r).sub (fourierWeight_integrable hT.1 hT.2.1)
  have hM : 0 ≤ ∫ ξ, ‖F ξ‖ := integral_nonneg fun _ => norm_nonneg _
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro v
  let K (G' : Coordinates n → ℂ) (ξ : Coordinates n) :=
    (G' ξ * (G ξ : ℂ)) • w.W (responseProbe L (rankTest c b ξ)) v
  obtain ⟨hQA, hQv⟩ := hQ.2.2.2 v
  obtain ⟨hTB, hTv⟩ := hT.2.2.2 v
  change Integrable (K (fourierWeight A)) at hQA
  change Integrable (K (fourierWeight B)) at hTB
  change Q v = ∫ ξ, K (fourierWeight A) ξ at hQv
  change T v = ∫ ξ, K (fourierWeight B) ξ at hTv
  have hf (ξ : Coordinates n) :
      r • K (fourierWeight A) ξ - K (fourierWeight B) ξ = K F ξ := by
    dsimp only [K, F]
    simp only [← Complex.coe_smul, smul_smul, ← sub_smul, smul_eq_mul]
    congr 1
    ring
  have hEq : (r • Q - T) v = ∫ ξ, K F ξ := by
    have hi : Integrable (fun ξ => r • K (fourierWeight A) ξ) := hQA.smul r
    rw [sub_apply, smul_apply, hQv, hTv, ← integral_smul, ← integral_sub hi hTB]
    exact integral_congr_ae (Eventually.of_forall hf)
  rw [hEq, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hF.norm.mul_const ‖v‖) (Eventually.of_forall fun ξ => ?_)
  rw [show K F ξ = (F ξ * (G ξ : ℂ)) • w.W (responseProbe L (rankTest c b ξ)) v from rfl,
    norm_smul, LinearIsometryEquiv.norm_map, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) (by positivity))


private theorem zero_fourierWeight (ξ : Coordinates n) :
    fourierWeight (fun _ : Coordinates n => 0) ξ = 0 := by
  simp [fourierWeight]

private theorem continuous_quantized_time {A : SymbolFamily n}
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    {K : Set (Coordinates n)} (hK : IsCompact K) (hAz : ∀ p z, z ∉ K → A p z = 0)
    (w : Field x) (b : ℕ → Amp) (L : ℝ) {Q : ℝ → ℝ → Op x.H}
    (hQ : ∀ a t, PositiveQuant w b L (A (a, t)) (Q a t)) (a : ℝ) :
    Continuous (Q a) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let B := symbolDirection A (0, 1)
  let T := ({a} : Set ℝ) ×ˢ Icc (t - 1) (t + 1)
  have hT : IsCompact T := isCompact_singleton.prod isCompact_Icc
  obtain ⟨g, hgi, hg₀, hg⟩ := fourierWeight_uniform_majorant (symbolDirection_smooth hA (0, 1))
    hK (symbolDirection_zero hK hAz (0, 1)) hT
  have hBound (u : ℝ) (hu : u ∈ Icc (t - 1) (t + 1)) :
      ‖Q a u - Q a t‖ ≤ |u - t| * ∫ ξ, g ξ := by
    have ht : t ∈ Icc (t - 1) (t + 1) := ⟨by linarith, by linarith⟩
    have hpoint (ξ : Coordinates n) : ‖fourierWeight (A (a, u)) ξ -
        fourierWeight (A (a, t)) ξ‖ ≤ |u - t| * g ξ := by
      rw [mul_comm]
      exact norm_diff_le_derivative_bound
        (fun s _ => fourier_timeDeriv hA hK hAz a s ξ)
        (fun s hs => hg (a, s) ⟨mem_singleton a, uIcc_subset_Icc ht hu hs⟩ ξ)
    calc
      _ ≤ ∫ ξ, ‖fourierWeight (A (a, u)) ξ - fourierWeight (A (a, t)) ξ‖ := by
        simpa only [one_smul] using positiveQuant_scaled_sub_bound w (hQ a u) (hQ a t) 1
      _ ≤ ∫ ξ, |u - t| * g ξ := by
        apply integral_mono _ (hgi.const_mul _) hpoint
        exact ((fourierWeight_integrable (hQ a u).1 (hQ a u).2.1).sub
          (fourierWeight_integrable (hQ a t).1 (hQ a t).2.1)).norm
      _ = _ := integral_const_mul _ _
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun u => |u - t| * ∫ ξ, g ξ) (𝓝 t) (𝓝 0) := by
    have hc : Continuous (fun u : ℝ => |u - t| * ∫ ξ, g ξ) := by fun_prop
    simpa only [sub_self, abs_zero, zero_mul] using (hc.continuousAt (x := t)).tendsto
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [Icc_mem_nhds (show t - 1 < t by linarith) (show t < t + 1 by linarith)] with u hu
  exact (dist_eq_norm _ _).trans_le (hBound u hu)

private theorem scaled_fourier_error {A : SymbolFamily n}
    (hA : ContDiff ℝ ∞ (Function.uncurry A)) {K : Set (Coordinates n)}
    (hK : IsCompact K) (hAz : ∀ p z, z ∉ K → A p z = 0) (hA0 : ∀ t z, A (0, t) z = 0)
    (t : ℝ) :
    ∃ g : Coordinates n → ℝ, Integrable g ∧
      ∀ a : ℝ, a ≠ 0 → |a| ≤ 1 → ∀ s ∈ uIcc 0 t, ∀ ξ,
        ‖a⁻¹ • fourierWeight (A (a, s)) ξ -
          fourierWeight (symbolDirection A (1, 0) (0, s)) ξ‖ ≤ |a| * g ξ := by
  let B := symbolDirection A (1, 0)
  let C := symbolDirection B (1, 0)
  have hB := symbolDirection_smooth hA (1, 0)
  have hBz := symbolDirection_zero hK hAz (1, 0)
  let T := Icc (-1 : ℝ) 1 ×ˢ uIcc 0 t
  have hT : IsCompact T := isCompact_Icc.prod isCompact_uIcc
  obtain ⟨g, hgi, hg₀, hg⟩ := fourierWeight_uniform_majorant
    (symbolDirection_smooth hB (1, 0)) hK
    (symbolDirection_zero hK hBz (1, 0)) hT
  refine ⟨g, hgi, fun a ha ha₁ s hs ξ => ?_⟩
  have hseg : uIcc 0 a ⊆ Icc (-1 : ℝ) 1 :=
    uIcc_subset_Icc ⟨by norm_num, zero_le_one⟩ (abs_le.mp ha₁)
  let fA (v : ℝ) := fourierWeight (A (v, s)) ξ
  let fB (v : ℝ) := fourierWeight (B (v, s)) ξ
  let fC (v : ℝ) := fourierWeight (C (v, s)) ξ
  have hfirst (v : ℝ) (hv : v ∈ uIcc 0 a) : ‖fB v - fB 0‖ ≤ g ξ * |a| := by
    have h₁ := norm_diff_le_derivative_bound
      (F := fB) (F' := fC) (a := 0) (b := v)
      (fun u _ => fourier_sourceDeriv hB hK hBz u s ξ)
      (fun u hu => hg (u, s) ⟨hseg (uIcc_subset_uIcc_left hv hu), hs⟩ ξ)
    rw [sub_zero] at h₁
    refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (hg₀ ξ))
    rcases le_total 0 a with hle | hge
    · rw [uIcc_of_le hle] at hv
      simpa only [abs_of_nonneg hv.1, abs_of_nonneg hle] using hv.2
    · rw [uIcc_of_ge hge] at hv
      rw [abs_of_nonpos hv.2, abs_of_nonpos hge]
      exact neg_le_neg hv.1
  have hzero : fA 0 = 0 := by
    have he : A (0, s) = fun _ => 0 := funext (hA0 s)
    change fourierWeight (A (0, s)) ξ = 0
    rw [he, zero_fourierWeight]
  have hsecond :
      ‖fA a - a • fB 0‖ ≤ (g ξ * |a|) * |a| := by
    have hd (v : ℝ) : HasDerivAt (fun u => fA u - u • fB 0) (fB v - fB 0) v := by
      have hh := (fourier_sourceDeriv hA hK hAz v s ξ).sub
        ((hasDerivAt_id v).smul_const (fB 0))
      simpa only [Pi.sub_def, id_eq, one_smul] using hh
    simpa only [hzero, zero_smul, sub_zero] using norm_diff_le_derivative_bound
      (fun v _ => hd v) hfirst
  change ‖a⁻¹ • fA a - fB 0‖ ≤ |a| * g ξ
  have heq : a⁻¹ • fA a - fB 0 = a⁻¹ • (fA a - a • fB 0) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ ha, one_smul]
  rw [heq, norm_smul, Real.norm_eq_abs, abs_inv]
  refine (mul_le_mul_of_nonneg_left hsecond (by positivity)).trans_eq ?_
  field_simp [abs_ne_zero.mpr ha]

private theorem symbolDirection_source_deriv (A : ℝ → ℝ → Coordinates n → ℝ)
    (hA : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × Coordinates n => A p.1.1 p.1.2 p.2))
    (t : ℝ) (z : Coordinates n) :
    symbolDirection (fun p : ℝ × ℝ => A p.1 p.2) (1, 0) (0, t) z =
      deriv (fun a => A a t z) 0 := by
  let F (p : ℝ × ℝ) := A p.1 p.2
  let F₁ := symbolDirection F (1, 0)
  have hF : ContDiff ℝ ∞ (Function.uncurry F) := hA
  have h := symbolDirection_apply_real hF (0, t) (1, 0) z 0
  have h' : HasDerivAt (fun a => A a t z) (F₁ (0, t) z) 0 := by
    simpa only [F, F₁, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, zero_add,
      add_zero] using h
  exact h'.deriv.symm

/-- The exact differentiated source symbol has a common Fourier L¹ majorant
on each compact set of times. -/
theorem sourceDerivative_fourier_majorant (A : ℝ → ℝ → Coordinates n → ℝ)
    (hA : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × Coordinates n => A p.1.1 p.1.2 p.2))
    {K : Set (Coordinates n)} (hK : IsCompact K)
    (hAz : ∀ a t z, z ∉ K → A a t z = 0) {T : Set ℝ} (hT : IsCompact T) :
    ∃ g : Coordinates n → ℝ, Integrable g ∧ (∀ ξ, 0 ≤ g ξ) ∧
      ∀ t ∈ T, ∀ ξ, ‖fourierWeight (fun z => deriv (fun a => A a t z) 0) ξ‖ ≤ g ξ := by
  let F (p : ℝ × ℝ) := A p.1 p.2
  let F₁ := symbolDirection F (1, 0)
  have hF : ContDiff ℝ ∞ (Function.uncurry F) := hA
  have hF₁ := symbolDirection_smooth hF (1, 0)
  have hF₁z := symbolDirection_zero hK (A := F) (fun p => hAz p.1 p.2) (1, 0)
  obtain ⟨g, hgi, hg₀, hg⟩ :=
    fourierWeight_uniform_majorant hF₁ hK hF₁z (isCompact_singleton.prod hT :
      IsCompact ({(0 : ℝ)} ×ˢ T))
  refine ⟨g, hgi, hg₀, fun t ht ξ => ?_⟩
  rw [← funext (symbolDirection_source_deriv A hA t)]
  exact hg (0, t) ⟨rfl, ht⟩ ξ

/-- Common compact spatial support and joint smoothness suffice for norm-continuous
quantizations and for the source-parameter derivative, uniformly on compact signed time
intervals. The derivative operator is the exact quantization of the first symbol
derivative. -/
theorem positiveQuant_source_family (w : Field x) {b : ℕ → Amp} (hb : XBasis b)
    {L : ℝ} (hL : 0 < L) (A : ℝ → ℝ → Coordinates n → ℝ)
    (hA : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × Coordinates n => A p.1.1 p.1.2 p.2))
    {K : Set (Coordinates n)} (hK : IsCompact K)
    (hAz : ∀ a t z, z ∉ K → A a t z = 0) (hA0 : ∀ t z, A 0 t z = 0) :
    ∃ (Q : ℝ → ℝ → Op x.H) (D : ℝ → Op x.H),
      (∀ a t, PositiveQuant w b L (A a t) (Q a t)) ∧
      (∀ t, PositiveQuant w b L (fun z => deriv (fun a => A a t z) 0) (D t)) ∧
      (∀ a, Continuous (Q a)) ∧ Continuous D ∧ (∀ t, Q 0 t = 0) ∧
      ∀ t ε : ℝ, 0 < ε → ∀ᶠ a in 𝓝[≠] (0 : ℝ),
        ∀ s ∈ uIcc 0 t, ‖a⁻¹ • Q a s - D s‖ ≤ ε := by
  let F (p : ℝ × ℝ) := A p.1 p.2
  let F₁ := symbolDirection F (1, 0)
  have hF : ContDiff ℝ ∞ (Function.uncurry F) := hA
  have hFz (p : ℝ × ℝ) (z : Coordinates n) : z ∉ K → F p z = 0 := hAz p.1 p.2 z
  have hF₁ := symbolDirection_smooth hF (1, 0)
  have hF₁z := symbolDirection_zero hK hFz (1, 0)
  have exists_family {S : SymbolFamily n} (hS : ContDiff ℝ ∞ (Function.uncurry S))
      (hSz : ∀ p z, z ∉ K → S p z = 0) (a t : ℝ) :
      ∃ Q : Op x.H, PositiveQuant w b L (S (a, t)) Q ∧
        ‖Q‖ ≤ ∫ ξ, ‖fourierWeight (S (a, t)) ξ‖ :=
    positiveQuant_exists w hb hL (HasCompactSupport.intro hK (hSz (a, t)))
      (fun k => (hS.comp (contDiff_const.prodMk contDiff_id) :
        ContDiff ℝ ∞ (S (a, t))).of_le (by simp))
  choose Q hQ hQn using exists_family hF hFz
  choose T hT _ using exists_family hF₁ hF₁z
  refine ⟨Q, T 0, hQ, fun t => ?_,
    continuous_quantized_time hF hK hFz w b L hQ,
    continuous_quantized_time hF₁ hK hF₁z w b L hT 0, ?_, ?_⟩
  · rw [← funext (symbolDirection_source_deriv A hA t)]
    exact hT 0 t
  · intro t
    have hzero : F (0, t) = fun _ => 0 := funext (hA0 t)
    apply norm_le_zero_iff.mp
    simpa only [hzero, zero_fourierWeight, norm_zero, integral_zero] using hQn 0 t
  · intro t ε hε
    obtain ⟨g, hgi, hg⟩ := scaled_fourier_error hF hK hFz hA0 t
    have hnear : ∀ᶠ a : ℝ in 𝓝[≠] 0, |a| < 1 :=
      (continuous_abs.continuousAt.tendsto.eventually_lt_const
        (by norm_num : |(0 : ℝ)| < 1)).filter_mono nhdsWithin_le_nhds
    have hsmall : ∀ᶠ a : ℝ in 𝓝[≠] 0, |a| * (∫ ξ, g ξ) < ε := by
      have h : Continuous (fun a : ℝ => |a| * ∫ ξ, g ξ) := by fun_prop
      exact ((h.continuousAt (x := 0)).tendsto.eventually_lt_const
        (by simpa only [abs_zero, zero_mul] using hε)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hnear, hsmall, self_mem_nhdsWithin] with a ha ha' ha₀
    intro s hs
    have hint : Integrable (fun ξ => ‖a⁻¹ • fourierWeight (F (a, s)) ξ -
        fourierWeight (F₁ (0, s)) ξ‖) :=
      (((fourierWeight_integrable (hQ a s).1 (hQ a s).2.1).smul a⁻¹).sub
        (fourierWeight_integrable (hT 0 s).1 (hT 0 s).2.1)).norm
    calc
      _ ≤ ∫ ξ, ‖a⁻¹ • fourierWeight (F (a, s)) ξ - fourierWeight (F₁ (0, s)) ξ‖ :=
        positiveQuant_scaled_sub_bound w (hQ a s) (hT 0 s) a⁻¹
      _ ≤ ∫ ξ, |a| * g ξ := integral_mono hint (hgi.const_mul _) (hg a ha₀ ha.le s hs)
      _ ≤ ε := (integral_const_mul _ _).trans_le ha'.le

end QG.Scalar.Fields
