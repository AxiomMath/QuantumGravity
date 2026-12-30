import QG.Scalar.Geometry.Radial.Mesh.RadialReferenceInfrared
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Smooth representatives off the origin for the selected radial scalar data. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate FourierTransform InnerProductSpace SchwartzMap Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Boson QG.Canonical.BH
open QG.Canonical.BH.FractionSymbol QG.Canonical.BH.RegularFlow
open QG.ScalarModel.BH (units decay)

open private angularRep angularUnit angularUnit_pos angularFactor inverseReal_eq_angularInv
  from QG.Scalar.Geometry.Dirichlet.Plancherel
open private real_inverse_symmetry from QG.Scalar.Geometry.Radial.Mesh.RadialReferenceInfrared

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

private abbrev hermitianSpectrum (f : Space3 → ℂ) : Prop := ∀ k, conj (f (-k)) = f k

private theorem real_inverse_fourier_formula {f : Space3 → ℂ} (hf : hermitianSpectrum f) (x : Space3) :
    𝓕⁻ f x = angularFactor⁻¹ • (inverseReal f (angularUnit • x) : ℂ) := by
  have hFactor : 0 < angularFactor := Real.rpow_pos_of_pos angularUnit_pos _
  have hReal : ((𝓕⁻ f x).re : ℂ) = 𝓕⁻ f x := by
    have hi := congrArg Complex.im (real_inverse_symmetry hf x)
    rw [Complex.conj_im] at hi
    apply Complex.ext <;> simp [show (𝓕⁻ f x).im = 0 by linarith]
  rw [inverseReal_eq_angularInv, angularRep, inv_smul_smul₀ angularUnit_pos.ne',
    Complex.smul_re, smul_eq_mul, Complex.ofReal_mul, hReal, ← Complex.real_smul,
    smul_smul, inv_mul_cancel₀ hFactor.ne', one_smul]

private theorem forward_pair {f : Space3 → ℂ} (hf : Integrable f) (φ : 𝓢(Space3, ℂ)) :
    (∫ x, φ x * 𝓕 f x) = ∫ k, 𝓕 φ k * f k := by
  have hc : Continuous (fun z : Space3 × Space3 => (innerₗ Space3) z.1 z.2) := by
    change Continuous (fun z : Space3 × Space3 => ⟪z.1, z.2⟫_ℝ)
    fun_prop
  have hflip : (innerₗ Space3).flip = innerₗ Space3 := by
    ext x y
    exact real_inner_comm x y
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (μ := volume) (ν := volume) Real.continuous_fourierChar hc hf φ.integrable
  rw [hflip] at h
  change (∫ x, (𝓕 f) x • φ x) = ∫ k, f k • 𝓕 (⇑φ) k at h
  simpa only [smul_eq_mul, mul_comm, SchwartzMap.fourier_coe] using h

private theorem inverseReal_spectrum_ae {f : Space3 → ℂ} (hf : Integrable f)
    (hp : hermitianSpectrum f) (hphys : Integrable (inverseReal f)) : (𝓕 (𝓕⁻ f)) =ᵐ[volume] f := by
  have hG : Integrable (𝓕⁻ f) := by
    have h := ((Complex.ofRealCLM.integrable_comp hphys).comp_smul angularUnit_pos.ne').smul
      angularFactor⁻¹
    exact h.congr (.of_forall fun x => (real_inverse_fourier_formula hp x).symm)
  have hC : Continuous (𝓕 (𝓕⁻ f)) := by
    rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr hG)]
    exact BoundedContinuousFunction.continuous _
  apply ae_eq_of_integral_contDiff_smul_eq hC.locallyIntegrable hf.locallyIntegrable
  intro φ hφ hφc
  let Φ := (hφc.comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hφ)
  change (∫ x, Φ x * 𝓕 (𝓕⁻ f) x) = ∫ x, Φ x * f x
  rw [forward_pair hG Φ, QG.Geometry.integral_fourierInv_pair hf (𝓕 Φ),
    FourierTransform.fourierInv_fourier_eq]

private theorem integrable_inverseReal_inj {f g : Space3 → ℂ} (hf : Integrable f) (hg : Integrable g)
    (hp : hermitianSpectrum f) (hq : hermitianSpectrum g) (h : inverseReal f = inverseReal g) :
    f =ᵐ[volume] g := by
  have hh : 𝓕⁻ f = 𝓕⁻ g := funext fun x => by
    rw [real_inverse_fourier_formula hp, real_inverse_fourier_formula hq, h]
  apply ae_eq_of_integral_contDiff_smul_eq hf.locallyIntegrable hg.locallyIntegrable
  intro φ hφ hφc
  let Φ := (hφc.comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hφ)
  change (∫ x, Φ x * f x) = ∫ x, Φ x * g x
  have h1 := QG.Geometry.integral_fourierInv_pair hf (𝓕 Φ)
  have h2 := QG.Geometry.integral_fourierInv_pair hg (𝓕 Φ)
  rw [hh, FourierTransform.fourierInv_fourier_eq] at h1
  rw [FourierTransform.fourierInv_fourier_eq] at h2
  exact h1.symm.trans h2

private theorem spectrum_isometry_ae {f : Space3 → ℂ} (hf : Integrable f)
    (hp : hermitianSpectrum f) (U : Space3 ≃ₗᵢ[ℝ] Space3)
    (h : ∀ x, inverseReal f (U x) = inverseReal f x) : f ∘ U =ᵐ[volume] f := by
  have hI := (U.measurePreserving.integrable_comp_emb U.toHomeomorph.measurableEmbedding).2 hf
  have hHerm : hermitianSpectrum (f ∘ U) := fun k => by simp only [Function.comp_apply, map_neg, hp]
  apply integrable_inverseReal_inj hI hf hHerm hp
  funext x
  rw [← h x]
  unfold inverseReal
  congr 1
  apply congrArg Complex.re
  calc
    (∫ k, cis ⟪k, x⟫_ℝ * f (U k)) = ∫ k, cis ⟪U k, U x⟫_ℝ * f (U k) := by
      simp only [U.inner_map_map]
    _ = ∫ k, cis ⟪k, U x⟫_ℝ * f k :=
      U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding
        (fun k : Space3 => cis ⟪k, U x⟫_ℝ * f k)

private def frequencyDerivative (N : ℕ) (i : Axis) (k : Space3) : ℂ :=
  ((k i : ℂ) * Complex.I) ^ N

private theorem frequencyDerivative_smooth (N : ℕ) (i : Axis) (m : ℕ) :
    ContDiff ℝ m (frequencyDerivative N i) :=
  ((Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj i).contDiff).mul contDiff_const).pow N

private theorem frequencyDerivative_mate (N : ℕ) (i : Axis) (k : Space3) :
    conj (frequencyDerivative N i (-k)) = frequencyDerivative N i k := by
  simp [frequencyDerivative, PiLp.neg_apply, map_mul, neg_mul]

private theorem spatialWeight_replicate (N : ℕ) (i : Axis) (w : Space3 → ℂ) (k : Space3) :
    spatialWeight (List.replicate N i) w k = frequencyDerivative N i k * w k := by
  induction N with
  | zero => simp [spatialWeight, frequencyDerivative]
  | succ N ih =>
    rw [List.replicate_succ]
    change (k i : ℂ) * Complex.I * spatialWeight (List.replicate N i) w k = _
    rw [ih, ← mul_assoc]
    simp [frequencyDerivative, pow_succ']

private theorem spectrum_representative_of_derivatives {f : Space3 → ℂ}
    (h : ∀ (N : ℕ) (i : Axis), Integrable (fun k => frequencyDerivative N i k * f k) ∧
      hermitianSpectrum (fun k => frequencyDerivative N i k * f k) ∧
      ∀ p < N, Integrable (fun x => ‖x‖ ^ p *
        ‖inverseReal (fun k => frequencyDerivative N i k * f k) x‖)) :
    ∃ F : Space3 → ℂ, F =ᵐ[volume] f ∧
      ∀ k : Space3, k ≠ 0 → ∀ m : ℕ, ContDiffAt ℝ m F k := by
  let G (m : ℕ) (i : Axis) := 𝓕 (𝓕⁻ (fun k => frequencyDerivative (m + 1) i k * f k))
  have hG (m : ℕ) (i : Axis) : ContDiff ℝ m (G m i) ∧
      G m i =ᵐ[volume] (fun k => frequencyDerivative (m + 1) i k * f k) := by
    obtain ⟨hI, hHerm, hmom⟩ := h (m + 1) i
    have hPhys : Integrable (inverseReal (fun k => frequencyDerivative (m + 1) i k * f k)) := by
      refine (integrable_norm_iff ?_).mp (by simpa using hmom 0 (by omega))
      rw [show inverseReal (fun k => frequencyDerivative (m + 1) i k * f k) =
            fun x => (angularRep (𝓕⁻ (fun k => frequencyDerivative (m + 1) i k * f k)) x).re from
            funext (inverseReal_eq_angularInv _)]
      have hC : Continuous (𝓕⁻ (fun k => frequencyDerivative (m + 1) i k * f k)) := by
        rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.mpr hI)]
        exact BoundedContinuousFunction.continuous _
      exact (Complex.continuous_re.comp ((hC.comp (continuous_id.const_smul angularUnit⁻¹)).const_smul
        angularFactor)).aestronglyMeasurable
    refine ⟨Real.contDiff_fourier (fun p hp => ?_), inverseReal_spectrum_ae hI hHerm hPhys⟩
    have hm := hmom p (by exact_mod_cast Nat.lt_succ_of_le (by exact_mod_cast hp : p ≤ m))
    let U : Space3 → ℝ := fun x => ‖x‖ ^ p *
      ‖inverseReal (fun k => frequencyDerivative (m + 1) i k * f k) x‖
    have hU : Integrable (fun x => ((angularUnit⁻¹) ^ p * |angularFactor⁻¹|) * U (angularUnit • x)) :=
      (hm.comp_smul angularUnit_pos.ne').const_mul _
    apply hU.congr
    filter_upwards with x
    rw [real_inverse_fourier_formula hHerm, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    simp only [U, norm_smul, Real.norm_of_nonneg angularUnit_pos.le, mul_pow, ← mul_assoc]
    have he : angularUnit⁻¹ ^ p * angularUnit ^ p = 1 := by rw [← mul_pow, inv_mul_cancel₀ angularUnit_pos.ne', one_pow]
    calc
      _ = (angularUnit⁻¹ ^ p * angularUnit ^ p) * (‖x‖ ^ p *
          (|angularFactor⁻¹| * ‖inverseReal (fun k => frequencyDerivative (m + 1) i k * f k)
            (angularUnit • x)‖)) := by ring
      _ = _ := by rw [he, one_mul, mul_assoc]
  let M (m : ℕ) (k : Space3) := ∑ i : Axis, conj (frequencyDerivative (m + 1) i k) *
    frequencyDerivative (m + 1) i k
  let F (m : ℕ) (k : Space3) :=
    (∑ i : Axis, conj (frequencyDerivative (m + 1) i k) * G m i k) / M m k
  have hM (m : ℕ) (k : Space3) (hk : k ≠ 0) : M m k ≠ 0 := by
    obtain ⟨i, hi⟩ : ∃ i : Axis, k i ≠ 0 := by
      by_contra! h
      exact hk (by ext i; exact h i)
    have hc : frequencyDerivative (m + 1) i k ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hi) Complex.I_ne_zero)
    have hpos : 0 < ∑ j : Axis, Complex.normSq (frequencyDerivative (m + 1) j k) :=
      (Complex.normSq_pos.mpr hc).trans_le
        (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (frequencyDerivative (m + 1) j k))
          (Finset.mem_univ i))
    simpa only [M, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_sum, Complex.ofReal_ne_zero]
      using hpos.ne'
  have hF (m : ℕ) (k : Space3) (hk : k ≠ 0) : ContDiffAt ℝ m (F m) k := by
    have hconj (i : Axis) : ContDiff ℝ m (fun k => conj (frequencyDerivative (m + 1) i k)) :=
      Complex.conjCLE.contDiff.comp (frequencyDerivative_smooth _ i m)
    have hNum : ContDiff ℝ m (fun k => ∑ i : Axis, conj (frequencyDerivative (m + 1) i k) * G m i k) :=
      ContDiff.sum (fun i _ => (hconj i).mul (hG m i).1)
    have hDen : ContDiff ℝ m (M m) :=
      ContDiff.sum (fun i _ => (hconj i).mul (frequencyDerivative_smooth _ i m))
    exact hNum.contDiffAt.mul (hDen.contDiffAt.inv (hM m k hk))
  have hAE (m : ℕ) : F m =ᵐ[volume] f := by
    filter_upwards [ae_all_iff.mpr (fun i => (hG m i).2), ae_momentum_ne_zero] with k hk hzero
    have he : (∑ i : Axis, conj (frequencyDerivative (m + 1) i k) * G m i k) = M m k * f k := by
      simp only [hk, M, ← mul_assoc, Finset.sum_mul]
    exact (div_eq_iff (hM m k hzero)).2 (he.trans (mul_comm ..))
  refine ⟨F 0, hAE 0, fun k hk m => ?_⟩
  let U := ({0} : Set Space3)ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hEq : EqOn (F m) (F 0) U :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae ((hAE m).trans (hAE 0).symm)) hU
      (fun x hx => (hF m x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hF 0 x hx).continuousAt.continuousWithinAt)
  exact (hF m k hk).congr_of_eventuallyEq
    (Filter.mem_of_superset (hU.mem_nhds hk) (fun _ hx => (hEq hx).symm))

private theorem decay_moment_integrable {F : Space3 → ℝ} {B : ℝ} {p n : ℕ}
    (hF : AEStronglyMeasurable F volume) (hp : p + 4 ≤ n)
    (hB : ∀ x, |F x| * ScalarModel.bracket x ^ n ≤ B) :
    Integrable (fun x => ‖x‖ ^ p * ‖F x‖) := by
  let w (x : Space3) := (ScalarModel.bracket x ^ 4)⁻¹
  have hw : Integrable w := by
    have h := integrable_rpow_neg_one_add_norm_sq (E := Space3) (μ := volume) (r := 4)
      (by norm_num [Space3])
    refine h.congr (.of_forall fun x => ?_)
    simp only [show -(4 : ℝ) / 2 = -(2 : ℝ) by norm_num,
      Real.rpow_neg (by positivity : 0 ≤ 1 + ‖x‖ ^ 2), Real.rpow_two, w, ScalarModel.bracket]
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by positivity)]
  refine (hw.const_mul B).mono' ((measurable_norm.pow_const p).aestronglyMeasurable.mul hF.norm) ?_
  filter_upwards with x
  have hb : 1 ≤ bracket x := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hx : ‖x‖ ≤ bracket x := Real.le_sqrt_of_sq_le (by linarith)
  have h4 : 0 < bracket x ^ 4 := pow_pos (zero_lt_one.trans_le hb) _
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)),
    Real.norm_eq_abs, show B * w x = B / bracket x ^ 4 by rfl]
  apply (le_div_iff₀ h4).2
  calc
    _ ≤ (bracket x ^ p * |F x|) * bracket x ^ 4 := by gcongr
    _ = |F x| * bracket x ^ (p + 4) := by rw [pow_add]; ring
    _ ≤ |F x| * bracket x ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb hp) (abs_nonneg _)
    _ ≤ B := hB x

private def profileSpectrum (y : Amp) (v : Bool) (k : Space3) : ℂ :=
  if v then velocityFourierWeight k * (y k sc + (-1 : ℝ) • realMate y k sc)
  else positionFourierWeight k * (y k sc + (1 : ℝ) • realMate y k sc)

private def physicalProfile (y : Amp) (v : Bool) : Function3 :=
  if v then velocity y sc else position y sc

private theorem profileSpectrum_mate (y : Amp) (v : Bool) : hermitianSpectrum (profileSpectrum y v) := by
  intro k
  cases v
  · simp only [profileSpectrum, Bool.false_eq_true, ↓reduceIte, positionFourierWeight, realMate,
      neg_neg, one_smul, map_mul, map_add, map_inv₀, norm_neg, Complex.conj_ofReal, Complex.conj_conj]
    ring
  · simp only [profileSpectrum, ↓reduceIte, velocityFourierWeight, realMate, neg_neg, neg_one_smul,
      map_mul, map_add, map_div₀, map_neg, Complex.conj_ofReal, Complex.conj_I, Complex.conj_conj]
    ring

private theorem profileSpectrum_derivative {y : Amp} (hy : SmoothEnergy y) (v : Bool) (N : ℕ) (i : Axis) :
    let f := fun k => frequencyDerivative N i k * profileSpectrum y v k
    Integrable f ∧ inverseReal f = spatialDerivative (physicalProfile y v) (List.replicate N i) := by
  dsimp only
  have hm : (List.replicate N i).length + 2 ≤ N + 2 := by simp
  cases v
  · obtain ⟨h, he⟩ := positionDerivative_spectrum hm hy sc
    simp only [profileSpectrum, physicalProfile, Bool.false_eq_true, ↓reduceIte, ← mul_assoc,
      ← spatialWeight_replicate]
    exact ⟨spectrum_integrable (hy (N + 2)) h 1 sc, he.symm⟩
  · obtain ⟨h, he⟩ := velocityDerivative_spectrum hm hy sc
    simp only [profileSpectrum, physicalProfile, ↓reduceIte, ← mul_assoc, ← spatialWeight_replicate]
    exact ⟨spectrum_integrable (hy (N + 2)) h (-1) sc, he.symm⟩

private theorem radial_representative_of_spectrum {f F : Space3 → ℂ} (hf : Integrable f)
    (hp : hermitianSpectrum f) (hAE : F =ᵐ[volume] f)
    (hC : ∀ k : Space3, k ≠ 0 → ContinuousAt F k)
    (hr : ∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) x, inverseReal f (U x) = inverseReal f x)
    (k l : Space3) (hkl : ‖k‖ = ‖l‖) : F k = F l := by
  by_cases hk : k = 0
  · have hl : l = 0 := norm_eq_zero.mp (hkl.symm.trans (by simp [hk]))
    rw [hk, hl]
  let U : Space3 ≃ₗᵢ[ℝ] Space3 := (ℝ ∙ (k - l))ᗮ.reflection
  have hUkl : U k = l := Submodule.reflection_sub hkl
  have hComp : F ∘ U =ᵐ[volume] f ∘ U := U.measurePreserving.quasiMeasurePreserving.ae hAE
  have he : F ∘ U =ᵐ[volume] F := hComp.trans
    ((spectrum_isometry_ae hf hp U (hr U)).trans hAE.symm)
  let O := ({0} : Set Space3)ᶜ
  have heq : EqOn (F ∘ U) F O :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae he) isClosed_singleton.isOpen_compl
      (fun x hx => ((hC (U x) (fun hx' => hx (U.injective (hx'.trans U.map_zero.symm)))).comp
        U.continuous.continuousAt).continuousWithinAt)
      (fun x hx => (hC x hx).continuousWithinAt)
  exact (heq hk).symm.trans (congrArg F hUkl)

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem continuation_spectrum_representative (A : Continuation g J) (t : ℝ) (v : Bool) :
    ∃ F : Space3 → ℂ, F =ᵐ[volume] profileSpectrum (A.y t) v ∧
      (∀ k : Space3, k ≠ 0 → ∀ m : ℕ, ContDiffAt ℝ m F k) ∧
      ∀ k l : Space3, ‖k‖ = ‖l‖ → F k = F l := by
  let y := A.y t
  have hy : SmoothEnergy y := (A.lift t).2.1
  have hHerm := profileSpectrum_mate y v
  have hBaseInt : Integrable (profileSpectrum y v) := by
    simpa [frequencyDerivative] using (profileSpectrum_derivative hy v 0 0).1
  have hBaseInv : inverseReal (profileSpectrum y v) = physicalProfile y v := by
    simpa [frequencyDerivative, spatialDerivative] using (profileSpectrum_derivative hy v 0 0).2
  obtain ⟨F, hAE, hC⟩ := spectrum_representative_of_derivatives (f := profileSpectrum y v) (by
    intro N i
    let s (k : Space3) := frequencyDerivative N i k * profileSpectrum y v k
    obtain ⟨hi, hEq⟩ := profileSpectrum_derivative hy v N i
    refine ⟨hi, fun k => by simp only [map_mul, frequencyDerivative_mate, hHerm], fun p hp => ?_⟩
    obtain ⟨_, _, B, hB⟩ := A.stationary {t} isCompact_singleton N
    have hd := (hB t (by simp)).1
    let a := List.replicate N i
    have hC : Continuous (𝓕⁻ s) := by
      rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.mpr hi)]
      exact BoundedContinuousFunction.continuous _
    have hm : AEStronglyMeasurable (inverseReal s) volume := by
      rw [show inverseReal s = (fun x => (angularRep (𝓕⁻ s) x).re) from
        funext (inverseReal_eq_angularInv s)]
      exact (Complex.continuous_re.comp ((hC.comp (continuous_id.const_smul angularUnit⁻¹)).const_smul
        angularFactor)).aestronglyMeasurable
    cases v
    · apply decay_moment_integrable hm (n := 3 + N) (by omega)
      intro x
      rw [hEq]
      exact (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (by unfold ScalarModel.bracket; positivity))).trans
        (hd x a (List.length_replicate ..))
    · apply decay_moment_integrable hm (n := 4 + N) (by omega)
      intro x
      rw [hEq]
      exact (le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) (by unfold ScalarModel.bracket; positivity))).trans
        (hd x a (List.length_replicate ..)))
  refine ⟨F, hAE, hC, radial_representative_of_spectrum hBaseInt hHerm hAE
    (fun k hk => (hC k hk 0).continuousAt) (fun U x => ?_)⟩
  rw [hBaseInv]
  cases v
  · simp only [physicalProfile, Bool.false_eq_true, ↓reduceIte, y,
      fun z => ((A.lift t).2.2.2.1 z).2.1, U.norm_map]
  · simp only [physicalProfile, ↓reduceIte, y,
      fun z => ((A.lift t).2.2.2.1 z).2.2, U.norm_map]

/-- The actual selected native reference has a scalar representative that is
radial and smooth away from the origin. All comparisons with the input
representative are almost everywhere for frequency Lebesgue measure. -/
theorem continuation_scalar_fourier_representative (A : Continuation g J) (t : ℝ) :
    ∃ w : Amp, Amplitude w ∧ scalar w = w ∧ radialScalar w ∧
      (∀ k : Space3, k ≠ 0 → ∀ m : ℕ, ContDiffAt ℝ m (fun l => w l sc) k) ∧
      (fun k => w k sc) =ᵐ[volume] (fun k => toAmp units (A.y t) k sc) := by
  obtain ⟨F, hF, hFC, hFr⟩ := continuation_spectrum_representative A t false
  obtain ⟨G, hG, hGC, hGr⟩ := continuation_spectrum_representative A t true
  let f (k : Space3) := (Real.sqrt (units.hbar * ‖k‖))⁻¹ •
    ((((Real.sqrt 2 * ‖k‖ : ℝ) : ℂ) * F k + (Complex.I * (Real.sqrt 2 : ℂ)) * G k) / 2)
  have hAE : f =ᵐ[volume] (fun k => toAmp units (A.y t) k sc) := by
    filter_upwards [hF, hG, ae_momentum_ne_zero] with k hkF hkG hk
    have hden : ((Real.sqrt 2 * ‖k‖ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero (by positivity) (norm_ne_zero_iff.mpr hk))
    have hs : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    change _ = (Real.sqrt (units.hbar * ‖k‖))⁻¹ • (A.y t k sc)
    have he : (((Real.sqrt 2 * ‖k‖ : ℝ) : ℂ) * F k +
        (Complex.I * (Real.sqrt 2 : ℂ)) * G k) / 2 = A.y t k sc := by
      rw [hkF, hkG]
      simp only [profileSpectrum, Bool.false_eq_true, ↓reduceIte, positionFourierWeight,
        velocityFourierWeight, one_smul, neg_one_smul]
      rw [← mul_assoc, mul_inv_cancel₀ hden, one_mul, ← mul_assoc]
      have hi : Complex.I * (Real.sqrt 2 : ℂ) * (-Complex.I / (Real.sqrt 2 : ℂ)) = 1 := by
        calc
          _ = (-(Complex.I ^ 2)) * ((Real.sqrt 2 : ℂ) / (Real.sqrt 2 : ℂ)) := by ring
          _ = _ := by rw [Complex.I_sq, neg_neg, div_self hs, one_mul]
      rw [hi, one_mul]
      ring
    dsimp only [f]
    rw [he]
  let w : Amp := fun k => Sum.elim (fun _ => 0) (fun _ => f k)
  have hw : Amplitude w := by
    constructor
    · rintro (i | ⟨⟩)
      · exact MemLp.zero
      · exact ((continuation_scalar_reference_fourier A t).1.1 sc).ae_eq hAE.symm
    · exact .of_forall fun k => by simp [w, Screen, tt]
  refine ⟨w, hw, ?_, ?_, ?_, hAE⟩
  · funext k i
    cases i <;> rfl
  · intro k l h
    change f k = f l
    simp only [f, h, hFr k l h, hGr k l h]
  · intro k hk m
    have hn : ContDiffAt ℝ m (fun x : Space3 => ‖x‖) k := contDiffAt_norm ℝ hk
    have hq : ContDiffAt ℝ m (fun x : Space3 => units.hbar * ‖x‖) k := contDiffAt_const.mul hn
    have hp : 0 < units.hbar * ‖k‖ := mul_pos units.quantum (norm_pos_iff.mpr hk)
    have hs := (hq.sqrt (ne_of_gt hp)).inv (Real.sqrt_pos.mpr hp).ne'
    have hg : ContDiffAt ℝ m (fun x => ((Real.sqrt 2 * ‖x‖ : ℝ) : ℂ) * F x +
        (Complex.I * (Real.sqrt 2 : ℂ)) * G x) k :=
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp k (contDiffAt_const.mul hn)).mul (hFC k hk m)).add
        (contDiffAt_const.mul (hGC k hk m))
    exact hs.smul (hg.div_const 2)

end QG.Scalar.Geometry
