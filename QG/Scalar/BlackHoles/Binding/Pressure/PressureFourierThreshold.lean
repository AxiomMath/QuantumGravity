import QG.Scalar.BlackHoles.Binding.Pressure.PressureHardExterior
import QG.Scalar.Geometry.Dirichlet.Plancherel
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Volume V. The angular inverse Fourier read restricted by an interior mask gives the
positive compact one-particle compression. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate ComplexOrder ENNReal FourierTransform InnerProductSpace
open QG.ScalarModel QG.Recognition QG.Scalar.Geometry

namespace QG.Scalar.Binding.PressureFourierThreshold

open private angularScaleLp angularScaleLp_ae angularScaleLp_norm angularRep
  angularRep_qmp angularUnit angularUnit_pos angularFactor angularFactor_sq toLp_norm_sq
  from QG.Scalar.Geometry.Dirichlet.Plancherel

private def scaleComplex : FourierLp →L[ℂ] FourierLp :=
  { toFun := angularScaleLp
    map_add' := map_add angularScaleLp
    map_smul' := fun z f => by
      apply Lp.ext
      filter_upwards [angularScaleLp_ae (z • f), angularScaleLp_ae f,
        Lp.coeFn_smul z (angularScaleLp f), angularRep_qmp.ae (Lp.coeFn_smul z f)]
        with x hzf hf hz hscale
      change angularScaleLp (z • f) x = (z • angularScaleLp f : FourierLp) x
      rw [hzf, hz, Pi.smul_apply, hf]
      simpa only [angularRep, Pi.smul_apply, hscale] using
        smul_comm angularFactor z (f (angularUnit⁻¹ • x))
    cont := angularScaleLp.continuous }

/-- Inverse Fourier transform in the manuscript's angular convention. -/
def inverseAngular : FourierLp →L[ℂ] FourierLp :=
  scaleComplex.comp (Lp.fourierTransformₗᵢ Space3 ℂ).symm.toLinearIsometry.toContinuousLinearMap

theorem inverseAngular_norm (f : FourierLp) : ‖inverseAngular f‖ = ‖f‖ :=
  (angularScaleLp_norm _).trans ((Lp.fourierTransformₗᵢ Space3 ℂ).symm.norm_map f)

private def phase (p x : Space3) : ℂ := Complex.exp (↑⟪p, x⟫_ℝ * Complex.I)

private theorem phase_norm (p x : Space3) : ‖phase p x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem inverseAngular_ae (f : FourierLp) (hf : Integrable (⇑f)) :
    ⇑(inverseAngular f) =ᵐ[volume] fun x => angularFactor • ∫ p, phase p x * f p := by
  let h₂ := Lp.memLp f
  have hFourier := (QG.Geometry.fourierInv_ae_eq_Lp hf h₂).symm
  rw [Lp.toLp_coeFn] at hFourier
  filter_upwards [angularScaleLp_ae (𝓕⁻ f), angularRep_qmp.ae hFourier] with x hScale hF
  change angularScaleLp (𝓕⁻ f) x = _
  rw [hScale]
  change angularFactor • (𝓕⁻ f : FourierLp) (angularUnit⁻¹ • x) = _
  rw [hF, Real.fourierInv_eq']
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  change Complex.exp (↑(angularUnit * ⟪p, angularUnit⁻¹ • x⟫_ℝ) * Complex.I) * f p = _
  rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ angularUnit_pos.ne', one_mul]
  rfl

variable {H : Hilbert}

private def multiply {m : Space3 → ℂ} (hm : Measurable m) (h₁ : ∀ x, ‖m x‖ ≤ 1) :
    FourierLp →L[ℂ] FourierLp :=
  let h : MemLp m ∞ volume := memLp_top_of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall h₁)
  ((ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2) (h.toLp m)

private theorem multiply_ae {m : Space3 → ℂ} (hm : Measurable m) (h₁ : ∀ x, ‖m x‖ ≤ 1)
    (f : FourierLp) : ⇑(multiply hm h₁ f) =ᵐ[volume] fun x => m x * f x := by
  let h : MemLp m ∞ volume := memLp_top_of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall h₁)
  exact ((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (h.toLp m) f).trans
    (h.coeFn_toLp.mono fun x hx => by change h.toLp m x * f x = _; rw [hx])

private def bandComplement (s : Set Space3) (hs : MeasurableSet s) :
    FourierLp →L[ℂ] FourierLp :=
  multiply (measurable_const.indicator hs.compl) (m := sᶜ.indicator (fun _ => (1 : ℂ)))
    (fun p => by by_cases hp : p ∈ s <;> simp [hp])

/-- The scalar one-particle ambient space before the sharp cut. -/
def ambientSpace : Hilbert where
  E := FourierLp
  separable := by
    let : IsSeparable (volume : Measure Space3) := isSeparable_of_sigmaFinite volume
    let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
    let : SecondCountableTopology FourierLp := Lp.SecondCountableTopology
    infer_instance

/-- The closed scalar coefficient space of the sharp hard momentum band. -/
def bandSpace (s : Set Space3) (hs : MeasurableSet s) : Hilbert where
  E := (bandComplement s hs).ker
  complete := (bandComplement s hs).isClosed_ker.completeSpace_coe
  separable := by
    let : TopologicalSpace.SeparableSpace FourierLp := ambientSpace.separable
    exact Topology.IsEmbedding.subtypeVal.separableSpace

def bandInclusion (s : Set Space3) (hs : MeasurableSet s) :
    (bandSpace s hs).E →ₗᵢ[ℂ] FourierLp := (bandComplement s hs).ker.subtypeₗᵢ

theorem bandInclusion_support (s : Set Space3) (hs : MeasurableSet s) (v : (bandSpace s hs).E) :
    ∀ᵐ p ∂volume, p ∉ s → bandInclusion s hs v p = 0 := by
  let w := bandInclusion s hs v
  have h : bandComplement s hs w = 0 := v.property
  have hm := multiply_ae (measurable_const.indicator hs.compl)
    (m := sᶜ.indicator (fun _ => (1 : ℂ))) (fun p => by by_cases hp : p ∈ s <;> simp [hp]) w
  change ⇑(bandComplement s hs w) =ᵐ[volume] _ at hm
  rw [h] at hm
  filter_upwards [hm, Lp.coeFn_zero ℂ 2 (volume : Measure Space3)] with p hp hz hps
  simpa [w, hps, hz] using hp.symm

/-- The masked inverse Fourier read on any closed hard-band subspace, in
the full position-space Lebesgue measure. -/
def interiorRead (V : H.E →ₗᵢ[ℂ] FourierLp) {m : Space3 → ℂ}
    (hm : Measurable m) (h₁ : ∀ x, ‖m x‖ ≤ 1) : H.E →L[ℂ] FourierLp :=
  (multiply hm h₁).comp (inverseAngular.comp V.toContinuousLinearMap)

/-- The positive Gram of the masked inverse transform is the compression
of the transported squared interior multiplier. -/
theorem interiorRead_gram (V : H.E →ₗᵢ[ℂ] FourierLp) {m : Space3 → ℂ}
    (hm : Measurable m) (h₁ : ∀ x, ‖m x‖ ≤ 1)
    (hm₂ : Measurable (fun x => star (m x) * m x))
    (h₂ : ∀ x, ‖star (m x) * m x‖ ≤ 1) :
    let A := interiorRead V hm h₁
    A.adjoint.comp A = V.toContinuousLinearMap.adjoint.comp
      (inverseAngular.adjoint.comp ((multiply hm₂ h₂).comp (inverseAngular.comp V.toContinuousLinearMap))) := by
  dsimp only
  ext1 v
  apply ext_inner_left ℂ
  intro u
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, interiorRead]
  simp only [L2.inner_def]
  apply integral_congr_ae
  let f := inverseAngular (V u)
  let g := inverseAngular (V v)
  filter_upwards [multiply_ae hm h₁ f, multiply_ae hm h₁ g, multiply_ae hm₂ h₂ g]
    with x hf hg hsq
  change ⟪multiply hm h₁ f x, multiply hm h₁ g x⟫_ℂ = ⟪f x, multiply hm₂ h₂ g x⟫_ℂ
  rw [hf, hg, hsq, RCLike.inner_apply, RCLike.inner_apply, map_mul]
  change m x * g x * (star (m x) * star (f x)) = (star (m x) * m x * g x) * star (f x)
  ring

private def rowWave (s : Set Space3) (x : Space3) : Space3 → ℂ :=
  s.indicator fun p => star (phase p x)

private theorem rowWave_memLp {s : Set Space3} (hs : MeasurableSet s) (hμ : volume s < ∞)
    (x : Space3) : MemLp (rowWave s x) 2 volume := by
  have hMeas : Measurable (fun p => star (phase p x)) := by unfold phase; fun_prop
  refine (memLp_indicator_const 2 hs.nullMeasurableSet (1 : ℂ) (.inr hμ.ne)).congr_norm
    (hMeas.indicator hs).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  by_cases hp : p ∈ s <;> simp [rowWave, hp, phase_norm]

private def plane {s : Set Space3} (hs : MeasurableSet s) (hμ : volume s < ∞)
    (x : Space3) : FourierLp := (rowWave_memLp hs hμ x).toLp (rowWave s x)

private theorem plane_norm_sq {s : Set Space3} (hs : MeasurableSet s) (hμ : volume s < ∞)
    (x : Space3) : ‖plane hs hμ x‖ ^ 2 = (volume s).toReal := by
  rw [plane, toLp_norm_sq]
  calc
    _ = ∫ p, s.indicator (fun _ => (1 : ℝ)) p := by
      apply integral_congr_ae
      exact Eventually.of_forall fun p => by
        by_cases hp : p ∈ s <;> simp [rowWave, hp, phase_norm]
    _ = _ := by rw [integral_indicator_const _ hs]; simp [Measure.real]

private theorem integral_of_supported {s : Set Space3} (hs : MeasurableSet s) (hμ : volume s < ∞)
    (f : FourierLp) (hf : ∀ᵐ p ∂volume, p ∉ s → f p = 0) : Integrable (⇑f) := by
  have h := (memLp_indicator_const 2 hs.nullMeasurableSet (1 : ℂ) (.inr hμ.ne)).fun_mul
    (r := 1) (Lp.memLp f)
  apply (memLp_one_iff_integrable.mp h).congr
  filter_upwards [hf] with p hp
  by_cases hps : p ∈ s <;> simp [hps, hp]

/-- The row is the finite-band plane wave pulled back to the actual band
subspace, with the conjugate interior amplitude on the position variable. -/
def interiorRow (V : H.E →ₗᵢ[ℂ] FourierLp) {s : Set Space3}
    (hs : MeasurableSet s) (hμ : volume s < ∞) (m : Space3 → ℂ) (x : Space3) : H.E :=
  (star (m x) * ↑angularFactor) • V.toContinuousLinearMap.adjoint (plane hs hμ x)

theorem interiorRead_row (V : H.E →ₗᵢ[ℂ] FourierLp) {s : Set Space3}
    (hs : MeasurableSet s) (hμ : volume s < ∞)
    (hSupport : ∀ v, ∀ᵐ p ∂volume, p ∉ s → V v p = 0)
    {m : Space3 → ℂ} (hm : Measurable m) (h₁ : ∀ x, ‖m x‖ ≤ 1) (v : H.E) :
    ⇑(interiorRead V hm h₁ v) =ᵐ[volume] fun x => ⟪interiorRow V hs hμ m x, v⟫_ℂ := by
  have hFourier := inverseAngular_ae (V v) (integral_of_supported hs hμ _ (hSupport v))
  filter_upwards [multiply_ae hm h₁ (inverseAngular (V v)), hFourier] with x hMul hF
  change multiply hm h₁ (inverseAngular (V v)) x = _
  rw [hMul, hF, interiorRow, inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
  rw [Complex.real_smul, L2.inner_def]
  have hIntegral : (∫ p, ⟪plane hs hμ x p, V v p⟫_ℂ) = ∫ p, phase p x * V v p := by
    apply integral_congr_ae
    filter_upwards [(rowWave_memLp hs hμ x).coeFn_toLp, hSupport v] with p hp hz
    change ⟪(rowWave_memLp hs hμ x).toLp (rowWave s x) p, V v p⟫_ℂ = _
    rw [hp, RCLike.inner_apply]
    by_cases hps : p ∈ s <;> simp [rowWave, hps, hz, mul_comm]
  rw [LinearIsometry.coe_toContinuousLinearMap, hIntegral]
  simp [mul_assoc]

/-- The row square is bounded by the literal phase-space density in the
angular convention. Restricting to a closed subspace can decrease the norm. -/
theorem interiorRow_norm_sq_le (V : H.E →ₗᵢ[ℂ] FourierLp) {s : Set Space3}
    (hs : MeasurableSet s) (hμ : volume s < ∞) (m : Space3 → ℂ) (x : Space3) :
    ‖interiorRow V hs hμ m x‖ ^ 2 ≤ ‖m x‖ ^ 2 * ((2 * Real.pi) ^ 3)⁻¹ * (volume s).toReal := by
  have hadj : ‖V.toContinuousLinearMap.adjoint (plane hs hμ x)‖ ≤ ‖plane hs hμ x‖ := by
    refine (V.toContinuousLinearMap.adjoint.le_opNorm _).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) V.norm_toContinuousLinearMap_le
  have hFactor : angularFactor ^ 2 = ((2 * Real.pi) ^ 3)⁻¹ := by
    change angularFactor ^ 2 = (angularUnit ^ 3)⁻¹
    exact (mul_eq_one_iff_eq_inv₀ (pow_ne_zero _ angularUnit_pos.ne')).mp angularFactor_sq
  rw [interiorRow, norm_smul, norm_mul, norm_star, Complex.norm_real, mul_pow, mul_pow,
    Real.norm_eq_abs, sq_abs, hFactor, ← plane_norm_sq hs hμ x]
  gcongr

/-- A finite momentum band and a bounded interior mask supply the true
positive Gram threshold with the phase volume of the two regions. -/
theorem interiorRead_threshold (V : H.E →ₗᵢ[ℂ] FourierLp) {s t : Set Space3}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hμ : volume s < ∞) (hν : volume t < ∞)
    (hSupport : ∀ v, ∀ᵐ p ∂volume, p ∉ s → V v p = 0)
    {m : Space3 → ℂ} (hm : Measurable m) (h₁ : ∀ x, ‖m x‖ ≤ 1)
    (hMask : ∀ᵐ x ∂volume, x ∉ t → m x = 0) {θ : ℝ} (hθ : 0 < θ) :
    let A := interiorRead V hm h₁
    let C := A.adjoint.comp A
    ∃ P : Op H, IsStarProjection P ∧ Commute C P ∧
      (1 - P) * C * (1 - P) ≤ θ • (1 - P) ∧
      FiniteDimensional ℂ P.toLinearMap.range ∧
      (Module.finrank ℂ P.toLinearMap.range : ℝ) ≤
        (((2 * Real.pi) ^ 3)⁻¹ * (volume s).toReal) * (volume t).toReal / θ := by
  apply PressureHardExterior.spectral_threshold_of_bounded_rows
    (interiorRead V hm h₁) (interiorRow V hs hμ m) (interiorRead_row V hs hμ hSupport hm h₁) ht hν _ hθ
  filter_upwards [hMask] with x hx
  have h := interiorRow_norm_sq_le V hs hμ m x
  by_cases hxt : x ∈ t
  · rw [Set.indicator_of_mem hxt]
    exact h.trans (by
      rw [mul_assoc]
      exact mul_le_of_le_one_left (by positivity)
        (pow_le_one₀ (norm_nonneg _) (h₁ x)))
  · rw [Set.indicator_of_notMem hxt]
    exact h.trans (by rw [hx hxt]; simp)

private def interiorAmp (χ : Space3 → ℝ) (x : Space3) : ℂ := ↑(Real.sqrt (1 - χ x ^ 2))

private theorem exterior_bound {χ : Space3 → ℝ} (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1)
    (x : Space3) : ‖((χ x ^ 2 : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (hχ x).1 (hχ x).2

private theorem interior_bound {χ : Space3 → ℝ} (x : Space3) : ‖interiorAmp χ x‖ ≤ 1 := by
  rw [interiorAmp, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
  exact sub_le_self _ (sq_nonneg _)

private theorem interior_sq {χ : Space3 → ℝ} (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1)
    (x : Space3) : star (interiorAmp χ x) * interiorAmp χ x = ↑(1 - χ x ^ 2 : ℝ) := by
  rw [interiorAmp, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← pow_two,
    Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ (hχ x).1 (hχ x).2))]

private theorem interior_measurable {χ : Space3 → ℝ} (hχ : Measurable χ) :
    Measurable (interiorAmp χ) := by unfold interiorAmp; fun_prop

private theorem exterior_measurable {χ : Space3 → ℝ} (hχ : Measurable χ) :
    Measurable (fun x => ((χ x ^ 2 : ℝ) : ℂ)) := by fun_prop

/-- Transport the exterior spatial multiplier to angular momentum space. -/
def exteriorMask {χ : Space3 → ℝ} (hχm : Measurable χ)
    (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) : FourierLp →L[ℂ] FourierLp :=
  inverseAngular.adjoint.comp ((multiply (exterior_measurable hχm) (exterior_bound hχ)).comp inverseAngular)

private def inverseAngularIso : FourierLp →ₗᵢ[ℂ] FourierLp :=
  ⟨inverseAngular.toLinearMap, inverseAngular_norm⟩

/-- The interior read associated with `χ` has Gram `V†(1-X)V`, with
`X` the transported exterior spatial multiplier. -/
theorem interiorRead_gram_complement (V : H.E →ₗᵢ[ℂ] FourierLp) {χ : Space3 → ℝ}
    (hχm : Measurable χ) (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) :
    let A := interiorRead V (interior_measurable hχm) interior_bound
    A.adjoint.comp A = V.toContinuousLinearMap.adjoint.comp
      ((1 - exteriorMask hχm hχ).comp V.toContinuousLinearMap) := by
  dsimp only
  let m := interiorAmp χ
  let hm : Measurable m := interior_measurable hχm
  let h₁ : ∀ x, ‖m x‖ ≤ 1 := interior_bound
  have hm₂ : Measurable (fun x => star (m x) * m x) :=
    (Complex.continuous_conj.measurable.comp hm).mul hm
  have h₂ (x : Space3) : ‖star (m x) * m x‖ ≤ 1 := by
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h₁ x)).trans (h₁ x)
  rw [interiorRead_gram V hm h₁ hm₂ h₂]
  have hSum (f : FourierLp) : multiply hm₂ h₂ f +
      multiply (exterior_measurable hχm) (exterior_bound hχ) f = f := by
    apply Lp.ext
    filter_upwards [multiply_ae hm₂ h₂ f,
      multiply_ae (exterior_measurable hχm) (exterior_bound hχ) f, Lp.coeFn_add
      (multiply hm₂ h₂ f) (multiply (exterior_measurable hχm) (exterior_bound hχ) f)] with x hi ho ha
    rw [ha, Pi.add_apply, hi, ho, interior_sq hχ]
    push_cast
    ring
  ext1 v
  apply ext_inner_left ℂ
  intro u
  simp only [exteriorMask, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    sub_apply, one_apply_eq_self, inner_sub_right]
  apply eq_sub_iff_add_eq.mpr
  rw [← inner_add_right, hSum]
  exact inverseAngularIso.inner_map_map (V u) (V v)

/-- Threshold with the literal complement of the exterior multiplier as
the one-particle operator. The support of `1-χ²` is confined to `t`. -/
theorem exteriorMask_threshold (V : H.E →ₗᵢ[ℂ] FourierLp) {s t : Set Space3}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hμ : volume s < ∞) (hν : volume t < ∞)
    (hSupport : ∀ v, ∀ᵐ p ∂volume, p ∉ s → V v p = 0)
    {χ : Space3 → ℝ} (hχm : Measurable χ) (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1)
    (hMask : ∀ᵐ x ∂volume, x ∉ t → χ x = 1) {θ : ℝ} (hθ : 0 < θ) :
    let C := V.toContinuousLinearMap.adjoint.comp
      ((1 - exteriorMask hχm hχ).comp V.toContinuousLinearMap)
    ∃ P : Op H, IsStarProjection P ∧ Commute C P ∧
      (1 - P) * C * (1 - P) ≤ θ • (1 - P) ∧
      FiniteDimensional ℂ P.toLinearMap.range ∧
      (Module.finrank ℂ P.toLinearMap.range : ℝ) ≤
        (((2 * Real.pi) ^ 3)⁻¹ * (volume s).toReal) * (volume t).toReal / θ := by
  have hVan : ∀ᵐ x ∂volume, x ∉ t → interiorAmp χ x = 0 := by
    filter_upwards [hMask] with x h hx
    simp [interiorAmp, h hx]
  have h := interiorRead_threshold V hs ht hμ hν hSupport
    (interior_measurable hχm) interior_bound hVan hθ
  dsimp only at h ⊢
  rwa [interiorRead_gram_complement V hχm hχ] at h

/-- The transported exterior test is a positive contraction on scalar L². -/
theorem exteriorMask_positive_contraction {χ : Space3 → ℝ} (hχm : Measurable χ)
    (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) :
    let X : Op ambientSpace := exteriorMask hχm hχ
    0 ≤ X ∧ X ≤ 1 := by
  change (0 : FourierLp →L[ℂ] FourierLp) ≤ exteriorMask hχm hχ ∧
    exteriorMask hχm hχ ≤ (1 : FourierLp →L[ℂ] FourierLp)
  let V : Iso ambientSpace ambientSpace := LinearIsometry.id
  let hu : Measurable (fun x => (χ x : ℂ)) := Complex.continuous_ofReal.measurable.comp hχm
  let h₁ (x : Space3) : ‖(χ x : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hχ x).1]
    exact (hχ x).2
  have he (x : Space3) : star (χ x : ℂ) * (χ x : ℂ) = ((χ x ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, pow_two, Complex.ofReal_mul]
  have hm₂ : Measurable (fun x => star (χ x : ℂ) * (χ x : ℂ)) := by
    simpa only [he] using exterior_measurable hχm
  have h₂ (x : Space3) : ‖star (χ x : ℂ) * (χ x : ℂ)‖ ≤ 1 := by
    rw [he]
    exact exterior_bound hχ x
  have heOp : multiply hm₂ h₂ = multiply (exterior_measurable hχm) (exterior_bound hχ) := by
    ext1 f
    apply Lp.ext
    filter_upwards [multiply_ae hm₂ h₂ f, multiply_ae (exterior_measurable hχm) (exterior_bound hχ) f]
      with x ha hb
    rw [ha, hb, he]
  let A := interiorRead V hu h₁
  let B := interiorRead V (interior_measurable hχm) interior_bound
  let idL := ContinuousLinearMap.id ℂ FourierLp
  have hA : A.adjoint.comp A = exteriorMask hχm hχ := by
    have h := interiorRead_gram V hu h₁ hm₂ h₂
    change A.adjoint.comp A =
      idL.adjoint.comp (inverseAngular.adjoint.comp ((multiply hm₂ h₂).comp
        (inverseAngular.comp idL))) at h
    simpa only [idL, heOp, exteriorMask, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id] using h
  have hB : B.adjoint.comp B = (1 : FourierLp →L[ℂ] FourierLp) - exteriorMask hχm hχ := by
    have h := interiorRead_gram_complement V hχm hχ
    change B.adjoint.comp B =
      idL.adjoint.comp (((1 : FourierLp →L[ℂ] FourierLp) - exteriorMask hχm hχ).comp idL) at h
    simpa only [idL, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_id] using h
  constructor
  · rw [← hA]
    exact ContinuousLinearMap.nonneg_iff_isPositive.mpr (ContinuousLinearMap.isPositive_adjoint_comp_self A)
  · apply sub_nonneg.mp
    rw [← hB]
    exact ContinuousLinearMap.nonneg_iff_isPositive.mpr (ContinuousLinearMap.isPositive_adjoint_comp_self B)

/-- Compress the literal exterior mask to the full sharp scalar band. -/
theorem bandExteriorThreshold {s t : Set Space3} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hμ : volume s < ∞) (hν : volume t < ∞)
    {χ : Space3 → ℝ} (hχm : Measurable χ) (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1)
    (hMask : ∀ᵐ x ∂volume, x ∉ t → χ x = 1) {θ : ℝ} (hθ : 0 < θ) :
    let V := bandInclusion s hs
    let X : Op ambientSpace := exteriorMask hχm hχ
    let C := sandwich (K := ambientSpace) V.toContinuousLinearMap (1 - X)
    ∃ P : Op (bandSpace s hs), IsStarProjection P ∧ Commute C P ∧
      (1 - P) * C * (1 - P) ≤ θ • (1 - P) ∧
      FiniteDimensional ℂ P.toLinearMap.range ∧
      (Module.finrank ℂ P.toLinearMap.range : ℝ) ≤
        (((2 * Real.pi) ^ 3)⁻¹ * (volume s).toReal) * (volume t).toReal / θ :=
  exteriorMask_threshold (bandInclusion s hs) hs ht hμ hν (bandInclusion_support s hs) hχm hχ hMask hθ

/-- A band contained in a radius `b R²` momentum ball has at most `R⁶`
times the phase volume of the fixed radius `b` ball. -/
theorem comoving_band_volume {s : Set Space3} {b R : ℝ} (hb : 0 ≤ b)
    (hBand : s ⊆ Metric.ball 0 (b * R ^ 2)) :
    (volume s).toReal ≤ (volume (Metric.ball (0 : Space3) b)).toReal * R ^ 6 := by
  refine (measureReal_mono (μ := volume) hBand measure_ball_lt_top.ne).trans_eq ?_
  change (volume (Metric.ball (0 : Space3) (b * R ^ 2))).toReal = _
  rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (mul_nonneg hb (sq_nonneg R)), ENNReal.toReal_ofReal hb]
  ring

/-- The rank cost in a fixed interior spatial region is bounded by an
explicit constant times `R⁶ / θ` on the comoving hard band. -/
theorem bandExteriorThreshold_comoving {s t : Set Space3} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hν : volume t < ∞) {b R : ℝ} (hb : 0 ≤ b) (hBand : s ⊆ Metric.ball 0 (b * R ^ 2))
    {χ : Space3 → ℝ} (hχm : Measurable χ) (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1)
    (hMask : ∀ᵐ x ∂volume, x ∉ t → χ x = 1) {θ : ℝ} (hθ : 0 < θ) :
    let V := bandInclusion s hs
    let X : Op ambientSpace := exteriorMask hχm hχ
    let C := sandwich (K := ambientSpace) V.toContinuousLinearMap (1 - X)
    ∃ P : Op (bandSpace s hs), IsStarProjection P ∧ Commute C P ∧
      (1 - P) * C * (1 - P) ≤ θ • (1 - P) ∧
      FiniteDimensional ℂ P.toLinearMap.range ∧
      (Module.finrank ℂ P.toLinearMap.range : ℝ) ≤
        (((2 * Real.pi) ^ 3)⁻¹ * (volume (Metric.ball (0 : Space3) b)).toReal) *
          (volume t).toReal * R ^ 6 / θ := by
  have hμ := (measure_mono hBand).trans_lt (measure_ball_lt_top (μ := volume))
  obtain ⟨P, hp, hc, hl, hf, hr⟩ := bandExteriorThreshold hs ht hμ hν hχm hχ hMask hθ
  refine ⟨P, hp, hc, hl, hf, hr.trans ?_⟩
  apply div_le_div_of_nonneg_right _ hθ.le
  calc
    _ ≤ (((2 * Real.pi) ^ 3)⁻¹ * ((volume (Metric.ball (0 : Space3) b)).toReal * R ^ 6)) *
        (volume t).toReal := by gcongr; exact comoving_band_volume hb hBand
    _ = _ := by ring

end QG.Scalar.Binding.PressureFourierThreshold
