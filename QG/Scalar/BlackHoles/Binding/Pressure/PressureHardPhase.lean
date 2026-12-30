import QG.Scalar.BlackHoles.Binding.Pressure.PressureExteriorReference
import Mathlib.Analysis.Distribution.FourierMultiplier

/-! A one-leg centered second moment for the exterior pressure test. -/

noncomputable section

open Filter InnerProductSpace MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace Laplacian LineDeriv SchwartzMap Topology
open QG.ScalarModel QG.Scalar.Geometry
open QG.Scalar.Binding.PressureFourierThreshold QG.Scalar.Binding.PressureExteriorReference

namespace QG.Scalar.Binding.PressureHardPhase

open private angularScaleLp angularScaleLp_ae angularRep angularRep_qmp angularUnit angularUnit_pos angularFactor
  from QG.Scalar.Geometry.Dirichlet.Plancherel
open private scaleComplex multiply multiply_ae exterior_measurable exterior_bound from QG.Scalar.BlackHoles.Binding.Pressure.PressureFourierThreshold

abbrev Wave := 𝓢(Space3, ℂ)

private theorem inverseAngular_schwartz_ae (f : Wave) :
    ⇑(inverseAngular (f.toLp 2)) =ᵐ[volume] angularRep (⇑(𝓕⁻ f : Wave)) := by
  have he : inverseAngular (f.toLp 2) = angularScaleLp (𝓕⁻ (f.toLp 2)) := rfl
  rw [he, SchwartzMap.toLp_fourierInv_eq]
  exact (angularScaleLp_ae _).trans
    ((angularRep_qmp.ae ((𝓕⁻ f : Wave).coeFn_toLp 2 volume)).mono fun x h => by
      simp only [angularRep, h])

private theorem inverseFourier_laplacian (f : Wave) (k : Space3) :
    (𝓕⁻ (Δ f) : Wave) k = -(↑(((2 * Real.pi) ^ 2 * ‖k‖ ^ 2) : ℝ) : ℂ) * (𝓕⁻ f : Wave) k := by
  have he (g : Wave) : (𝓕⁻ g : Wave) k = (𝓕 g : Wave) (-k) := rfl
  rw [he, he, SchwartzMap.laplacian_eq_fourierMultiplierCLM,
    FourierTransform.fourier_smul, SchwartzMap.fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq]
  simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply
    (Function.hasTemperateGrowth_norm_sq Space3), Complex.real_smul, norm_neg]
  push_cast
  ring

/-- The momentum operator corresponding to the centered spatial squared radius. -/
def radialMoment (b : ℝ) (f : Wave) : Wave := -(Δ f) - (b ^ 2) • f

theorem inverseAngular_radialMoment (b : ℝ) (f : Wave) :
    ⇑(inverseAngular ((radialMoment b f).toLp 2)) =ᵐ[volume]
      fun x => (↑(‖x‖ ^ 2 - b ^ 2) : ℂ) * inverseAngular (f.toLp 2) x := by
  filter_upwards [inverseAngular_schwartz_ae f, inverseAngular_schwartz_ae (radialMoment b f)] with x hf hg
  rw [hf, hg]
  have hNorm : (2 * Real.pi) ^ 2 * ‖angularUnit⁻¹ • x‖ ^ 2 = ‖x‖ ^ 2 := by
    change angularUnit ^ 2 * ‖angularUnit⁻¹ • x‖ ^ 2 = _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr angularUnit_pos.le),
      mul_pow angularUnit⁻¹, inv_pow]
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ angularUnit_pos.ne'), one_mul]
  unfold angularRep radialMoment
  change angularFactor •
      (𝓕⁻ (-(Δ f) - (b ^ 2) • f) : Wave) (angularUnit⁻¹ • x) = _
  have hsub (u v : Wave) : (𝓕⁻ (u - v) : Wave) = 𝓕⁻ u - 𝓕⁻ v :=
    map_sub (FourierTransform.fourierInvCLM ℂ Wave) u v
  rw [hsub, FourierTransform.fourierInv_neg, FourierTransform.fourierInv_smul]
  simp only [sub_apply, neg_apply, smul_apply,
    inverseFourier_laplacian, hNorm, Complex.real_smul]
  push_cast
  ring

/-- Any spatial cutoff supported outside radius four is controlled by the
centered squared radius when the target radius is strictly interior. -/
theorem cutoff_le_centeredRadius {b : ℝ} (hb : b ^ 2 < 16) (x : Space3) :
    cutoff x ≤ |‖x‖ ^ 2 - b ^ 2| / (16 - b ^ 2) := by
  by_cases hx : ‖x‖ ≤ 4
  · rw [cutoff_zero hx]
    exact div_nonneg (abs_nonneg _) (sub_nonneg.mpr hb.le)
  · have hx' : 16 ≤ ‖x‖ ^ 2 := by nlinarith [le_of_not_ge hx]
    refine (cutoff_Icc x).2.trans ?_
    rw [le_div_iff₀ (sub_pos.mpr hb), one_mul, abs_of_nonneg (sub_nonneg.mpr (hb.le.trans hx'))]
    linarith

private theorem cutoff_measurable : Measurable cutoff := (cutoff_smooth 0).continuous.measurable

private theorem cutoff_complex_bound (x : Space3) : ‖(cutoff x : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (cutoff_Icc x).1]
  exact (cutoff_Icc x).2

/-- The exterior amplitude is the literal cutoff applied after the canonical angular
inverse Fourier transform. -/
def exteriorAmplitude (f : FourierLp) : FourierLp :=
  multiply (Complex.continuous_ofReal.measurable.comp cutoff_measurable) cutoff_complex_bound (inverseAngular f)

theorem exteriorAmplitude_ae (f : FourierLp) :
    ⇑(exteriorAmplitude f) =ᵐ[volume] fun x => (cutoff x : ℂ) * inverseAngular f x :=
  multiply_ae _ _ _

/-- The actual exterior amplitude is controlled by the centered Laplacian
in comoving momentum. Both norms are those of Cartesian Lebesgue L². -/
theorem exteriorAmplitude_le_radialMoment {b : ℝ} (hb : b ^ 2 < 16) (f : Wave) :
    ‖exteriorAmplitude (f.toLp 2)‖ ≤ ‖(radialMoment b f).toLp 2‖ / (16 - b ^ 2) := by
  let C := (16 - b ^ 2)⁻¹
  let G : FourierLp := (radialMoment b f).toLp 2
  change _ ≤ ‖G‖ / (16 - b ^ 2)
  have hC : 0 ≤ C := inv_nonneg.mpr (sub_nonneg.mpr hb.le)
  calc
    _ ≤ ‖C • inverseAngular ((radialMoment b f).toLp 2)‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [exteriorAmplitude_ae (f.toLp 2), inverseAngular_radialMoment b f,
        Lp.coeFn_smul C (inverseAngular ((radialMoment b f).toLp 2))] with x h₁ h₂ h₃
      rw [h₁, h₃, Pi.smul_apply, h₂, norm_smul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (cutoff_Icc x).1, Real.norm_of_nonneg hC, Real.norm_eq_abs]
      rw [← mul_assoc, mul_comm C, ← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (cutoff_le_centeredRadius hb x) (norm_nonneg _)
    _ = C * ‖inverseAngular G‖ := by rw [norm_smul, Real.norm_of_nonneg hC]
    _ = _ := by rw [inverseAngular_norm, mul_comm]; rfl

/-- Partial derivative in the physical coordinate direction indexed by `i`. -/
def axisDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Space3 → F) (i : Axis) (k : Space3) : F := fderiv ℝ f k (axis i)

/-- The real radial phase after expanding the square of the hard energy. -/
def radialPhase (a t q : ℝ) (k : Space3) : ℂ :=
  Complex.exp (Complex.I * (↑((q + a * ‖k‖ + (t / 2) * ‖k‖ ^ 2) : ℝ) : ℂ))

/-- The exact one-leg phase in comoving momentum. The constant `c` is the physical hard
energy of the other legs. -/
def hardPhase (b c R : ℝ) (k : Space3) : ℂ :=
  Complex.exp (Complex.I * (↑((b * (c + ‖k‖ / R) ^ 2 / 2) : ℝ) : ℂ))

theorem hardPhase_eq_radialPhase (b c R : ℝ) (k : Space3) :
    hardPhase b c R k = radialPhase (b * c / R) (b / R ^ 2) (b * c ^ 2 / 2) k := by
  unfold hardPhase radialPhase
  congr 2
  push_cast
  ring

def radialSlope (a t : ℝ) (i : Axis) (k : Space3) : ℝ :=
  (a / ‖k‖ + t) * k i

private theorem radialPhase_norm (a t q : ℝ) (k : Space3) : ‖radialPhase a t q k‖ = 1 := by
  rw [radialPhase, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

private theorem axis_inner (k : Space3) (i : Axis) : ⟪k, axis i⟫_ℝ = k i := by
  rw [real_inner_comm, axis, EuclideanSpace.inner_single_left]
  simp

private theorem norm_hasFDerivAt {k : Space3} (hk : k ≠ 0) :
    HasFDerivAt (fun y : Space3 => ‖y‖) (‖k‖⁻¹ • innerSL ℝ k) k := by
  have hn : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have h := (hasStrictFDerivAt_norm_sq k).hasFDerivAt.sqrt (pow_ne_zero 2 hn.ne')
  convert h using 1
  · ext y
    simp
  · ext y
    simp only [smul_apply, smul_eq_mul, Real.sqrt_sq_eq_abs,
      abs_of_nonneg hn.le]
    field_simp
    simp [mul_comm]

private theorem partial_norm {k : Space3} (hk : k ≠ 0) (i : Axis) :
    axisDeriv (fun y : Space3 => ‖y‖) i k = k i / ‖k‖ := by
  simp [axisDeriv, (norm_hasFDerivAt hk).fderiv, axis_inner, div_eq_inv_mul]

private theorem differentiableAt_slope (a t : ℝ) (i : Axis) {k : Space3} (hk : k ≠ 0) :
    DifferentiableAt ℝ (radialSlope a t i) k := by
  have hn := norm_ne_zero_iff.mpr hk
  have hI := (hasDerivAt_inv hn).comp_hasFDerivAt k (norm_hasFDerivAt hk)
  have hproj : DifferentiableAt ℝ (fun y : Space3 => y i) k :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Axis => ℝ) i).differentiableAt
  convert ((hI.differentiableAt.const_mul a).add_const t).mul hproj using 1
  ext y
  simp [radialSlope, div_eq_mul_inv]

private theorem partial_slope (a t : ℝ) (i : Axis) {k : Space3} (hk : k ≠ 0) :
    axisDeriv (radialSlope a t i) i k = a / ‖k‖ + t - a * (k i) ^ 2 / ‖k‖ ^ 3 := by
  let pi := PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Axis => ℝ) i
  have hn := norm_ne_zero_iff.mpr hk
  have hI := (hasDerivAt_inv hn).comp_hasFDerivAt k (norm_hasFDerivAt hk)
  have h := ((hI.const_mul a).add_const t).mul pi.hasFDerivAt
  have hi : pi (axis i) = 1 := by simp [pi, axis]
  rw [axisDeriv, show (radialSlope a t i) = (fun y => a * ((fun r : ℝ => r⁻¹) ∘ norm) y + t) * ⇑pi from
    funext (fun y => by simp [radialSlope, div_eq_mul_inv, pi]), h.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, axis_inner, hi,
    Function.comp_apply]
  change (a * ‖k‖⁻¹ + t) * 1 + k i * (a * (-(‖k‖ ^ 2)⁻¹ * (‖k‖⁻¹ * k i))) = _
  field_simp
  ring

private theorem phase_hasFDerivAt (a t q : ℝ) {k : Space3} (hk : k ≠ 0) :
    HasFDerivAt (radialPhase a t q)
      (radialPhase a t q k • ((Complex.I : ℂ) •
        Complex.ofRealCLM.comp ((a + t * ‖k‖) • (‖k‖⁻¹ • innerSL ℝ k)))) k := by
  have hn := norm_hasFDerivAt hk
  have hφ := ((hn.const_mul a).const_add q).add ((hn.pow 2).const_mul (t / 2))
  have hc := Complex.ofRealCLM.hasFDerivAt.comp k hφ
  have he := (hc.const_mul Complex.I).cexp
  convert he using 1
  · rfl
  ext y
  simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    add_apply, Complex.ofRealCLM_apply, Function.comp_apply, Pi.add_apply, radialPhase]
  push_cast
  ring

private theorem partial_phase (a t q : ℝ) (i : Axis) {k : Space3} (hk : k ≠ 0) :
    axisDeriv (radialPhase a t q) i k =
      radialPhase a t q k * Complex.I * (radialSlope a t i k : ℂ) := by
  rw [axisDeriv, (phase_hasFDerivAt a t q hk).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    smul_eq_mul, innerSL_apply_apply, axis_inner, radialSlope]
  push_cast
  have hn : (↑‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
  field_simp

private theorem axisDeriv_mul {f g : Space3 → ℂ} {k : Space3} (i : Axis)
    (hf : DifferentiableAt ℝ f k) (hg : DifferentiableAt ℝ g k) :
    axisDeriv (fun y => f y * g y) i k =
      axisDeriv f i k * g k + f k * axisDeriv g i k := by
  change fderiv ℝ (f * g) k (axis i) = _
  rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp [axisDeriv, mul_comm, add_comm]

private theorem axisDeriv_add {f g : Space3 → ℂ} {k : Space3} (i : Axis)
    (hf : DifferentiableAt ℝ f k) (hg : DifferentiableAt ℝ g k) :
    axisDeriv (fun y => f y + g y) i k = axisDeriv f i k + axisDeriv g i k := by
  change fderiv ℝ (f + g) k (axis i) = _
  rw [(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  rfl

private theorem axisDeriv_i_slope (a t : ℝ) (i : Axis) {k : Space3} (hk : k ≠ 0) :
    axisDeriv (fun y => Complex.I * (radialSlope a t i y : ℂ)) i k =
      Complex.I * (↑(axisDeriv (radialSlope a t i) i k : ℝ) : ℂ) := by
  have hd := (differentiableAt_slope a t i hk).hasFDerivAt
  change (fderiv ℝ (fun y => Complex.I * (⇑Complex.ofRealCLM ∘ radialSlope a t i) y) k) (axis i) = _
  rw [((Complex.ofRealCLM.hasFDerivAt.comp k hd).const_mul Complex.I).fderiv]
  rfl

private theorem differentiableAt_axisDeriv (u : Wave) (i : Axis) (k : Space3) :
    DifferentiableAt ℝ (axisDeriv (⇑u) i) k := by
  have h : ContDiff ℝ 1 (fderiv ℝ (⇑u)) := (u.smooth (2 : ℕ)).fderiv_right (by norm_num)
  exact ((ContinuousLinearMap.apply ℝ ℂ (axis i)).differentiableAt).comp k
    (h.differentiable (by norm_num) k)

private theorem laplacian_schwartz_eq_sum (u : Wave) (k : Space3) :
    Δ u k = ∑ i : Axis, axisDeriv (axisDeriv (⇑u) i) i k := by
  rw [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun Axis ℝ), _root_.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [EuclideanSpace.basisFun_apply, show EuclideanSpace.single i (1 : ℝ) = axis i from rfl,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have he : ⇑((∂_{axis i} u) : Wave) = axisDeriv (⇑u) i :=
    funext (SchwartzMap.lineDerivOp_apply_eq_fderiv (axis i) u)
  rw [he]
  rfl

private theorem axisDeriv_axisDeriv_phase_mul (a t q : ℝ) (u : Wave) (i : Axis)
    {k : Space3} (hk : k ≠ 0) :
    axisDeriv (axisDeriv (fun y => radialPhase a t q y * u y) i) i k =
      radialPhase a t q k *
        (axisDeriv (axisDeriv (⇑u) i) i k +
          2 * Complex.I * (radialSlope a t i k : ℂ) * axisDeriv (⇑u) i k +
          (Complex.I * (↑(axisDeriv (radialSlope a t i) i k : ℝ) : ℂ) -
            (radialSlope a t i k : ℂ) ^ 2) * u k) := by
  let P := radialPhase a t q
  let S := fun y => Complex.I * (radialSlope a t i y : ℂ)
  let U := axisDeriv (⇑u) i
  have hP : DifferentiableAt ℝ P k := (phase_hasFDerivAt a t q hk).differentiableAt
  have hS : DifferentiableAt ℝ S k :=
    (((Complex.ofRealCLM.differentiableAt).comp k (differentiableAt_slope a t i hk)).const_mul _)
  have hU : DifferentiableAt ℝ U k := differentiableAt_axisDeriv u i k
  have hu : DifferentiableAt ℝ (⇑u) k := u.differentiable k
  have hEq : axisDeriv (fun y => P y * u y) i =ᶠ[𝓝 k] fun y => P y * (S y * u y + U y) := by
    filter_upwards [continuousAt_id.eventually_ne hk] with y hy
    change y ≠ 0 at hy
    rw [axisDeriv_mul i (phase_hasFDerivAt a t q hy).differentiableAt (u.differentiable y)]
    change axisDeriv (radialPhase a t q) i y * u y + P y * U y = _
    rw [partial_phase a t q i hy]
    unfold P S
    ring
  change axisDeriv (axisDeriv (fun y => P y * u y) i) i k = _
  have hD : axisDeriv (axisDeriv (fun y => P y * u y) i) i k =
    axisDeriv (fun y => P y * (S y * u y + U y)) i k :=
    congrArg (fun L : Space3 →L[ℝ] ℂ => L (axis i)) hEq.fderiv_eq
  rw [hD]
  change axisDeriv (fun y => P y * (S * ⇑u + U) y) i k = _
  rw [axisDeriv_mul i hP ((hS.mul hu).add hU)]
  change axisDeriv P i k * (S k * u k + U k) +
    P k * axisDeriv (fun y => (S * ⇑u) y + U y) i k = _
  have hprod := axisDeriv_mul i hS hu
  change axisDeriv (S * ⇑u) i k = _ at hprod
  rw [axisDeriv_add i (hS.mul hu) hU, hprod]
  change axisDeriv (radialPhase a t q) i k * (S k * u k + U k) +
    P k * (axisDeriv (fun y => Complex.I * (radialSlope a t i y : ℂ)) i k * u k +
      S k * U k + axisDeriv U i k) = _
  rw [partial_phase a t q i hk, axisDeriv_i_slope a t i hk]
  unfold P S U
  linear_combination radialPhase a t q k * (radialSlope a t i k : ℂ) ^ 2 * u k * Complex.I_sq

private theorem coordinate_sq_sum (k : Space3) : ∑ i : Axis, (k i) ^ 2 = ‖k‖ ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq k).symm

private theorem slope_deriv_sum (a t : ℝ) {k : Space3} (hk : k ≠ 0) :
    ∑ i : Axis, axisDeriv (radialSlope a t i) i k = 3 * t + 2 * a / ‖k‖ := by
  simp_rw [partial_slope a t _ hk, Finset.sum_sub_distrib]
  rw [Finset.sum_const, ← Finset.sum_div, ← Finset.mul_sum, coordinate_sq_sum]
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have hn := norm_ne_zero_iff.mpr hk
  field_simp
  ring

private theorem slope_sq_sum (a t : ℝ) {k : Space3} (hk : k ≠ 0) :
    ∑ i : Axis, (radialSlope a t i k) ^ 2 = (a + t * ‖k‖) ^ 2 := by
  simp_rw [radialSlope, mul_pow]
  rw [← Finset.mul_sum, coordinate_sq_sum, ← mul_pow]
  have hn := norm_ne_zero_iff.mpr hk
  congr 1
  field_simp

/-- Exact conjugation of the momentum Laplacian through the radial phase,
written in the comoving coordinate of the exterior pressure row. -/
theorem laplacian_radialPhase_mul (a t q : ℝ) (u f : Wave)
    (hf : ∀ k, f k = radialPhase a t q k * u k) {k : Space3} (hk : k ≠ 0) :
    Δ f k = radialPhase a t q k *
      (Δ u k +
        (∑ i : Axis, 2 * Complex.I * (radialSlope a t i k : ℂ) * axisDeriv (⇑u) i k) +
        (Complex.I * (↑((3 * t + 2 * a / ‖k‖) : ℝ) : ℂ) -
          (↑((a + t * ‖k‖) ^ 2 : ℝ) : ℂ)) * u k) := by
  rw [laplacian_schwartz_eq_sum f, laplacian_schwartz_eq_sum u,
    show ⇑f = fun y => radialPhase a t q y * u y from funext hf]
  simp_rw [axisDeriv_axisDeriv_phase_mul a t q u _ hk]
  rw [← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Complex.ofReal_pow, ← Complex.ofReal_sum, slope_deriv_sum a t hk, slope_sq_sum a t hk]

private theorem radialMoment_zero_off_tsupport (B : ℝ) (f : Wave) {k : Space3}
    (h : k ∉ tsupport (⇑f)) : radialMoment B f k = 0 := by
  have he : ⇑f =ᶠ[𝓝 k] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds h] with y hy
    by_contra hne
    exact hy (subset_closure (s := Function.support (⇑f)) hne)
  have hL : Δ f k = 0 := by
    rw [SchwartzMap.laplacian_apply]
    simpa using (laplacian_congr_nhds he).eq_of_nhds
  simp [radialMoment, hL, he.eq_of_nhds]

/-- Pointwise centered second moment after conjugation. The two
zeroth-order terms quantify the curvature and shell mismatch. -/
theorem radialMoment_bound (a t q B : ℝ) (u f : Wave)
    (hf : ∀ k, f k = radialPhase a t q k * u k) {k : Space3} (hk : k ≠ 0) :
    ‖radialMoment B f k‖ ≤ ‖Δ u k‖ +
      ∑ i : Axis, 2 * |radialSlope a t i k| * ‖axisDeriv (⇑u) i k‖ +
      (|3 * t + 2 * a / ‖k‖| + |(a + t * ‖k‖) ^ 2 - B ^ 2|) * ‖u k‖ := by
  let P := radialPhase a t q k
  let S := ∑ i : Axis, 2 * Complex.I * (radialSlope a t i k : ℂ) * axisDeriv (⇑u) i k
  let d := 3 * t + 2 * a / ‖k‖
  let e := (a + t * ‖k‖) ^ 2 - B ^ 2
  have hM : radialMoment B f k = -(P * (Δ u k + S + (Complex.I * (d : ℂ) - (e : ℂ)) * u k)) := by
    simp only [radialMoment, sub_apply, neg_apply, smul_apply, Complex.real_smul,
      laplacian_radialPhase_mul a t q u f hf hk, hf, P, S, d, e]
    push_cast
    ring
  have hS : ‖S‖ ≤ ∑ i : Axis, 2 * |radialSlope a t i k| * ‖axisDeriv (⇑u) i k‖ := by
    unfold S
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    simp [Complex.norm_real, Real.norm_eq_abs]
  have hde : ‖Complex.I * (d : ℂ) - (e : ℂ)‖ ≤ |d| + |e| := by
    simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
      norm_sub_le (Complex.I * (d : ℂ)) (e : ℂ)
  rw [hM, norm_neg, norm_mul, radialPhase_norm, one_mul]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add_right hS _)) (by rw [norm_mul]; exact mul_le_mul_of_nonneg_right hde (norm_nonneg _)))

private theorem wave_lpNorm (f : Wave) : lpNorm (⇑f) 2 volume = ‖f.toLp 2‖ := by
  change lpNorm (⇑f) 2 volume = ‖(f.memLp 2 volume).toLp (⇑f)‖
  exact (Lp.norm_toLp _ _).symm

private theorem wave_lpNorm_norm (f : Wave) : lpNorm (fun k => ‖f k‖) 2 volume = ‖f.toLp 2‖ :=
  (lpNorm_norm ((f.memLp 2 volume).aestronglyMeasurable) 2).trans (wave_lpNorm f)

private def momentEnvelope (u : Wave) (L E : ℝ) : Space3 → ℝ :=
  (fun k => ‖Δ u k‖) + (2 * L) • (∑ i : Axis, fun k => ‖(∂_{axis i} u) k‖) +
    E • (fun k => ‖u k‖)

private theorem momentEnvelope_memLp (u : Wave) (L E : ℝ) :
    MemLp (momentEnvelope u L E) 2 volume := by
  have hG (i : Axis) : MemLp (fun k => ‖(∂_{axis i} u) k‖) 2 volume :=
    ((∂_{axis i} u).memLp 2 volume).norm
  have hGs : MemLp (∑ i : Axis, fun k => ‖(∂_{axis i} u) k‖) 2 volume :=
    memLp_finsetSum' _ fun i _ => hG i
  unfold momentEnvelope
  exact ((((Δ u).memLp 2 volume).norm.add (hGs.const_smul (2 * L)))).add
    ((u.memLp 2 volume).norm.const_smul E)

private theorem momentEnvelope_lpNorm (u : Wave) (L E : ℝ) (hL : 0 ≤ L) (hE : 0 ≤ E) :
    lpNorm (momentEnvelope u L E) 2 volume ≤
      ‖(Δ u).toLp 2‖ + 2 * L * (∑ i : Axis, ‖(∂_{axis i} u).toLp 2‖) + E * ‖u.toLp 2‖ := by
  let A := fun k : Space3 => ‖Δ u k‖
  let G := fun i : Axis => fun k : Space3 => ‖(∂_{axis i} u) k‖
  let U := fun k : Space3 => ‖u k‖
  have hA : MemLp A 2 volume := ((Δ u).memLp 2 volume).norm
  have hG (i : Axis) : MemLp (G i) 2 volume := ((∂_{axis i} u).memLp 2 volume).norm
  have hGs : MemLp (∑ i : Axis, G i) 2 volume := memLp_finsetSum' _ fun i _ => hG i
  have hL' : 0 ≤ 2 * L := by positivity
  have hN : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hGbound : lpNorm (∑ i : Axis, G i) 2 volume ≤
      ∑ i : Axis, ‖(∂_{axis i} u).toLp 2‖ := by
    refine (lpNorm_sum_le (fun i _ => hG i) hN).trans_eq ?_
    apply Finset.sum_congr rfl
    intro i _
    exact wave_lpNorm_norm ((∂_{axis i} u) : Wave)
  have hAn : lpNorm A 2 volume = ‖(Δ u).toLp 2‖ := wave_lpNorm_norm (Δ u)
  have hUn : lpNorm U 2 volume = ‖u.toLp 2‖ := wave_lpNorm_norm u
  change lpNorm (A + (2 * L) • (∑ i : Axis, G i) + E • U) 2 volume ≤ _
  calc
    _ ≤ lpNorm (A + (2 * L) • (∑ i : Axis, G i)) 2 volume + lpNorm (E • U) 2 volume :=
      lpNorm_add_le (hA.add (hGs.const_smul (2 * L))) hN
    _ ≤ lpNorm A 2 volume + lpNorm ((2 * L) • (∑ i : Axis, G i)) 2 volume +
        lpNorm (E • U) 2 volume :=
      add_le_add_left (lpNorm_add_le hA hN) _
    _ ≤ _ := by
      rw [lpNorm_const_smul, lpNorm_const_smul]
      change lpNorm A 2 volume + ‖2 * L‖ * lpNorm (∑ i : Axis, G i) 2 volume +
        ‖E‖ * lpNorm U 2 volume ≤ _
      rw [Real.norm_of_nonneg hL', Real.norm_of_nonneg hE, hAn, hUn]
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hGbound hL')) le_rfl

private theorem radialMoment_envelope (a t q B L E : ℝ)
    (hL : 0 ≤ L) (hE : 0 ≤ E) (u f : Wave)
    (hf : ∀ k, f k = radialPhase a t q k * u k)
    (hcoeff : ∀ k ∈ tsupport (⇑f), k ≠ 0 ∧
      (∀ i, |radialSlope a t i k| ≤ L) ∧
      |3 * t + 2 * a / ‖k‖| + |(a + t * ‖k‖) ^ 2 - B ^ 2| ≤ E) (k : Space3) :
    ‖radialMoment B f k‖ ≤ momentEnvelope u L E k := by
  by_cases hk : k ∈ tsupport (⇑f)
  · obtain ⟨hn, hi, he⟩ := hcoeff k hk
    refine (radialMoment_bound a t q B u f hf hn).trans ?_
    simp only [momentEnvelope, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      SchwartzMap.lineDerivOp_apply_eq_fderiv, axisDeriv, Finset.mul_sum]
    apply add_le_add (add_le_add le_rfl ?_) (mul_le_mul_of_nonneg_right he (norm_nonneg _))
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hi i) (by norm_num)) (norm_nonneg _)
  · rw [radialMoment_zero_off_tsupport B f hk, norm_zero]
    simp only [momentEnvelope, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    positivity

/-- Uniform one-leg exterior estimate from the radial coefficients and the
unphased wave's comoving L² derivatives. -/
theorem exteriorAmplitude_le_derivatives (a t q B L E : ℝ)
    (hB : B ^ 2 < 16) (hL : 0 ≤ L) (hE : 0 ≤ E) (u f : Wave)
    (hf : ∀ k, f k = radialPhase a t q k * u k)
    (hcoeff : ∀ k ∈ tsupport (⇑f), k ≠ 0 ∧
      (∀ i, |radialSlope a t i k| ≤ L) ∧
      |3 * t + 2 * a / ‖k‖| + |(a + t * ‖k‖) ^ 2 - B ^ 2| ≤ E) :
    ‖exteriorAmplitude (f.toLp 2)‖ ≤
      (‖(Δ u).toLp 2‖ + 2 * L * (∑ i : Axis, ‖(∂_{axis i} u).toLp 2‖) + E * ‖u.toLp 2‖) /
        (16 - B ^ 2) := by
  refine (exteriorAmplitude_le_radialMoment hB f).trans
    (div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr hB.le))
  have hM := lpNorm_mono_real (momentEnvelope_memLp u L E)
    (radialMoment_envelope a t q B L E hL hE u f hf hcoeff)
  have hLp := wave_lpNorm (radialMoment B f)
  exact hLp.ge.trans (hM.trans (momentEnvelope_lpNorm u L E hL hE))

/-- Uniform error in the zeroth-order term on the comoving hard band. -/
def shellMomentError (b R μ ε D : ℝ) : ℝ :=
  |b| ^ 2 * ε * (D + |μ|) + (|b| + 25 * |b| * D) / R ^ 2

private theorem hardBand_phase_coefficients (b c R μ ε D : ℝ) (hR : 0 < R)
    (hε : 0 ≤ ε) (hD : 0 ≤ D) {k : Space3} (hk : k ∈ hardBand R)
    (hShell : |(c + ‖k‖ / R) / R - μ| ≤ ε) (hEnergy : |(c + ‖k‖ / R) / R| ≤ D) :
    let a := b * c / R
    let t := b / R ^ 2
    k ≠ 0 ∧ (∀ i, |radialSlope a t i k| ≤ |b| * D) ∧
      |3 * t + 2 * a / ‖k‖| + |(a + t * ‖k‖) ^ 2 - (b * μ) ^ 2| ≤
        shellMomentError b R μ ε D := by
  let a := b * c / R
  let t := b / R ^ 2
  let d := (c + ‖k‖ / R) / R
  have hk₀ : 0 < ‖k‖ := (mul_pos (by norm_num) (pow_pos hR 2)).trans_le hk.1
  have hSlope : a + t * ‖k‖ = b * d := by
    dsimp [a, t, d]
    ring
  have hBd : |b * d| ≤ |b| * D := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hEnergy (abs_nonneg _)
  change k ≠ 0 ∧ (∀ i, |radialSlope a t i k| ≤ |b| * D) ∧ _
  refine ⟨norm_pos_iff.mp hk₀, fun i => ?_, ?_⟩
  · have he : radialSlope a t i k = (a + t * ‖k‖) * (k i / ‖k‖) := by
      unfold radialSlope
      field_simp
    have hunit : |k i / ‖k‖| ≤ 1 := by
      rw [abs_div, abs_of_nonneg hk₀.le, div_le_iff₀ hk₀, one_mul]
      have hcoord : ‖(k.ofLp i)‖ ≤ ‖k‖ := PiLp.norm_apply_le (p := 2) k i
      simpa only [Real.norm_eq_abs] using hcoord
    rw [he, hSlope, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hunit).trans hBd
  have hCurv : |3 * t + 2 * a / ‖k‖| ≤ (|b| + 25 * |b| * D) / R ^ 2 := by
    have he : 3 * t + 2 * a / ‖k‖ = t + 2 * (a + t * ‖k‖) / ‖k‖ := by
      field_simp
      ring
    have hρ : (‖k‖)⁻¹ ≤ 12.5 / R ^ 2 := by
      rw [inv_eq_one_div, div_le_div_iff₀ hk₀ (pow_pos hR 2), one_mul]
      linarith [mul_le_mul_of_nonneg_left hk.1 (by norm_num : 0 ≤ (12.5 : ℝ))]
    rw [he, hSlope]
    calc
      _ ≤ |t| + |2 * (b * d) / ‖k‖| := abs_add_le _ _
      _ = |b| / R ^ 2 + 2 * |b * d| * ‖k‖⁻¹ := by
        simp [t, abs_mul, abs_of_nonneg hk₀.le, div_eq_mul_inv]
      _ ≤ |b| / R ^ 2 + 2 * (|b| * D) * (12.5 / R ^ 2) := by
        exact add_le_add le_rfl (mul_le_mul (mul_le_mul_of_nonneg_left hBd (by norm_num))
          hρ (inv_nonneg.mpr hk₀.le) (by positivity))
      _ = _ := by ring
  have hMismatch : |(a + t * ‖k‖) ^ 2 - (b * μ) ^ 2| ≤ |b| ^ 2 * ε * (D + |μ|) := by
    rw [hSlope, show (b * d) ^ 2 - (b * μ) ^ 2 = b ^ 2 * ((d - μ) * (d + μ)) by ring,
      abs_mul, abs_mul, show |b ^ 2| = |b| ^ 2 by rw [abs_of_nonneg (sq_nonneg b), sq_abs]]
    have hsum := (abs_add_le d μ).trans (add_le_add_left hEnergy _)
    calc
      _ ≤ |b| ^ 2 * (ε * (D + |μ|)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hShell hsum (abs_nonneg _) hε) (sq_nonneg _)
      _ = _ := by ring
  unfold shellMomentError
  linarith

/-- One-leg exterior estimate for the literal hard phase. The relative shell
width is `ε` and the energy ratio is bounded by `D`. At fixed phase and
strict collar the right side tends to zero if the unphased comoving first
and second derivative norms and the relative shell width tend to zero, and
the wave norm and energy ratio stay bounded. -/
theorem hardPhase_exterior_bound (b c R μ ε D : ℝ) (hR : 0 < R)
    (hε : 0 ≤ ε) (hD : 0 ≤ D) (hB : (b * μ) ^ 2 < 16) (u f : Wave)
    (hf : ∀ k, f k = hardPhase b c R k * u k)
    (hBand : tsupport (⇑f) ⊆ hardBand R)
    (hShell : ∀ k ∈ tsupport (⇑f), |(c + ‖k‖ / R) / R - μ| ≤ ε)
    (hEnergy : ∀ k ∈ tsupport (⇑f), |(c + ‖k‖ / R) / R| ≤ D) :
    ‖exteriorAmplitude (f.toLp 2)‖ ≤
      (‖(Δ u).toLp 2‖ + 2 * (|b| * D) * (∑ i : Axis, ‖(∂_{axis i} u).toLp 2‖) +
        shellMomentError b R μ ε D * ‖u.toLp 2‖) / (16 - (b * μ) ^ 2) := by
  apply exteriorAmplitude_le_derivatives (b * c / R) (b / R ^ 2) (b * c ^ 2 / 2)
    (b * μ) (|b| * D) (shellMomentError b R μ ε D) hB (by positivity)
    (by unfold shellMomentError; positivity) u f
  · intro k
    rw [← hardPhase_eq_radialPhase]
    exact hf k
  · intro k hk
    exact hardBand_phase_coefficients b c R μ ε D hR hε hD
      (hBand hk) (hShell k hk) (hEnergy k hk)

/-- The squared exterior amplitude is the quadratic form of the exact
untapered exterior generator. -/
theorem exterior_quadratic (f : FourierLp) :
    ⟪f, exterior f⟫_ℂ = ((‖exteriorAmplitude f‖ ^ 2 : ℝ) : ℂ) := by
  let G : FourierLp →L[ℂ] FourierLp := exterior
  change ⟪f, G f⟫_ℂ = _
  let hm := exterior_measurable cutoff_measurable
  let hb := exterior_bound cutoff_Icc
  have he : G f = inverseAngular.adjoint (multiply hm hb (inverseAngular f)) := rfl
  calc
    _ = ⟪exteriorAmplitude f, exteriorAmplitude f⟫_ℂ := by
      rw [he, ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [exteriorAmplitude_ae f, multiply_ae hm hb (inverseAngular f)] with x hAmp hMul
      change ⟪inverseAngular f x, multiply hm hb (inverseAngular f) x⟫_ℂ =
        ⟪exteriorAmplitude f x, exteriorAmplitude f x⟫_ℂ
      rw [hAmp, hMul]
      simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal, Complex.ofReal_pow]
      ring
    _ = _ := calc
      ⟪exteriorAmplitude f, exteriorAmplitude f⟫_ℂ =
        ((‖exteriorAmplitude f‖ : ℝ) : ℂ) ^ 2 :=
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (E := FourierLp) (exteriorAmplitude f)
      _ = _ := (Complex.ofReal_pow _ _).symm

/-- On the sharp band the taper fixes the one-leg wave. -/
theorem beta_fixes_wave_of_support {R : ℝ} (hR : 0 < R) (f : Wave)
    (hSupport : tsupport (⇑f) ⊆ hardBand R) : beta R (f.toLp 2) = f.toLp 2 := by
  apply Lp.ext
  filter_upwards [beta_ae R (f.toLp 2), f.coeFn_toLp 2 volume] with k hb hf
  change beta R (f.toLp 2) k = (f.toLp 2 volume) k
  rw [hb, hf]
  by_cases hk : k ∈ hardBand R
  · simp [taper_one_on_band hR hk]
  · have hz : f k = 0 := by
      by_contra hne
      exact hk (hSupport (subset_closure (s := Function.support (⇑f)) hne))
    simp [hz]

theorem oneBodyExterior_quadratic_of_support {R : ℝ} (hR : 0 < R) (f : Wave)
    (hSupport : tsupport (⇑f) ⊆ hardBand R) :
    ⟪f.toLp 2, oneBodyExterior R (f.toLp 2)⟫_ℂ = ((‖exteriorAmplitude (f.toLp 2)‖ ^ 2 : ℝ) : ℂ) := by
  let v : FourierLp := f.toLp 2
  let G : FourierLp →L[ℂ] FourierLp := exterior
  have hfix : beta R v = v := beta_fixes_wave_of_support hR f hSupport
  have hsa : (beta R).adjoint = beta R := (beta_selfAdjoint R).star_eq
  change ⟪v, beta R (G (beta R v))⟫_ℂ = _
  rw [hfix, ← hsa, ContinuousLinearMap.adjoint_inner_right, hfix]
  exact exterior_quadratic v

/-- Multiplying a Schwartz hard-band leg by the literal phase again gives
a Schwartz hard-band leg, with no loss of its support restriction. -/
theorem exists_hardPhase_wave (b c R : ℝ) (hR : 0 < R) (u : Wave)
    (hBand : tsupport (⇑u) ⊆ hardBand R) :
    ∃ f : Wave, (∀ k, f k = hardPhase b c R k * u k) ∧ tsupport (⇑f) ⊆ tsupport (⇑u) := by
  let f := fun k => hardPhase b c R k * u k
  have hs : tsupport f ⊆ tsupport (⇑u) := tsupport_mul_subset_right
  have hc : HasCompactSupport f := by
    apply (isCompact_closedBall (0 : Space3) (0.17 * R ^ 2)).of_isClosed_subset (isClosed_tsupport _)
    intro k hk
    simpa only [Metric.mem_closedBall, dist_zero_right] using (hBand (hs hk)).2
  have hf : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]
    intro k
    by_cases hk : k = 0
    · subst k
      have hn : (0 : Space3) ∉ tsupport f := by
        intro h
        have ht := (hBand (hs h)).1
        rw [norm_zero] at ht
        exact not_le_of_gt (mul_pos (by norm_num) (pow_pos hR 2)) ht
      have he : f =ᶠ[𝓝 (0 : Space3)] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hn] with y hy
        by_contra hne
        exact hy (subset_closure (s := Function.support f) hne)
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq he
    · have hNorm : ContDiffAt ℝ ∞ (fun y : Space3 => ‖y‖) k := contDiffAt_norm ℝ hk
      have hφ : ContDiffAt ℝ ∞ (fun y : Space3 => b * (c + ‖y‖ / R) ^ 2 / 2) k :=
        (contDiffAt_const.mul ((contDiffAt_const.add (hNorm.div_const R)).pow 2)).div_const 2
      have hcφ : ContDiffAt ℝ ∞
          (fun y : Space3 => (↑((b * (c + ‖y‖ / R) ^ 2 / 2) : ℝ) : ℂ)) k :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp k hφ
      have hP : ContDiffAt ℝ ∞ (hardPhase b c R) k := (contDiffAt_const.mul hcφ).cexp
      exact hP.mul (u.smooth (⊤ : ℕ∞)).contDiffAt
  exact ⟨hc.toSchwartzMap hf, fun _ => rfl, hs⟩

end QG.Scalar.Binding.PressureHardPhase
