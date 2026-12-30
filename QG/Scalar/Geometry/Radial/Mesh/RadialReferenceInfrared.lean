import QG.Scalar.Geometry.Radial.Mesh.RadialMeshInfraredBound
import QG.Scalar.Geometry.Dirichlet.Plancherel
import QG.Scalar.Geometry.Dirichlet.SpatialSpeed

/-! The actual continuation's physical decay controls its native infrared edge. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology FourierTransform ComplexConjugate InnerProductSpace

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Canonical.BH.RegularFlow
open QG.ScalarModel.BH (Schedule active r units decay)
open private angularRep angularUnit angularUnit_pos angularFactor inverseReal_eq_angularInv
  from QG.Scalar.Geometry.Dirichlet.Plancherel
open private spectralMultiplier spectralMultiplier_ae weightedSpectrum_measurable
  weightedSpectrum_ae spatialWeight_measurable positionWeight_bound velocityWeight_bound
  from QG.Scalar.Geometry.Dirichlet.Plancherel
open private sum_fluxWeight_axis from QG.Scalar.Geometry.Dirichlet.SpatialSpeed
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

private theorem fourier_ae_eq_Lp {f : Space3 → ℂ} (hf : Integrable f)
    (h₂ : MemLp f 2 volume) :
    (𝓕 f) =ᵐ[volume] ((𝓕 (h₂.toLp f) : FourierLp) : Space3 → ℂ) := by
  let F : FourierLp := 𝓕 (h₂.toLp f)
  have hc : Continuous (𝓕 f) := by
    rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr hf)]
    exact BoundedContinuousFunction.continuous _
  apply ae_eq_of_integral_contDiff_smul_eq hc.locallyIntegrable
    ((Lp.memLp F).locallyIntegrable (by norm_num))
  intro φ hφ hc
  let Ψ := (hc.comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hφ)
  change (∫ x, Ψ x * 𝓕 f x) = ∫ x, Ψ x * F x
  have hcont : Continuous (fun z : Space3 × Space3 => (innerₗ Space3) z.1 z.2) := by
    change Continuous (fun z : Space3 × Space3 => ⟪z.1, z.2⟫_ℝ)
    fun_prop
  have hflip : (innerₗ Space3).flip = innerₗ Space3 := by
    ext x y
    exact real_inner_comm x y
  have hs := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (μ := volume) (ν := volume) Real.continuous_fourierChar hcont hf Ψ.integrable
  rw [hflip] at hs
  change (∫ x, 𝓕 f x • Ψ x) = ∫ k, f k • 𝓕 (⇑Ψ) k at hs
  calc
    _ = ∫ k, (𝓕 Ψ) k * f k := by
      simpa only [smul_eq_mul, mul_comm, SchwartzMap.fourier_coe] using hs
    _ = ∫ k, (𝓕 Ψ) k * h₂.toLp f k :=
      integral_congr_ae (h₂.coeFn_toLp.symm.mono fun k hk => congrArg ((𝓕 Ψ) k * ·) hk)
    _ = ∫ x, Ψ x * F x := by
      have he := congrArg (fun T : TemperedDistribution Space3 ℂ => T Ψ)
        (Lp.fourier_toTemperedDistribution_eq (h₂.toLp f))
      simpa only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
        smul_eq_mul, F] using he

private theorem real_inverse_symmetry {f : Space3 → ℂ}
    (hf : ∀ k, conj (f (-k)) = f k) (x : Space3) :
    conj (𝓕⁻ f x) = 𝓕⁻ f x := by
  rw [Real.fourierInv_eq', ← integral_conj, ← integral_neg_eq_self _ volume]
  apply integral_congr_ae
  exact .of_forall fun k => by
    simp only [smul_eq_mul, map_mul, hf, inner_neg_left, ← Complex.exp_conj,
      Complex.ofReal_mul, Complex.ofReal_neg, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
      mul_neg, neg_mul, neg_neg]

private def physicalForward (u : Space3 → ℝ) (k : Space3) : ℂ :=
  (angularFactor⁻¹ * (angularUnit ^ 3)⁻¹) •
    (𝓕 (fun x => (u x : ℂ)) (angularUnit⁻¹ • k))

private theorem spectrum_eq_physicalForward {f : Space3 → ℂ}
    (h₁ : Integrable f) (h₂ : MemLp f 2 volume)
    (hf : ∀ k, conj (f (-k)) = f k) (hPhys : Integrable (inverseReal f)) :
    f =ᵐ[volume] physicalForward (inverseReal f) := by
  have hFactor : 0 < angularFactor := Real.rpow_pos_of_pos angularUnit_pos _
  let G : Space3 → ℂ := 𝓕⁻ f
  have hReal (x : Space3) : ((G x).re : ℂ) = G x := by
    have hi := congrArg Complex.im (real_inverse_symmetry hf x)
    rw [Complex.conj_im] at hi
    apply Complex.ext <;> simp [show (G x).im = 0 by dsimp [G]; linarith]
  have hFormula (x : Space3) : G x = angularFactor⁻¹ • (inverseReal f (angularUnit • x) : ℂ) := by
    rw [inverseReal_eq_angularInv, angularRep, inv_smul_smul₀ angularUnit_pos.ne',
      Complex.smul_re, smul_eq_mul, Complex.ofReal_mul, hReal, ← Complex.real_smul,
      smul_smul, inv_mul_cancel₀ hFactor.ne', one_smul]
  have hPhysComplex : Integrable (fun x => (inverseReal f x : ℂ)) :=
    Complex.ofRealCLM.integrable_comp hPhys
  have hG : Integrable G := by
    have h := (hPhysComplex.comp_smul angularUnit_pos.ne').smul angularFactor⁻¹
    exact h.congr (.of_forall fun x => (hFormula x).symm)
  have hGae : G =ᵐ[volume] (⇑(𝓕⁻ (h₂.toLp f) : FourierLp)) :=
    QG.Geometry.fourierInv_ae_eq_Lp h₁ h₂
  have hG₂ : MemLp G 2 volume := (memLp_congr_ae hGae).2 (Lp.memLp _)
  have heq : hG₂.toLp G = (𝓕⁻ (h₂.toLp f) : FourierLp) :=
    Lp.ext (hG₂.coeFn_toLp.trans hGae)
  have hId := fourier_ae_eq_Lp hG hG₂
  have hInv : (𝓕 (𝓕⁻ (h₂.toLp f) : FourierLp) : FourierLp) = h₂.toLp f :=
    (Lp.fourierTransformₗᵢ Space3 ℂ).apply_symm_apply _
  rw [heq, hInv] at hId
  filter_upwards [hId, h₂.coeFn_toLp] with k hk hfk
  rw [← hfk, ← hk]
  rw [Real.fourier_eq', physicalForward, Real.fourier_eq', ← smul_smul]
  let H (x : Space3) : ℂ :=
    Complex.exp ((-2 * Real.pi * ⟪x, angularUnit⁻¹ • k⟫_ℝ : ℝ) * Complex.I) •
      (inverseReal f x : ℂ)
  have hInt := Measure.integral_comp_smul_of_nonneg
    (volume : Measure Space3) H angularUnit (hR := angularUnit_pos.le)
  rw [finrank_euclideanSpace, Fintype.card_fin] at hInt
  rw [← hInt, ← integral_smul]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  dsimp only
  rw [hFormula, smul_comm]
  simp only [H, real_inner_smul_left, real_inner_smul_right]
  rw [← mul_assoc angularUnit⁻¹ angularUnit, inv_mul_cancel₀ angularUnit_pos.ne', one_mul]

private theorem physicalForward_bound {u : Space3 → ℝ} :
    ∃ C ≥ (0 : ℝ), ∀ k, ‖physicalForward u k‖ ≤ C := by
  let c := angularFactor⁻¹ * (angularUnit ^ 3)⁻¹
  refine ⟨‖c‖ * ∫ x, ‖(u x : ℂ)‖, by positivity, fun k => ?_⟩
  rw [physicalForward, norm_smul]
  exact mul_le_mul_of_nonneg_left
    (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _) (norm_nonneg _)

private theorem continuation_decay_integrable {y : Amp} {B₀ B₁ : ℝ}
    (hy : SmoothEnergy y) (h₀ : decay y 0 B₀) (h₁ : decay y 1 B₁) :
    Integrable (velocity y sc) ∧
      ∀ i : Axis, Integrable (spatialDerivative (position y sc) [i]) := by
  let weight (x : Space3) := (ScalarModel.bracket x ^ 4)⁻¹
  have hWeight : Integrable weight := by
    have h := integrable_rpow_neg_one_add_norm_sq (E := Space3) (μ := volume) (r := 4)
      (by norm_num [Space3])
    refine h.congr (.of_forall fun x => ?_)
    simp only [show -(4 : ℝ) / 2 = -(2 : ℝ) by norm_num,
      Real.rpow_neg (by positivity : 0 ≤ 1 + ‖x‖ ^ 2), Real.rpow_two, weight, ScalarModel.bracket]
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by positivity)]
  have hb (x : Space3) : 0 < ScalarModel.bracket x ^ 4 := by unfold ScalarModel.bracket; positivity
  have hv := velocityDerivative_l2_xNorm_two ([] : List Axis) (by decide) hy sc
  have hi (i : Axis) := positionDerivative_l2_xNorm_two ([i] : List Axis) (by simp)
    (by simp) hy sc
  refine ⟨(hWeight.const_mul B₀).mono' ?_ ?_, fun i =>
    (hWeight.const_mul B₁).mono' (hi i).1.aestronglyMeasurable ?_⟩
  · simpa [spatialDerivative] using hv.1.aestronglyMeasurable
  · exact .of_forall fun x => by
      have hx := h₀ x [] rfl
      simp only [spatialDerivative, List.foldr_nil, add_zero] at hx
      rw [Real.norm_eq_abs, show B₀ * weight x = B₀ / ScalarModel.bracket x ^ 4 by rfl]
      exact (le_div_iff₀ (hb x)).2 ((le_add_of_nonneg_left
        (mul_nonneg (abs_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _))).trans hx)
  · exact .of_forall fun x => by
      have hx := h₁ x [i] rfl
      rw [Real.norm_eq_abs, show B₁ * weight x = B₁ / ScalarModel.bracket x ^ 4 by rfl]
      exact (le_div_iff₀ (hb x)).2 ((le_add_of_nonneg_right
        (mul_nonneg (abs_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _))).trans hx)

private theorem spectrum_memLp {w : Space3 → ℂ} {y : Amp} (hy : X 2 y)
    (hw : Measurable w) (hb : ∀ k, ‖energyFourierWeight 2 w k‖ ≤ 1) (sign : ℝ) :
    MemLp (fun k => w k * (y k sc + sign • realMate y k sc)) 2 volume := by
  let F := spectralMultiplier (weightedSpectrum_measurable 2 hw) hb
    (fourierSlot sign sc (coordinates 2 y))
  have he : ⇑F =ᵐ[volume] fun k => w k * (y k sc + sign • realMate y k sc) :=
    (spectralMultiplier_ae _ _ _).trans (weightedSpectrum_ae hy sign sc)
  exact (memLp_congr_ae he).mp (Lp.memLp F)

private def momentumSpectrum (y : Amp) (k : Space3) : ℂ :=
  velocityFourierWeight k * (y k sc + (-1 : ℝ) • realMate y k sc)

private def gradientSpectrum (y : Amp) (i : Axis) (k : Space3) : ℂ :=
  spatialWeight [i] positionFourierWeight k * (y k sc + (1 : ℝ) • realMate y k sc)

private theorem momentum_spectrum_eq_physicalForward {y : Amp} (hy : SmoothEnergy y)
    (hPhys : Integrable (velocity y sc)) :
    momentumSpectrum y =ᵐ[volume] physicalForward (velocity y sc) := by
  obtain ⟨hw, he⟩ := velocityDerivative_spectrum (m := 2) (a := []) (by decide) hy sc
  change velocity y sc = inverseReal (momentumSpectrum y) at he
  change MemLp (energyFourierWeight 2 velocityFourierWeight) 2 volume at hw
  rw [he]
  refine spectrum_eq_physicalForward (spectrum_integrable (hy 2) hw (-1) sc)
    (spectrum_memLp (hy 2) measurable_const (velocityWeight_bound (a := []) (by decide)) (-1))
    (fun k => ?_) (he ▸ hPhys)
  simp only [momentumSpectrum, velocityFourierWeight, realMate, neg_neg, neg_one_smul,
    map_mul, map_div₀, map_neg, map_add, Complex.conj_I, Complex.conj_ofReal, Complex.conj_conj]
  ring

private theorem gradient_spectrum_eq_physicalForward {y : Amp} (hy : SmoothEnergy y) (i : Axis)
    (hPhys : Integrable (spatialDerivative (position y sc) [i])) :
    gradientSpectrum y i =ᵐ[volume] physicalForward (spatialDerivative (position y sc) [i]) := by
  obtain ⟨hw, he⟩ := positionDerivative_spectrum (m := 3) (a := [i]) (by simp) hy sc
  change spatialDerivative (position y sc) [i] = inverseReal (gradientSpectrum y i) at he
  have hm : Measurable positionFourierWeight := by unfold positionFourierWeight; fun_prop
  rw [he]
  refine spectrum_eq_physicalForward (spectrum_integrable (hy 3) hw 1 sc)
    (spectrum_memLp (hy 2) (spatialWeight_measurable [i] hm)
      (positionWeight_bound (a := [i]) (by simp) (by simp)) 1) (fun k => ?_) (he ▸ hPhys)
  simp only [gradientSpectrum, spatialWeight, List.foldr_cons, List.foldr_nil, derivWeight,
    positionFourierWeight, realMate, one_smul, neg_neg, map_mul, map_add, map_inv₀,
    PiLp.neg_apply, Complex.ofReal_neg, Complex.conj_I, Complex.conj_ofReal,
    Complex.conj_conj, norm_neg, map_neg]
  ring

private theorem energy_eq_spectra (y : Amp) (k : Space3) (hk : 0 < ‖k‖) :
    y k sc =
      (Complex.I / (Real.sqrt 2 : ℂ)) *
        (momentumSpectrum y k -
          ∑ i : Axis, (QG.Scalar.Geometry.Dirichlet.fluxWeight i k : ℂ) *
            gradientSpectrum y i k) := by
  have hs : (∑ i : Axis, (QG.Scalar.Geometry.Dirichlet.fluxWeight i k : ℂ) * (k i : ℂ)) =
      (‖k‖ : ℂ) := by
    exact_mod_cast sum_fluxWeight_axis k
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [show (∑ i : Axis, (QG.Scalar.Geometry.Dirichlet.fluxWeight i k : ℂ) *
      gradientSpectrum y i k) =
        (∑ i : Axis, (QG.Scalar.Geometry.Dirichlet.fluxWeight i k : ℂ) * (k i : ℂ)) *
          (Complex.I * positionFourierWeight k * (y k sc + realMate y k sc)) by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [gradientSpectrum, spatialWeight, List.foldr_cons, List.foldr_nil, derivWeight, one_smul]
    ring, hs]
  simp only [momentumSpectrum, positionFourierWeight, velocityFourierWeight,
    Complex.ofReal_mul, neg_one_smul]
  field_simp [Complex.ofReal_ne_zero.mpr hk.ne', Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  rw [Complex.I_sq, hsq]
  ring

private theorem scalar_energy_bounded_of_decay {y : Amp} {B₀ B₁ : ℝ}
    (hy : SmoothEnergy y) (h₀ : decay y 0 B₀) (h₁ : decay y 1 B₁) :
    ∃ C ≥ (0 : ℝ), ∀ᵐ k ∂(volume : Measure Space3), ‖y k sc‖ ≤ C := by
  obtain ⟨hv, hg⟩ := continuation_decay_integrable hy h₀ h₁
  have hV := momentum_spectrum_eq_physicalForward hy hv
  have hG (i : Axis) := gradient_spectrum_eq_physicalForward hy i (hg i)
  obtain ⟨C₀, hC₀, hb⟩ := physicalForward_bound (u := velocity y sc)
  choose C hC hB using fun i => physicalForward_bound
    (u := spatialDerivative (position y sc) [i])
  let D := C₀ + ∑ i, C i
  refine ⟨‖Complex.I / (Real.sqrt 2 : ℂ)‖ * D,
    mul_nonneg (norm_nonneg _) (add_nonneg hC₀ (Finset.sum_nonneg fun i _ => hC i)), ?_⟩
  filter_upwards [hV, ae_all_iff.mpr hG, Measure.ae_ne (volume : Measure Space3) (0 : Space3)]
    with k hk hgrad hne
  rw [energy_eq_spectra y k (norm_pos_iff.mpr hne), norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hk ▸ hb k) ?_)) (norm_nonneg _)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [hgrad i, norm_mul, Complex.norm_real, QG.Scalar.Geometry.Dirichlet.fluxWeight, Real.norm_eq_abs, abs_div,
    abs_of_nonneg (norm_nonneg _)]
  have hcoord : |k i| ≤ ‖k‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le k i
  have hwt : |k i| / ‖k‖ ≤ 1 := (div_le_iff₀ (norm_pos_iff.mpr hne)).2 (by simpa using hcoord)
  exact (mul_le_of_le_one_left (norm_nonneg _) hwt).trans (hB i k)

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The native scalar Fourier bound on every active dyad at one selected
continuation date. The Lebesgue-a.e. envelope costs no logarithm. -/
theorem continuation_active_native_infrared_envelope (A : Continuation g J) (t : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ R j, active R j →
      ∀ᵐ k ∂(volume : Measure Space3), 0 < ‖k‖ →
        ‖native R j (A.y t) k sc‖ ≤ C / Real.sqrt ‖k‖ := by
  obtain ⟨_, _, B₀, h₀⟩ := A.stationary {t} isCompact_singleton 0
  obtain ⟨_, _, B₁, h₁⟩ := A.stationary {t} isCompact_singleton 1
  obtain ⟨C, hC, he⟩ := scalar_energy_bounded_of_decay (A.lift t).2.1
    (h₀ t (by simp)).1 (h₁ t (by simp)).1
  have hh : 0 < units.hbar := units.quantum
  refine ⟨(16 * C) / Real.sqrt units.hbar, by positivity, fun R j hR => ?_⟩
  let L := R / r j
  have hL := active_ratio R j hR
  have hL₀ : 0 < L := lt_of_lt_of_le (by norm_num) hL.1
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL₀.ne'
  filter_upwards [hq.ae he] with k hk hk₀
  have hsq : (Real.sqrt L : ℝ) * Real.sqrt L = L := Real.mul_self_sqrt hL₀.le
  have heq (x : ℝ) (hx : 0 < x) :
      L * L ^ (3 / 2 : ℝ) * (Real.sqrt (units.hbar * (L * x)))⁻¹ =
        L ^ 2 / (Real.sqrt units.hbar * Real.sqrt x) := by
    rw [show (3 / 2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hL₀, Real.rpow_one,
      ← Real.sqrt_eq_rpow, Real.sqrt_mul hh.le, Real.sqrt_mul hL₀.le]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hL₀), ne_of_gt (Real.sqrt_pos.mpr hh),
      ne_of_gt (Real.sqrt_pos.mpr hx)]
  change ‖(L • (dilate L (toAmp units (A.y t)) k sc))‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg hL₀.le]
  change L * ‖(L ^ (3 / 2 : ℝ) : ℝ) *
    ((Real.sqrt (units.hbar * ‖L • k‖))⁻¹ • A.y t (L • k) sc)‖ ≤ _
  rw [norm_mul, norm_smul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hL₀.le _),
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    Real.norm_of_nonneg hL₀.le, ← mul_assoc, ← mul_assoc, heq ‖k‖ hk₀]
  have hL₂ : L ^ 2 ≤ 16 := (pow_le_pow_left₀ hL₀.le hL.2 2).trans_eq (by norm_num)
  calc
    _ ≤ (16 / (Real.sqrt units.hbar * Real.sqrt ‖k‖)) * C := by gcongr
    _ = _ := by ring

/-- Moving-width error for the native reference. Only the stage's
localized Parseval and moment bounds and the width lower bound remain. -/
theorem continuation_active_native_stage_moment_moving_halfWidth
    (A : Continuation g J) (t : ℝ) {s : Schedule} (S : ∀ j, Stage s j)
    (radius width : ℕ → ℝ → ℝ) {c C₁ : ℝ}
    (hc : 0 < c) (hC₁ : 0 ≤ C₁)
    {p q order growth : ℕ} (hpq : q < p) (hPower : p + growth ≤ 32 * order)
    (hWidth : ∀ᶠ j in atTop, ∀ R, active R j → c / s.band j ^ q ≤ width j R)
    (hMoments : ∀ᶠ j in atTop, ∀ R, active R j →
      ∀ a ∈ Metric.closedBall (0 : Space3) (radius j R),
        ∃ M : ScalarLogAngularMesh (S j) (DS.translate a (native R j (A.y t))) order,
          M.momentNorm ≤ C₁ * s.band j ^ growth) :
    ∀ᶠ R in atTop, ∀ j, active R j → ∀ a ∈ Metric.closedBall (0 : Space3) (radius j R),
      lpNorm (fun k => (S j).project (DS.translate a (native R j (A.y t))) k sc -
        DS.translate a (native R j (A.y t)) k sc) 2 volume ≤ width j R / 2 := by
  obtain ⟨C, hC, hE⟩ := continuation_active_native_infrared_envelope A t
  refine continuation_active_native_pointwise_moment_moving_halfWidth A t S radius width
    hc hC hC₁ hpq hPower hWidth (.of_forall fun j R hR => ?_) hMoments
  filter_upwards [hE R j hR] with k hk hpos _
  exact (hk hpos).trans (div_le_div_of_nonneg_right
    (by nlinarith [mul_nonneg hC (abs_nonneg (Real.log ‖k‖))]) (Real.sqrt_nonneg _))

end QG.Scalar.Geometry
