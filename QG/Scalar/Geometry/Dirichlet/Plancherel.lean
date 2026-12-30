import QG.Scalar.Geometry.Dirichlet.Fourier
import QG.Geometry.Constraints.SignMultiplier
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Physical L² and L³ bounds in the angular-frequency normalization. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal FourierTransform InnerProductSpace Classical

namespace QG.Scalar.Geometry

open ScalarModel QG.Canonical.BH.RegularFlow

abbrev PhysicalL2 := Lp ℝ 2 (volume : Measure Space3)

private def angularUnit : ℝ := 2 * Real.pi
private theorem angularUnit_pos : 0 < angularUnit := by unfold angularUnit; positivity

private def angularFactor : ℝ := angularUnit ^ (-3 / 2 : ℝ)

private theorem angularFactor_sq :
    angularFactor ^ 2 * angularUnit ^ 3 = 1 := by
  unfold angularFactor
  rw [← Real.rpow_mul_natCast angularUnit_pos.le, show (-3 / 2 : ℝ) * ↑(2 : ℕ) = -↑(3 : ℕ) by norm_num,
    Real.rpow_neg angularUnit_pos.le, Real.rpow_natCast,
    inv_mul_cancel₀ (pow_ne_zero _ angularUnit_pos.ne')]

private def angularRep (f : Space3 → ℂ) (x : Space3) : ℂ :=
  angularFactor • f (angularUnit⁻¹ • x)

private theorem angularRep_qmp :
    Measure.QuasiMeasurePreserving (fun x : Space3 => angularUnit⁻¹ • x) volume volume :=
  Measure.quasiMeasurePreserving_smul volume (inv_ne_zero angularUnit_pos.ne')

private theorem angularRep_memLp {f : Space3 → ℂ} (hf : MemLp f 2 volume) :
    MemLp (angularRep f) 2 volume := by
  have hm : AEStronglyMeasurable (angularRep f) volume :=
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving angularRep_qmp).const_smul angularFactor
  apply (memLp_norm_iff hm).mp
  apply (memLp_two_iff_integrable_sq hm.norm).2
  have hi := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable.norm).1 hf.norm
  have hscale := hi.comp_smul (inv_ne_zero angularUnit_pos.ne')
  simpa only [angularRep, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] using hscale.const_mul (angularFactor ^ 2)

private theorem toLp_norm_sq {E : Type*} [NormedAddCommGroup E] {f : Space3 → E} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [Lp.norm_toLp, ← lpNorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable]
  norm_num
  rw [← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

private theorem angularRep_norm {f : Space3 → ℂ} (hf : MemLp f 2 volume) :
    ‖(angularRep_memLp hf).toLp (angularRep f)‖ = ‖hf.toLp f‖ := by
  have he : ‖(angularRep_memLp hf).toLp (angularRep f)‖ ^ 2 = ‖hf.toLp f‖ ^ 2 := by
    rw [toLp_norm_sq, toLp_norm_sq]
    simp only [angularRep, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, integral_const_mul]
    rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun x => ‖f x‖ ^ 2) angularUnit_pos.le, smul_eq_mul,
      finrank_euclideanSpace, Fintype.card_fin, ← mul_assoc, angularFactor_sq, one_mul]
  nlinarith [norm_nonneg ((angularRep_memLp hf).toLp (angularRep f)), norm_nonneg (hf.toLp f)]

private def angularScaleLp : FourierLp →L[ℝ] FourierLp := by
  let L : FourierLp →ₗ[ℝ] FourierLp := {
    toFun := fun f => (angularRep_memLp (Lp.memLp f)).toLp (angularRep f)
    map_add' := fun f g => by
      apply Lp.ext
      filter_upwards [(angularRep_memLp (Lp.memLp (f + g))).coeFn_toLp,
        Lp.coeFn_add ((angularRep_memLp (Lp.memLp f)).toLp (angularRep f))
          ((angularRep_memLp (Lp.memLp g)).toLp (angularRep g)),
        (angularRep_memLp (Lp.memLp f)).coeFn_toLp, (angularRep_memLp (Lp.memLp g)).coeFn_toLp,
        angularRep_qmp.ae (Lp.coeFn_add f g)] with x hfg hsum hf hg ha
      rw [hfg, hsum, Pi.add_apply, hf, hg]
      simp only [angularRep, Pi.add_apply, smul_add, ha]
    map_smul' := fun r f => by
      apply Lp.ext
      filter_upwards [(angularRep_memLp (Lp.memLp (r • f))).coeFn_toLp,
        Lp.coeFn_smul r ((angularRep_memLp (Lp.memLp f)).toLp (angularRep f)),
        (angularRep_memLp (Lp.memLp f)).coeFn_toLp,
        angularRep_qmp.ae (Lp.coeFn_smul r f)] with x hrf hsm hf ha
      change _ = (⇑(r • (angularRep_memLp (Lp.memLp f)).toLp (angularRep f))) x
      rw [hrf, hsm, Pi.smul_apply, hf]
      simpa only [angularRep, Pi.smul_apply, ha] using smul_comm angularFactor r (f (angularUnit⁻¹ • x)) }
  refine L.mkContinuous 1 (fun f => ?_)
  change ‖(angularRep_memLp (Lp.memLp f)).toLp (angularRep f)‖ ≤ 1 * ‖f‖
  rw [one_mul, angularRep_norm (Lp.memLp f), Lp.toLp_coeFn f (Lp.memLp f)]

private theorem angularScaleLp_ae (f : FourierLp) : ⇑(angularScaleLp f) =ᵐ[volume] angularRep f :=
  (angularRep_memLp (Lp.memLp f)).coeFn_toLp

private theorem angularScaleLp_norm (f : FourierLp) : ‖angularScaleLp f‖ = ‖f‖ := by
  change ‖(angularRep_memLp (Lp.memLp f)).toLp (angularRep f)‖ = ‖f‖
  rw [angularRep_norm (Lp.memLp f), Lp.toLp_coeFn f (Lp.memLp f)]

private def realInverseAngular : FourierLp →L[ℝ] PhysicalL2 :=
  (Complex.reCLM.compLpL 2 volume) ∘L angularScaleLp ∘L
    ((Lp.fourierTransformₗᵢ Space3 ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ)

private theorem realInverseAngular_ae (f : FourierLp) :
    ⇑(realInverseAngular f) =ᵐ[volume] fun x => (angularRep (⇑(𝓕⁻ f : FourierLp)) x).re := by
  exact (Complex.reCLM.coeFn_compLpL (angularScaleLp (𝓕⁻ f))).trans
    ((angularScaleLp_ae (𝓕⁻ f)).mono fun _ h => congrArg Complex.re h)

private theorem realInverseAngular_norm (f : FourierLp) : ‖realInverseAngular f‖ ≤ ‖f‖ := by
  rw [← (Lp.fourierTransformₗᵢ Space3 ℂ).symm.norm_map f, ← angularScaleLp_norm]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [realInverseAngular_ae f, angularScaleLp_ae (𝓕⁻ f)] with x h₁ h₂
  change ‖realInverseAngular f x‖ ≤ ‖angularScaleLp (𝓕⁻ f) x‖
  rw [h₁, h₂]
  exact Complex.abs_re_le_norm _

private theorem inverseReal_eq_angularInv (f : Space3 → ℂ) (x : Space3) :
    inverseReal f x = (angularRep (𝓕⁻ f) x).re := by
  have he : (∫ k, cis ⟪k, x⟫_ℝ * f k) = 𝓕⁻ f (angularUnit⁻¹ • x) := by
    rw [Real.fourierInv_eq']
    apply integral_congr_ae (Eventually.of_forall fun k => ?_)
    change cis ⟪k, x⟫_ℝ * f k =
      Complex.exp (↑(angularUnit * ⟪k, angularUnit⁻¹ • x⟫_ℝ) * Complex.I) • f k
    rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ angularUnit_pos.ne', one_mul]
    simp [cis, smul_eq_mul, mul_comm Complex.I]
  rw [inverseReal, he]
  simp [angularRep, angularFactor, angularUnit, Complex.real_smul]

private theorem realInverseAngular_toLp_ae {s : Space3 → ℂ} (h₁ : Integrable s) (h₂ : MemLp s 2 volume) :
    ⇑(realInverseAngular (h₂.toLp s)) =ᵐ[volume] inverseReal s := by
  apply (realInverseAngular_ae _).trans
  filter_upwards [angularRep_qmp.ae (QG.Geometry.fourierInv_ae_eq_Lp h₁ h₂)] with x hx
  rw [inverseReal_eq_angularInv]
  simp only [angularRep, hx]

private theorem spatialWeight_norm_le (a : List Axis) (w : Space3 → ℂ) (k : Space3) :
    ‖spatialWeight a w k‖ ≤ ‖k‖ ^ a.length * ‖w k‖ := by
  induction a with
  | nil => simp [spatialWeight]
  | cons i a ih =>
    change ‖derivWeight i (spatialWeight a w) k‖ ≤ _
    simp only [derivWeight, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, List.length_cons, pow_succ']
    exact (mul_le_mul_of_nonneg_left ih (norm_nonneg _)).trans
      (by rw [← mul_assoc]; gcongr; exact PiLp.norm_apply_le _ _)

private theorem spatialWeight_measurable (a : List Axis) {w : Space3 → ℂ} (hw : Measurable w) :
    Measurable (spatialWeight a w) := by
  induction a with
  | nil => exact hw
  | cons i a ih =>
    change Measurable (derivWeight i (spatialWeight a w))
    unfold derivWeight
    fun_prop

private theorem bracket_pos (k : Space3) : 0 < bracket k := by unfold bracket; positivity

private theorem norm_pow_le_bracket_sq (k : Space3) {n : ℕ} (hn : n ≤ 2) :
    ‖k‖ ^ n ≤ bracket k ^ 2 := by
  have hbr : ‖k‖ ≤ bracket k :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hbr₁ : 1 ≤ bracket k := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg ‖k‖))
  exact (pow_le_pow_left₀ (norm_nonneg _) hbr n).trans (pow_le_pow_right₀ hbr₁ hn)

private theorem energyWeight_norm (m : ℕ) (w : Space3 → ℂ) (k : Space3) :
    ‖energyFourierWeight m w k‖ = (bracket k ^ m)⁻¹ * ‖w k‖ := by
  rw [energyFourierWeight, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (bracket_pos k).le _))]

private theorem positionWeight_bound {a : List Axis} (h₁ : 1 ≤ a.length) (h₃ : a.length ≤ 3) (k : Space3) :
    ‖energyFourierWeight 2 (spatialWeight a positionFourierWeight) k‖ ≤ 1 := by
  rw [energyWeight_norm]
  have hi : 0 ≤ (bracket k ^ 2)⁻¹ := by positivity
  refine (mul_le_mul_of_nonneg_left (spatialWeight_norm_le a positionFourierWeight k) hi).trans ?_
  have he : a.length = a.length - 1 + 1 := by omega
  rw [he, pow_succ, positionFourierWeight, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ Real.sqrt 2 * ‖k‖), mul_inv_rev]
  have hk : ‖k‖ * ‖k‖⁻¹ ≤ 1 := by
    by_cases hz : ‖k‖ = 0 <;> simp [hz]
  have hs : (Real.sqrt 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by norm_num [Real.le_sqrt] : 1 ≤ Real.sqrt 2)
  have hp := norm_pow_le_bracket_sq k (n := a.length - 1) (by omega)
  calc
    _ = (bracket k ^ 2)⁻¹ * (‖k‖ ^ (a.length - 1) * (‖k‖ * ‖k‖⁻¹) * (Real.sqrt 2)⁻¹) := by ring
    _ ≤ (bracket k ^ 2)⁻¹ * (bracket k ^ 2 * 1 * 1) := by gcongr
    _ = 1 := by simp [pow_ne_zero _ (bracket_pos k).ne']

private theorem velocityWeight_bound {a : List Axis} (h₂ : a.length ≤ 2) (k : Space3) :
    ‖energyFourierWeight 2 (spatialWeight a velocityFourierWeight) k‖ ≤ 1 := by
  rw [energyWeight_norm]
  have hi : 0 ≤ (bracket k ^ 2)⁻¹ := by positivity
  refine (mul_le_mul_of_nonneg_left (spatialWeight_norm_le a velocityFourierWeight k) hi).trans ?_
  simp only [velocityFourierWeight, norm_div, norm_neg, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2), one_div]
  have hs : (Real.sqrt 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by norm_num [Real.le_sqrt] : 1 ≤ Real.sqrt 2)
  have hp := norm_pow_le_bracket_sq k h₂
  calc
    _ ≤ (bracket k ^ 2)⁻¹ * (bracket k ^ 2 * 1) := by gcongr
    _ = 1 := by simp [pow_ne_zero _ (bracket_pos k).ne']

private def spectralMultiplier {w : Space3 → ℂ} (hw : Measurable w) (h : ∀ k, ‖w k‖ ≤ 1) :
    FourierLp →L[ℝ] FourierLp :=
  ((ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2
    ((memLp_top_of_bound hw.aestronglyMeasurable 1 (Eventually.of_forall h)).toLp w)).restrictScalars ℝ

private theorem spectralMultiplier_ae {w : Space3 → ℂ} (hw : Measurable w) (h : ∀ k, ‖w k‖ ≤ 1)
    (f : FourierLp) : ⇑(spectralMultiplier hw h f) =ᵐ[volume] fun k => w k * f k := by
  let hwLp : MemLp w ∞ volume := memLp_top_of_bound hw.aestronglyMeasurable 1 (Eventually.of_forall h)
  exact ((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (hwLp.toLp w) f).trans
    (hwLp.coeFn_toLp.mono fun k hk => by simp only [ContinuousLinearMap.mul_apply', hk])

private theorem spectralMultiplier_norm {w : Space3 → ℂ} (hw : Measurable w) (h : ∀ k, ‖w k‖ ≤ 1)
    (f : FourierLp) : ‖spectralMultiplier hw h f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [spectralMultiplier_ae hw h f] with k hk
  rw [hk, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (h k)

private theorem weightedSpectrum_ae {w : Space3 → ℂ} {m : ℕ} {y : Amp} (hy : X m y)
    (sign : ℝ) (i : Component) :
    (fun k => energyFourierWeight m w k * fourierSlot sign i (coordinates m y) k) =ᵐ[volume]
      fun k => w k * (y k i + sign • realMate y k i) := by
  filter_upwards [fourierSlot_ae hy sign i] with k hk
  rw [hk, energyFourierWeight, Complex.real_smul, Complex.real_smul, Complex.ofReal_inv]
  have hn : ((bracket k ^ m : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero m (bracket_pos k).ne'
  rw [mul_comm ((↑(bracket k ^ m) : ℂ)⁻¹), mul_assoc, ← mul_assoc ((↑(bracket k ^ m) : ℂ)⁻¹),
    inv_mul_cancel₀ hn, one_mul]

theorem spectrum_integrable {w : Space3 → ℂ} {m : ℕ} {y : Amp} (hy : X m y)
    (hw : MemLp (energyFourierWeight m w) 2 volume) (sign : ℝ) (i : Component) :
    Integrable (fun k => w k * (y k i + sign • realMate y k i)) := by
  have hl := hw.fun_mul (r := 1) (Lp.memLp (fourierSlot sign i (coordinates m y)))
  exact (memLp_one_iff_integrable.mp hl).congr (weightedSpectrum_ae hy sign i)

private theorem weightedSpectrum_measurable (m : ℕ) {w : Space3 → ℂ} (hw : Measurable w) :
    Measurable (energyFourierWeight m w) := by unfold energyFourierWeight bracket; fun_prop

private def physicalDerivativeLp (sign : ℝ) (i : Component) (w : Space3 → ℂ)
    (hw : Measurable w) (hb : ∀ k, ‖energyFourierWeight 2 w k‖ ≤ 1) : Phase →L[ℝ] PhysicalL2 :=
  realInverseAngular ∘L spectralMultiplier (weightedSpectrum_measurable 2 hw) hb ∘L fourierSlot sign i

private theorem physicalDerivativeLp_ae {sign : ℝ} {i : Component} {w : Space3 → ℂ}
    {hw : Measurable w} {hb : ∀ k, ‖energyFourierWeight 2 w k‖ ≤ 1} {m : ℕ} {y : Amp}
    (hy : X 2 y) (hym : X m y) (hm : MemLp (energyFourierWeight m w) 2 volume) :
    ⇑(physicalDerivativeLp sign i w hw hb (coordinates 2 y)) =ᵐ[volume]
      inverseReal (fun k => w k * (y k i + sign • realMate y k i)) := by
  let f := spectralMultiplier (weightedSpectrum_measurable 2 hw) hb (fourierSlot sign i (coordinates 2 y))
  let s := fun k => w k * (y k i + sign • realMate y k i)
  have he : ⇑f =ᵐ[volume] s :=
    (spectralMultiplier_ae _ _ _).trans (weightedSpectrum_ae hy sign i)
  have hs : MemLp s 2 volume := (memLp_congr_ae he).mp (Lp.memLp f)
  have hf : f = hs.toLp s := Lp.ext (he.trans hs.coeFn_toLp.symm)
  change ⇑(realInverseAngular f) =ᵐ[volume] inverseReal s
  rw [hf]
  exact realInverseAngular_toLp_ae (spectrum_integrable hym hm sign i) hs

private theorem physicalDerivativeLp_norm (sign : ℝ) (i : Component) (w : Space3 → ℂ)
    (hw : Measurable w) (hb : ∀ k, ‖energyFourierWeight 2 w k‖ ≤ 1) :
    ‖physicalDerivativeLp sign i w hw hb‖ ≤ 1 + ‖sign‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  exact (realInverseAngular_norm _).trans ((spectralMultiplier_norm (weightedSpectrum_measurable 2 hw) hb _).trans
    (((fourierSlot sign i).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (fourierSlot_norm _ _) (norm_nonneg _))))

/-- Ordered position derivatives of orders one through three as maps on the X₂ coordinates. -/
def positionDerivativeLp (a : List Axis) (h₁ : 1 ≤ a.length) (h₃ : a.length ≤ 3) (i : Component) :
    Phase →L[ℝ] PhysicalL2 :=
  physicalDerivativeLp 1 i (spatialWeight a positionFourierWeight)
    (spatialWeight_measurable a (by unfold positionFourierWeight; fun_prop)) (positionWeight_bound h₁ h₃)

/-- Ordered velocity derivatives of orders zero through two as maps on the X₂ coordinates. -/
def velocityDerivativeLp (a : List Axis) (h₂ : a.length ≤ 2) (i : Component) :
    Phase →L[ℝ] PhysicalL2 :=
  physicalDerivativeLp (-1) i (spatialWeight a velocityFourierWeight)
    (spatialWeight_measurable a measurable_const) (velocityWeight_bound h₂)

theorem positionDerivativeLp_ae (a : List Axis) (h₁ : 1 ≤ a.length) (h₃ : a.length ≤ 3) (i : Component)
    {y : Amp} (hy : SmoothEnergy y) :
    ⇑(positionDerivativeLp a h₁ h₃ i (coordinates 2 y)) =ᵐ[volume] spatialDerivative (position y i) a := by
  obtain ⟨hw, he⟩ := positionDerivative_spectrum (m := a.length + 2) le_rfl hy i
  rw [he]
  exact physicalDerivativeLp_ae (hy 2) (hy (a.length + 2)) hw

theorem velocityDerivativeLp_ae (a : List Axis) (h₂ : a.length ≤ 2) (i : Component)
    {y : Amp} (hy : SmoothEnergy y) :
    ⇑(velocityDerivativeLp a h₂ i (coordinates 2 y)) =ᵐ[volume] spatialDerivative (velocity y i) a := by
  obtain ⟨hw, he⟩ := velocityDerivative_spectrum (m := a.length + 2) le_rfl hy i
  rw [he]
  exact physicalDerivativeLp_ae (hy 2) (hy (a.length + 2)) hw

theorem positionDerivativeLp_norm (a : List Axis) (h₁ : 1 ≤ a.length) (h₃ : a.length ≤ 3) (i : Component) :
    ‖positionDerivativeLp a h₁ h₃ i‖ ≤ 2 := by
  simpa only [positionDerivativeLp, norm_one, one_add_one_eq_two] using physicalDerivativeLp_norm 1 i _ _ _

theorem velocityDerivativeLp_norm (a : List Axis) (h₂ : a.length ≤ 2) (i : Component) :
    ‖velocityDerivativeLp a h₂ i‖ ≤ 2 := by
  simpa only [velocityDerivativeLp, norm_neg, norm_one, one_add_one_eq_two] using physicalDerivativeLp_norm (-1) i _ _ _

private theorem physicalL2_bound {f : Space3 → ℝ} {L : Phase →L[ℝ] PhysicalL2} {y : Amp}
    (hy : X 2 y) (hL : ‖L‖ ≤ 2) (he : ⇑(L (coordinates 2 y)) =ᵐ[volume] f) :
    MemLp f 2 volume ∧ eLpNorm f 2 volume ≤ ENNReal.ofReal (2 * xNorm 2 y) := by
  refine ⟨(memLp_congr_ae he).mp (Lp.memLp _), ?_⟩
  rw [← eLpNorm_congr_ae he, ← Lp.enorm_def, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((L.le_opNorm _).trans
    (mul_le_mul hL (coordinates_norm_le_xNorm hy) (norm_nonneg _) (by norm_num)))

/-- Physical L² position derivatives with one constant over all components and ordered indices. -/
theorem positionDerivative_l2_xNorm_two (a : List Axis) (h₁ : 1 ≤ a.length) (h₃ : a.length ≤ 3)
    {y : Amp} (hy : SmoothEnergy y) (i : Component) :
    MemLp (spatialDerivative (position y i) a) 2 volume ∧
      eLpNorm (spatialDerivative (position y i) a) 2 volume ≤ ENNReal.ofReal (2 * xNorm 2 y) :=
  physicalL2_bound (hy 2) (positionDerivativeLp_norm a h₁ h₃ i) (positionDerivativeLp_ae a h₁ h₃ i hy)

/-- Physical L² velocity derivatives with one constant over all components and ordered indices. -/
theorem velocityDerivative_l2_xNorm_two (a : List Axis) (h₂ : a.length ≤ 2)
    {y : Amp} (hy : SmoothEnergy y) (i : Component) :
    MemLp (spatialDerivative (velocity y i) a) 2 volume ∧
      eLpNorm (spatialDerivative (velocity y i) a) 2 volume ≤ ENNReal.ofReal (2 * xNorm 2 y) :=
  physicalL2_bound (hy 2) (velocityDerivativeLp_norm a h₂ i) (velocityDerivativeLp_ae a h₂ i hy)

private theorem memLp_three_of_two_and_bound {f : Space3 → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : MemLp f 2 volume) (h₂ : eLpNorm f 2 volume ≤ ENNReal.ofReal C) (hPoint : ∀ x, ‖f x‖ ≤ C) :
    MemLp f 3 volume ∧ eLpNorm f 3 volume ≤ ENNReal.ofReal C := by
  have hnormpow (n : ℕ) (hn : 0 < n) :
      eLpNorm (fun x => ‖f x‖ ^ n) 1 volume = eLpNorm f n volume ^ n := by
    simpa only [Real.rpow_natCast, ENNReal.rpow_natCast, ENNReal.ofReal_natCast, one_mul] using
      (eLpNorm_norm_rpow (p := 1) (q := (n : ℝ)) f hf.aestronglyMeasurable (by exact_mod_cast hn))
  have hs := hnormpow 2 (by decide)
  have hc := hnormpow 3 (by decide)
  have hmul : eLpNorm (fun x => ‖f x‖ ^ (3 : ℕ)) 1 volume ≤
      eLpNorm (C • (fun x => ‖f x‖ ^ (2 : ℕ))) 1 volume := by
    apply eLpNorm_mono_ae (hf.aestronglyMeasurable.norm.aemeasurable.pow_const (3 : ℕ)).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      change ‖‖f x‖ ^ (3 : ℕ)‖ ≤ ‖C * ‖f x‖ ^ (2 : ℕ)‖
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),
        Real.norm_of_nonneg (mul_nonneg hC (sq_nonneg _)), pow_succ' _ 2]
      exact mul_le_mul_of_nonneg_right (hPoint x) (sq_nonneg _)
  have hpow : eLpNorm f 3 volume ^ (3 : ℕ) ≤ (ENNReal.ofReal C) ^ (3 : ℕ) := by
    rw [hc, eLpNorm_const_smul, hs, ← ofReal_norm, Real.norm_of_nonneg hC] at hmul
    refine hmul.trans ?_
    calc
      _ ≤ ENNReal.ofReal C * (ENNReal.ofReal C) ^ (2 : ℕ) := by
        gcongr
        simpa only [Nat.cast_ofNat] using h₂
      _ = (ENNReal.ofReal C) ^ (3 : ℕ) := (pow_succ' _ 2).symm
  have hle : eLpNorm f 3 volume ≤ ENNReal.ofReal C := by
    apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 3)).mp
    change eLpNorm f 3 volume ^ ((3 : ℕ) : ℝ) ≤ ENNReal.ofReal C ^ ((3 : ℕ) : ℝ)
    simpa only [ENNReal.rpow_natCast] using hpow
  exact ⟨lt_of_le_of_lt hle ENNReal.ofReal_lt_top, hle⟩

/-- Uniform physical L³ control of velocities and first position derivatives by the X₂ norm. -/
theorem physicalFields_l3_xNorm_two : ∃ K > (0 : ℝ), ∀ y, SmoothEnergy y → ∀ i,
    (MemLp (velocity y i) 3 volume ∧ eLpNorm (velocity y i) 3 volume ≤ ENNReal.ofReal (K * xNorm 2 y)) ∧
    ∀ j, MemLp (partialD (position y i) j) 3 volume ∧
      eLpNorm (partialD (position y i) j) 3 volume ≤ ENNReal.ofReal (K * xNorm 2 y) := by
  obtain ⟨M, hM, hpoint⟩ := pointwiseFields_xNorm_two
  let K := max 2 M
  refine ⟨K, (by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _), fun y hy i => ?_⟩
  have hn : 0 ≤ xNorm 2 y := by unfold xNorm normAmp; positivity
  have h₂ : 2 * xNorm 2 y ≤ K * xNorm 2 y :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hn
  have hPoint : M * xNorm 2 y ≤ K * xNorm 2 y :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hn
  have hC : 0 ≤ K * xNorm 2 y := (mul_nonneg (by norm_num) hn).trans h₂
  constructor
  · have ⟨hf, hf₂⟩ := velocityDerivative_l2_xNorm_two [] (by decide) hy i
    refine memLp_three_of_two_and_bound hC hf (hf₂.trans (ENNReal.ofReal_le_ofReal h₂)) fun r => ?_
    have hs : 0 ≤ ∑ j : Axis, ‖partialD (position y i) j r‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    exact (show ‖velocity y i r‖ ≤ ‖position y i r‖ + ‖velocity y i r‖ +
      ∑ j : Axis, ‖partialD (position y i) j r‖ by linarith only [hs, norm_nonneg (position y i r)]).trans
        ((hpoint y hy i r).trans hPoint)
  · intro j
    have ⟨hf, hf₂⟩ := positionDerivative_l2_xNorm_two [j] (by simp) (by simp) hy i
    refine memLp_three_of_two_and_bound hC hf (hf₂.trans (ENNReal.ofReal_le_ofReal h₂)) fun r => ?_
    have hs : ‖partialD (position y i) j r‖ ≤ ∑ l : Axis, ‖partialD (position y i) l r‖ :=
      Finset.single_le_sum (fun l _ => norm_nonneg (partialD (position y i) l r)) (Finset.mem_univ j)
    exact (show ‖partialD (position y i) j r‖ ≤ ‖position y i r‖ + ‖velocity y i r‖ +
      ∑ l : Axis, ‖partialD (position y i) l r‖ by
        linarith only [hs, norm_nonneg (position y i r), norm_nonneg (velocity y i r)]).trans
          ((hpoint y hy i r).trans hPoint)

end QG.Scalar.Geometry
