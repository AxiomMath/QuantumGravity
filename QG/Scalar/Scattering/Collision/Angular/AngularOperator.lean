import QG.Scalar.Scattering.Collision.Angular.AngularRepresentatives
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Integral operators for the canonical angular fibres. -/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal

namespace QG.Scalar.Scattering
open ScalarModel

/-- A measurable complex kernel with a uniform pointwise bound. -/
structure BoundedFibreKernel (X : Type*) [MeasurableSpace X] where
  value : X → X → ℂ
  measurable : Measurable (Function.uncurry value)
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  entry_le : ∀ x y, ‖value x y‖ ≤ bound

namespace BoundedFibreKernel

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- Pointwise action of a bounded kernel on an integrable representative. -/
def act (K : BoundedFibreKernel X) (f : X → ℂ) (x : X) : ℂ :=
  ∫ y, K.value x y * f y ∂μ

private theorem integrable_row (K : BoundedFibreKernel X) {f : X → ℂ}
    (hf : Integrable f μ) (x : X) : Integrable (fun y => K.value x y * f y) μ := by
  have hk := K.measurable.comp (measurable_const.prodMk measurable_id : Measurable fun y => (x,y))
  refine (hf.norm.const_mul K.bound).mono' (hk.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun y => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (K.entry_le x y) (norm_nonneg _)

theorem act_congr_ae (K : BoundedFibreKernel X) {f g : X → ℂ} (hfg : f =ᵐ[μ] g) :
    K.act μ f = K.act μ g := by
  funext x
  apply integral_congr_ae
  filter_upwards [hfg] with y h
  rw [h]

theorem norm_act_le (K : BoundedFibreKernel X) {f : X → ℂ} (hf : Integrable f μ) (x : X) :
    ‖K.act μ f x‖ ≤ K.bound * ∫ y, ‖f y‖ ∂μ := by
  refine (norm_integral_le_of_norm_le (hf.norm.const_mul K.bound) ?_).trans_eq (integral_const_mul _ _)
  exact Eventually.of_forall fun y => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (K.entry_le x y) (norm_nonneg _)

variable [IsFiniteMeasure μ]

private theorem act_aestronglyMeasurable (K : BoundedFibreKernel X) {f : X → ℂ}
    (hf : AEStronglyMeasurable f μ) : AEStronglyMeasurable (K.act μ f) μ :=
  (K.measurable.aestronglyMeasurable.mul hf.comp_snd).integral_prod_right'

private theorem act_memLp (K : BoundedFibreKernel X) (f : Lp ℂ 2 μ) :
    MemLp (K.act μ f) 2 μ := by
  refine (memLp_const (K.bound * ∫ y, ‖f y‖ ∂μ)).mono'
    (K.act_aestronglyMeasurable μ (Lp.aestronglyMeasurable f)) ?_
  exact Eventually.of_forall fun x => K.norm_act_le μ ((Lp.memLp f).integrable (by norm_num)) x

private def linearAction (K : BoundedFibreKernel X) : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun f := (K.act_memLp μ f).toLp (K.act μ f)
  map_add' f g := by
    apply Lp.ext
    have hfg := K.act_congr_ae μ (Lp.coeFn_add f g)
    filter_upwards [(K.act_memLp μ (f+g)).coeFn_toLp, Lp.coeFn_add
      ((K.act_memLp μ f).toLp (K.act μ f)) ((K.act_memLp μ g).toLp (K.act μ g)),
      (K.act_memLp μ f).coeFn_toLp, (K.act_memLp μ g).coeFn_toLp] with x h₀ h₁ h₂ h₃
    rw [h₀, h₁, Pi.add_apply, h₂, h₃, hfg]
    change (∫ y, K.value x y * (f y + g y) ∂μ) = _
    simp_rw [mul_add]
    exact integral_add (K.integrable_row μ ((Lp.memLp f).integrable (by norm_num)) x)
      (K.integrable_row μ ((Lp.memLp g).integrable (by norm_num)) x)
  map_smul' a f := by
    apply Lp.ext
    have haf := K.act_congr_ae μ (Lp.coeFn_smul a f)
    filter_upwards [(K.act_memLp μ (a • f)).coeFn_toLp, Lp.coeFn_smul a
      ((K.act_memLp μ f).toLp (K.act μ f)), (K.act_memLp μ f).coeFn_toLp] with x h₀ h₁ h₂
    simp only [RingHom.id_apply]
    rw [h₀, h₁, Pi.smul_apply, h₂, haf]
    change (∫ y, K.value x y * (a * f y) ∂μ) = a * ∫ y, K.value x y * f y ∂μ
    simp_rw [mul_left_comm (K.value x _) a]
    exact integral_const_mul _ _

private theorem integral_norm_le (f : Lp ℂ 2 μ) :
    (∫ y, ‖f y‖ ∂μ) ≤ ‖f‖ * μ.real univ ^ (1 / 2 : ℝ) := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ)
    (p := 1) (q := 2) (by norm_num) (Lp.aestronglyMeasurable f)
  have ht : eLpNorm f 2 μ * μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ∞ := by
    refine ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) ?_
    apply (ENNReal.rpow_lt_top_of_nonneg ?_ (by finiteness)).ne
    norm_num
  have h' := ENNReal.toReal_mono ht h
  rw [← lpNorm_one_eq_integral_norm (Lp.aestronglyMeasurable f)]
  rw [← toReal_eLpNorm, Lp.norm_def, Measure.real]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_rpow, ENNReal.toReal_one, one_div, inv_one,
    ENNReal.toReal_ofNat, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num] using h'

private theorem norm_linearAction_le (K : BoundedFibreKernel X) (f : Lp ℂ 2 μ) :
    ‖K.linearAction μ f‖ ≤ (K.bound * μ.real univ) * ‖f‖ := by
  let C := K.bound * ∫ y, ‖f y‖ ∂μ
  have hC : 0 ≤ C := mul_nonneg K.bound_nonneg (integral_nonneg fun _ => norm_nonneg _)
  have hi := integral_norm_le μ f
  change ‖(K.act_memLp μ f).toLp _‖ ≤ _
  rw [Lp.norm_toLp, toReal_eLpNorm]
  calc
    _ ≤ lpNorm (fun _ : X => C) 2 μ :=
      lpNorm_mono_real (memLp_const C) (K.norm_act_le μ ((Lp.memLp f).integrable (by norm_num)))
    _ = C * μ.real univ ^ (1 / 2 : ℝ) := by
      rw [lpNorm_const' (by norm_num) (by simp), Real.norm_of_nonneg hC]
      norm_num
    _ ≤ (K.bound * (‖f‖ * μ.real univ ^ (1 / 2 : ℝ))) * μ.real univ ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi K.bound_nonneg) (by positivity)
    _ = _ := by
      rw [← Real.sqrt_eq_rpow]
      have hm : 0 ≤ μ.real (univ : Set X) := ENNReal.toReal_nonneg
      nlinarith only [Real.sq_sqrt hm, congrArg (fun a => K.bound * ‖f‖ * a) (Real.sq_sqrt hm)]

/-- Bounded complex-linear kernel operator on the fibre (L^2) space. -/
def operator (K : BoundedFibreKernel X) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (K.linearAction μ).mkContinuous (K.bound * μ.real univ) (K.norm_linearAction_le μ)

theorem operator_ae_eq (K : BoundedFibreKernel X) (f : Lp ℂ 2 μ) :
    K.operator μ f =ᵐ[μ] K.act μ f := (K.act_memLp μ f).coeFn_toLp

theorem norm_operator_le (K : BoundedFibreKernel X) :
    ‖K.operator μ‖ ≤ K.bound * μ.real univ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg K.bound_nonneg ENNReal.toReal_nonneg)
    (K.norm_linearAction_le μ)

/-- The kernel of the composition, in the order (KJ). -/
def comp (K J : BoundedFibreKernel X) : BoundedFibreKernel X where
  value x y := ∫ n, K.value x n * J.value n y ∂μ
  measurable := by
    let p (z : (X × X) × X) := (z.1.1, z.2)
    let q (z : (X × X) × X) := (z.2, z.1.2)
    have hp : Measurable p := measurable_fst.fst.prodMk measurable_snd
    have hq : Measurable q := measurable_snd.prodMk measurable_fst.snd
    exact ((K.measurable.comp hp).mul (J.measurable.comp hq)).stronglyMeasurable.integral_prod_right'.measurable
  bound := (K.bound * J.bound) * μ.real univ
  bound_nonneg := mul_nonneg (mul_nonneg K.bound_nonneg J.bound_nonneg) ENNReal.toReal_nonneg
  entry_le x y := norm_integral_le_of_norm_le_const <| Eventually.of_forall fun n => by
    rw [norm_mul]
    exact mul_le_mul (K.entry_le x n) (J.entry_le n y) (norm_nonneg _) K.bound_nonneg

theorem act_comp (K J : BoundedFibreKernel X) {f : X → ℂ} (hf : Integrable f μ) (x : X) :
    (K.comp μ J).act μ f x = K.act μ (J.act μ f) x := by
  let F (z : X × X) := K.value x z.1 * J.value z.1 z.2 * f z.2
  let C := K.bound * J.bound
  have hk : Measurable (fun z : X × X => K.value x z.1) :=
    K.measurable.comp (measurable_const.prodMk measurable_fst)
  have hF : AEStronglyMeasurable F (μ.prod μ) :=
    (hk.mul J.measurable).aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd
  have hmaj : Integrable (fun z : X × X => C * ‖f z.2‖) (μ.prod μ) :=
    (hf.norm.const_mul C).comp_snd μ
  have hi : Integrable F (μ.prod μ) := by
    refine hmaj.mono' hF (Eventually.of_forall fun z => ?_)
    dsimp only [F]
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (K.entry_le x z.1) (J.entry_le z.1 z.2) (norm_nonneg _) K.bound_nonneg)
      (norm_nonneg _)
  change (∫ y, (∫ n, K.value x n * J.value n y ∂μ) * f y ∂μ) =
    ∫ n, K.value x n * (∫ y, J.value n y * f y ∂μ) ∂μ
  calc
    _ = ∫ y, ∫ n, F (n,y) ∂μ ∂μ := by simp only [F, integral_mul_const]
    _ = ∫ n, ∫ y, F (n,y) ∂μ ∂μ := integral_integral_swap hi.swap
    _ = _ := by simp only [F, mul_assoc, integral_const_mul]

/-- Kernel composition agrees with composition of the bounded (L^2) operators. -/
theorem operator_comp (K J : BoundedFibreKernel X) :
    (K.comp μ J).operator μ = (K.operator μ).comp (J.operator μ) := by
  ext f : 1
  apply Lp.ext
  have hJ := K.act_congr_ae μ (J.operator_ae_eq μ f)
  filter_upwards [(K.comp μ J).operator_ae_eq μ f,
    K.operator_ae_eq μ (J.operator μ f)] with x hx hy
  change (K.comp μ J).operator μ f x = K.operator μ (J.operator μ f) x
  rw [hx, hy, hJ]
  exact act_comp μ K J ((Lp.memLp f).integrable (by norm_num)) x

theorem operator_congr {K J : BoundedFibreKernel X} (h : K.value = J.value) :
    K.operator μ = J.operator μ := by
  ext f : 1
  apply Lp.ext
  filter_upwards [K.operator_ae_eq μ f, J.operator_ae_eq μ f] with x hx hy
  rw [hx, hy]
  simp only [act, h]

private def scale (a : ℂ) (K : BoundedFibreKernel X) : BoundedFibreKernel X where
  value x y := a * K.value x y
  measurable := measurable_const.mul K.measurable
  bound := ‖a‖ * K.bound
  bound_nonneg := mul_nonneg (norm_nonneg a) K.bound_nonneg
  entry_le x y := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (K.entry_le x y) (norm_nonneg a)

private theorem operator_scale (a : ℂ) (K : BoundedFibreKernel X) :
    (K.scale a).operator μ = a • K.operator μ := by
  ext f : 1
  apply Lp.ext
  filter_upwards [(K.scale a).operator_ae_eq μ f, Lp.coeFn_smul a (K.operator μ f),
    K.operator_ae_eq μ f] with x hx ha hK
  change (K.scale a).operator μ f x = (a • K.operator μ f : Lp ℂ 2 μ) x
  rw [hx, ha, Pi.smul_apply, hK]
  simp only [act, scale, mul_assoc, integral_const_mul, smul_eq_mul]

private theorem operator_hasSum {K : ℕ → BoundedFibreKernel X} {J : BoundedFibreKernel X}
    (hb : Summable (fun n => (K n).bound)) (hJ : ∀ x y, HasSum (fun n => (K n).value x y) (J.value x y)) :
    HasSum (fun n => (K n).operator μ) (J.operator μ) := by
  have hop : Summable (fun n => ‖(K n).operator μ‖) :=
    (hb.mul_right (μ.real univ)).of_norm_bounded fun n => by
      simpa only [Real.norm_of_nonneg (norm_nonneg _)] using (K n).norm_operator_le μ
  have hlimit : (∑' n, (K n).operator μ) = J.operator μ := by
    ext f : 1
    have he := (ContinuousLinearMap.apply ℂ (Lp ℂ 2 μ) f).hasSum hop.of_norm.hasSum
    change HasSum (fun n => (K n).operator μ f) ((∑' n, (K n).operator μ) f) at he
    rw [← he.tsum_eq]
    apply Lp.ext
    have hf : Integrable f μ := (Lp.memLp f).integrable (by norm_num)
    have hs : Summable (fun n => ‖(K n).operator μ f‖) :=
      (hop.mul_right ‖f‖).of_norm_bounded fun n => by
        simpa only [Real.norm_of_nonneg (norm_nonneg _)] using ((K n).operator μ).le_opNorm f
    have hK : ∀ᵐ x ∂μ, ∀ n, (K n).operator μ f x = (K n).act μ f x :=
      ae_all_iff.2 fun n => (K n).operator_ae_eq μ f
    have hs' : (∑' n, ‖(K n).operator μ f‖ₑ) ≠ ∞ :=
      ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hs)
    filter_upwards [Lp.coeFn_tsum hs', hK, J.operator_ae_eq μ f] with x hx hKx hJx
    rw [hx, hJx]
    simp_rw [hKx]
    have hi : Summable (fun n => ∫ y, ‖(K n).value x y * f y‖ ∂μ) :=
      (hb.mul_right (∫ y, ‖f y‖ ∂μ)).of_norm_bounded fun n => by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), ← integral_const_mul]
        apply integral_mono ((K n).integrable_row μ hf x).norm (hf.norm.const_mul _)
        intro y
        change ‖(K n).value x y * f y‖ ≤ (K n).bound * ‖f y‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((K n).entry_le x y) (norm_nonneg _)
    calc
      _ = ∫ y, ∑' n, (K n).value x y * f y ∂μ :=
        (hasSum_integral_of_summable_integral_norm (fun n => (K n).integrable_row μ hf x) hi).tsum_eq
      _ = _ := integral_congr_ae (Eventually.of_forall fun y => ((hJ x y).mul_right (f y)).tsum_eq)
  exact hlimit ▸ hop.of_norm.hasSum

end BoundedFibreKernel

/-- Angular position and the canonical two-index polarization coordinate. -/
abbrev AngularIndex := Angle × Hel

local instance angularPhaseFinite : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

/-- The exact phase measure and the polarization sum. -/
def angularPhase : Measure AngularIndex := phaseTwo.prod Measure.count

instance angularPhaseFiniteMeasure : IsFiniteMeasure angularPhase := by
  unfold angularPhase
  infer_instance

abbrev AngularL2 := Lp ℂ 2 angularPhase

/-- View the canonical matrix kernel as a scalar kernel on the angle and
polarization product. -/
def AngularKernel.boundedFibre (B : AngularKernel) (C : ℝ) (hC : 0 ≤ C)
    (hm : ∀ i j, Measurable (fun z : Angle × Angle => B z.1 z.2 i j))
    (hb : ∀ v u i j, ‖B v u i j‖ ≤ C) : BoundedFibreKernel AngularIndex where
  value v u := B v.1 u.1 v.2 u.2
  measurable := by
    let a (z : (Angle × Angle) × (Hel × Hel)) := B z.1.1 z.1.2 z.2.1 z.2.2
    have ha : Measurable a := measurable_from_prod_countable_left (fun k => hm k.1 k.2)
    let e (z : AngularIndex × AngularIndex) := ((z.1.1, z.2.1), (z.1.2, z.2.2))
    have he : Measurable e :=
      (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
        (measurable_fst.snd.prodMk measurable_snd.snd)
    exact ha.comp he
  bound := C
  bound_nonneg := hC
  entry_le v u := hb v.1 u.1 v.2 u.2

private theorem phase_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : AngularIndex → E) (hf : Integrable f angularPhase) :
    (∫ a, f a ∂angularPhase) = ∫ n, ∑ i : Hel, f (n,i) ∂phaseTwo := by
  change (∫ a, f a ∂phaseTwo.prod Measure.count) = _
  rw [integral_prod f hf]
  simp only [integral_count]

/-- The operator composition kernel reduces to the original angular
contraction, with the original measure and both screen indices. -/
theorem angularMul_fibre_comp (B D : AngularKernel) (C E : ℝ) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hmB : ∀ i j, Measurable (fun z : Angle × Angle => B z.1 z.2 i j))
    (hmD : ∀ i j, Measurable (fun z : Angle × Angle => D z.1 z.2 i j))
    (hb : ∀ v u i j, ‖B v u i j‖ ≤ C)
    (hd : ∀ v u i j, ‖D v u i j‖ ≤ E) (x y : AngularIndex) :
    ((AngularKernel.boundedFibre B C hC hmB hb).comp angularPhase
      (AngularKernel.boundedFibre D E hE hmD hd)).value x y =
      angularMul B D x.1 y.1 x.2 y.2 := by
  let K := AngularKernel.boundedFibre B C hC hmB hb
  let J := AngularKernel.boundedFibre D E hE hmD hd
  have hK : Measurable (fun z : AngularIndex => K.value x z) :=
    K.measurable.comp (measurable_const.prodMk measurable_id)
  have hJ : Measurable (fun z : AngularIndex => J.value z y) :=
    J.measurable.comp (measurable_id.prodMk measurable_const)
  change (∫ z, K.value x z * J.value z y ∂angularPhase) = _
  apply phase_integral
  refine Integrable.of_bound (hK.mul hJ).aestronglyMeasurable (C*E) (Eventually.of_forall fun z => ?_)
  rw [norm_mul]
  exact mul_le_mul (hb x.1 z.1 x.2 z.2) (hd z.1 y.1 z.2 y.2) (norm_nonneg _) hC

private theorem bound_nonnegative {B : AngularKernel} {C : ℝ}
    (h : ∀ v u i j, ‖B v u i j‖ ≤ C) : 0 ≤ C := by
  let v : Angle := ⟨axis 0, by simp [axis]⟩
  exact (norm_nonneg _).trans (h v v (0, 0) (0, 0))

/-- The actual ordered kernel on each positive mass fibre. -/
def orderedGeneratorFibre (c : Constants) (A : CollisionData) (t : ℝ) (ht : 0 < t) :
    BoundedFibreKernel AngularIndex :=
  let h := orderedSG_bound c A t ht
  AngularKernel.boundedFibre (orderedSG c A t) h.choose (bound_nonnegative h.choose_spec)
    (measurable_ordered_fibre c A t) h.choose_spec

/-- The bounded ordered generator on the angular fibre. -/
def orderedGeneratorOperator (c : Constants) (A : CollisionData) (t : ℝ) (ht : 0 < t) :
    AngularL2 →L[ℂ] AngularL2 := (orderedGeneratorFibre c A t ht).operator angularPhase

/-- The canonical angular exponential with the identity subtracted. -/
def orderedExponentialFibre (c : Constants) (A : CollisionData) (t : ℝ) (ht : 0 < t) :
    BoundedFibreKernel AngularIndex :=
  let h := orderedSG_bound c A t ht
  let C := h.choose
  AngularKernel.boundedFibre (orderedExponential c A t)
    (C * Real.exp (9 * phaseTwo.real univ * C))
    (mul_nonneg (bound_nonnegative h.choose_spec) (Real.exp_nonneg _))
    (measurable_angularSeries (measurable_ordered_fibre c A t))
    (norm_angularSeries_le h.choose_spec)

/-- The canonical explicit series implements a bounded (L^2) operator on
every positive-mass angular fibre. -/
def orderedExponentialOperator (c : Constants) (A : CollisionData) (t : ℝ) (ht : 0 < t) :
    AngularL2 →L[ℂ] AngularL2 :=
  (orderedExponentialFibre c A t ht).operator angularPhase

theorem orderedExponentialOperator_apply_ae (c : Constants) (A : CollisionData)
    (t : ℝ) (ht : 0 < t) (f : AngularL2) :
    orderedExponentialOperator c A t ht f =ᵐ[angularPhase]
      fun x => ∫ y, orderedExponential c A t x.1 y.1 x.2 y.2 * f y ∂angularPhase :=
  (orderedExponentialFibre c A t ht).operator_ae_eq angularPhase f

theorem orderedExponentialOperator_norm_le (c : Constants) (A : CollisionData)
    (t : ℝ) (ht : 0 < t) {C : ℝ}
    (h : ∀ v u i j, ‖orderedSG c A t v u i j‖ ≤ C) :
    ‖orderedExponentialOperator c A t ht‖ ≤
      (C * Real.exp (9 * phaseTwo.real univ * C)) * angularPhase.real univ := by
  let K := AngularKernel.boundedFibre (orderedExponential c A t)
    (C * Real.exp (9 * phaseTwo.real univ * C))
    (mul_nonneg (bound_nonnegative h) (Real.exp_nonneg _))
    (measurable_angularSeries (measurable_ordered_fibre c A t)) (norm_angularSeries_le h)
  rw [show orderedExponentialOperator c A t ht = K.operator angularPhase from
    BoundedFibreKernel.operator_congr angularPhase rfl]
  exact K.norm_operator_le angularPhase

private def angularPowerFibre (B : AngularKernel) {C : ℝ}
    (hm : ∀ i j, Measurable (fun z : Angle × Angle => B z.1 z.2 i j))
    (hb : ∀ v u i j, ‖B v u i j‖ ≤ C) (n : ℕ) : BoundedFibreKernel AngularIndex :=
  AngularKernel.boundedFibre (angularPower B n) (C * (9 * phaseTwo.real univ * C) ^ n)
    (bound_nonnegative (norm_angularPower_le hb n))
    (measurable_angularPower hm n) (norm_angularPower_le hb n)

private theorem angularPowerFibre_operator (B : AngularKernel) {C : ℝ}
    (hm : ∀ i j, Measurable (fun z : Angle × Angle => B z.1 z.2 i j))
    (hb : ∀ v u i j, ‖B v u i j‖ ≤ C) (n : ℕ) :
    (angularPowerFibre B hm hb n).operator angularPhase =
      ((AngularKernel.boundedFibre B C (bound_nonnegative hb) hm hb).operator angularPhase) ^ (n + 1) := by
  let K := AngularKernel.boundedFibre B C (bound_nonnegative hb) hm hb
  change (angularPowerFibre B hm hb n).operator angularPhase = (K.operator angularPhase) ^ (n + 1)
  induction n with
  | zero =>
    rw [zero_add, pow_one]
    exact BoundedFibreKernel.operator_congr angularPhase rfl
  | succ n ih =>
    have h : (K.comp angularPhase (angularPowerFibre B hm hb n)).value =
        (angularPowerFibre B hm hb (n + 1)).value := by
      funext x y
      exact angularMul_fibre_comp B (angularPower B n) C _ (bound_nonnegative hb)
        (bound_nonnegative (norm_angularPower_le hb n)) hm (measurable_angularPower hm n)
        hb (norm_angularPower_le hb n) x y
    rw [← BoundedFibreKernel.operator_congr angularPhase h, BoundedFibreKernel.operator_comp, ih]
    exact (pow_succ' (K.operator angularPhase) (n + 1)).symm

/-- The explicit kernel series realizes the operator power series in operator norm. -/
theorem orderedExponentialOperator_hasSum (c : Constants) (A : CollisionData) (t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℕ => (Complex.I ^ (n + 1) / ((n + 1).factorial : ℂ)) •
      orderedGeneratorOperator c A t ht ^ (n + 1)) (orderedExponentialOperator c A t ht) := by
  let B := orderedSG c A t
  let h := orderedSG_bound c A t ht
  let C := h.choose
  let R := 9 * phaseTwo.real univ * C
  have hb : ∀ v u i j, ‖B v u i j‖ ≤ C := h.choose_spec
  have hC := bound_nonnegative hb
  have hR : 0 ≤ R := mul_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) hC
  let F := angularPowerFibre B (measurable_ordered_fibre c A t) hb
  let a (n : ℕ) : ℂ := Complex.I ^ (n + 1) / ((n + 1).factorial : ℂ)
  let K (n : ℕ) := (F n).scale (a n)
  have hmaj := ((NormedSpace.expSeries_div_hasSum_exp R).summable).mul_left C
  have hs : Summable (fun n => (K n).bound) := by
    apply hmaj.of_norm_bounded
    intro n
    rw [Real.norm_of_nonneg (K n).bound_nonneg]
    change ‖a n‖ * (C * R ^ n) ≤ C * (R ^ n / n.factorial)
    simp only [a, norm_div, norm_pow, Complex.norm_I, one_pow, Complex.norm_natCast]
    rw [one_div, inv_mul_eq_div, ← mul_div_assoc]
    exact div_le_div₀ (by positivity) le_rfl (by positivity) (by
      exact_mod_cast Nat.factorial_le (Nat.le_succ n))
  have hvalue (x y : AngularIndex) : HasSum (fun n => (K n).value x y)
      ((orderedExponentialFibre c A t ht).value x y) := by
    have hsum := (summable_norm_angularSeries h x.1 y.1 x.2 y.2).of_norm.hasSum
    simpa only [K, a, F, B, angularPowerFibre, BoundedFibreKernel.scale,
      AngularKernel.boundedFibre, orderedExponentialFibre, orderedExponential, angularSeries,
      div_mul_eq_mul_div] using hsum
  have hsum := BoundedFibreKernel.operator_hasSum angularPhase hs hvalue
  change HasSum (fun n => (K n).operator angularPhase) (orderedExponentialOperator c A t ht) at hsum
  simp_rw [K, BoundedFibreKernel.operator_scale, F, angularPowerFibre_operator] at hsum
  exact hsum

/-- Multiply the angular kernel by the deflection weight on its two directions. -/
def deflectionWeighted (K : BoundedFibreKernel AngularIndex) : BoundedFibreKernel AngularIndex where
  value x y := ((1 - ⟪x.1.val, y.1.val⟫_ℝ : ℝ) : ℂ) * K.value x y
  measurable := by
    have hv : Measurable (fun z : AngularIndex × AngularIndex => z.1.1.val) :=
      measurable_subtype_coe.comp measurable_fst.fst
    have hu : Measurable (fun z : AngularIndex × AngularIndex => z.2.1.val) :=
      measurable_subtype_coe.comp measurable_snd.fst
    exact (Complex.continuous_ofReal.measurable.comp (measurable_const.sub (hv.inner hu))).mul
      K.measurable
  bound := 2 * K.bound
  bound_nonneg := mul_nonneg (by norm_num) K.bound_nonneg
  entry_le x y := by
    have h := abs_le.mp (angle_fraction x.1 y.1).1
    have hw : 0 ≤ 1 - ⟪x.1.val, y.1.val⟫_ℝ := by linarith [h.2]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
    exact mul_le_mul (by linarith [h.1]) (K.entry_le x y) (norm_nonneg _) (by norm_num)

private theorem phase_pair_integral (f : AngularIndex × AngularIndex → ℝ)
    (hm : Measurable f) {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C) :
    (∫ z, f z ∂angularPhase.prod angularPhase) =
      ∫ v, ∫ u, ∑ i : Hel, ∑ j : Hel, f ((v, i), (u, j)) ∂phaseTwo ∂phaseTwo := by
  have hp : Integrable f (angularPhase.prod angularPhase) :=
    Integrable.of_bound hm.aestronglyMeasurable C (Eventually.of_forall hC)
  have hrow (x : AngularIndex) : Integrable (fun y => f (x, y)) angularPhase :=
    Integrable.of_bound (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable C
      (Eventually.of_forall fun y => hC (x, y))
  rw [integral_prod f hp, phase_integral _ hp.integral_prod_left]
  apply integral_congr_ae
  filter_upwards with v
  have hi (i : Hel) : Integrable (fun u => ∑ j : Hel, f ((v, i), (u, j))) phaseTwo := by
    refine integrable_finsetSum _ fun j _ => ?_
    exact Integrable.of_bound
      (hm.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))).aestronglyMeasurable
      C (Eventually.of_forall fun u => hC ((v, i), (u, j)))
  simp_rw [phase_integral _ (hrow _)]
  exact (integral_finsetSum Finset.univ (fun i _ => hi i)).symm

/-- The weighted kernel belongs to the square-integrable space for the product
of the exact angular fibre measures. -/
theorem deflectionWeighted_memLp (K : BoundedFibreKernel AngularIndex) :
    MemLp (Function.uncurry (deflectionWeighted K).value) 2 (angularPhase.prod angularPhase) :=
  (memLp_const (deflectionWeighted K).bound).mono'
    (deflectionWeighted K).measurable.aestronglyMeasurable
    (Eventually.of_forall fun z => (deflectionWeighted K).entry_le z.1 z.2)

/-- On each positive fibre the canonical deflection is the squared integral of
the weighted kernel divided by the square of its mass parameter. -/
theorem orderedExponential_deflection (c : Constants) (A : CollisionData) (t : ℝ) (ht : 0 < t) :
    deflection (orderedExponential c A t) t = (t ^ 2)⁻¹ *
      ∫ z, ‖(deflectionWeighted (orderedExponentialFibre c A t ht)).value z.1 z.2‖ ^ 2
        ∂angularPhase.prod angularPhase := by
  let K := deflectionWeighted (orderedExponentialFibre c A t ht)
  let f (z : AngularIndex × AngularIndex) := ‖K.value z.1 z.2‖ ^ 2
  have hm : Measurable f := K.measurable.norm.pow_const 2
  have hb (z : AngularIndex × AngularIndex) : ‖f z‖ ≤ K.bound ^ 2 := by
    rw [Real.norm_of_nonneg (show 0 ≤ f z from sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (K.entry_le z.1 z.2) 2
  change deflection (orderedExponential c A t) t = (t ^ 2)⁻¹ * ∫ z, f z ∂angularPhase.prod angularPhase
  rw [phase_pair_integral f hm hb]
  unfold deflection
  congr 1
  apply integral_congr_ae
  filter_upwards with v
  apply integral_congr_ae
  filter_upwards with u
  simp only [f, K, deflectionWeighted, orderedExponentialFibre, AngularKernel.boundedFibre,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]

/-- Deflection is the scaled squared norm of the weighted kernel in product L². -/
theorem orderedExponential_deflection_eq_norm_sq (c : Constants) (A : CollisionData) (t : ℝ)
    (ht : 0 < t) :
    let K := deflectionWeighted (orderedExponentialFibre c A t ht)
    deflection (orderedExponential c A t) t = (t ^ 2)⁻¹ *
      ‖(deflectionWeighted_memLp (orderedExponentialFibre c A t ht)).toLp
        (Function.uncurry K.value)‖ ^ 2 := by
  dsimp only
  rw [orderedExponential_deflection c A t ht]
  congr 1
  let K := deflectionWeighted (orderedExponentialFibre c A t ht)
  let h := deflectionWeighted_memLp (orderedExponentialFibre c A t ht)
  let k := h.toLp (Function.uncurry K.value)
  change (∫ z, ‖K.value z.1 z.2‖ ^ 2 ∂angularPhase.prod angularPhase) = ‖k‖ ^ 2
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) k k)]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with z hz
  change k z = K.value z.1 z.2 at hz
  rw [inner_self_eq_norm_sq_to_K, hz]
  change ‖K.value z.1 z.2‖ ^ 2 = (((‖K.value z.1 z.2‖ : ℝ) : ℂ) ^ 2).re
  rw [← Complex.ofReal_pow, Complex.ofReal_re]


end QG.Scalar.Scattering
