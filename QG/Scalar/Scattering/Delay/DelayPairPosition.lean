import QG.Scalar.Scattering.Delay.DelayPairChart
import QG.Scalar.Scattering.Delay.DelayFourierLp
import QG.Scalar.Scattering.Radial.RadialPositionLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Pair position localization for a Cartesian two-body momentum wave. -/

noncomputable section

open MeasureTheory Filter Set
open scoped Topology FourierTransform InnerProductSpace ENNReal

namespace QG.Scalar.Scattering

open ScalarModel Canonical.LogMass

local instance delayPairPositionPhaseFinite : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private theorem norm_cis_delay (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_I_mul_ofReal x

private theorem cis_add_delay (x y : ℝ) : cis (x + y) = cis x * cis y := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem measurable_cis_delay {X : Type*} [MeasurableSpace X] {f : X → ℝ}
    (hf : Measurable f) : Measurable (fun x => cis (f x)) :=
  Complex.continuous_exp.measurable.comp
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hf))

def delayLegMomentum (f : Space3 → ℂ) (t : ℝ) (k : Space3) : ℂ :=
  cis (-(t * ‖k‖)) * f k

def delayLegPosition (f : Space3 → ℂ) (t : ℝ) : Space3 → ℂ :=
  𝓕⁻ (delayLegMomentum f t)

/-- Partial inverse Fourier integral at fixed Cartesian total momentum.
The relative position is dual to the first momentum. -/
def delayPartialPosition (F : Space3 × Space3 → ℂ) (t : ℝ) (P x : Space3) : ℂ :=
  ∫ k, cis (-(t * (‖k‖ + ‖P - k‖))) * (cis ((2 * Real.pi) * ⟪k, x⟫_ℝ) * F (P, k))

private theorem delayPartialPosition_aestronglyMeasurable
    {F : Space3 × Space3 → ℂ} (hF : Measurable F) (t : ℝ) :
    AEStronglyMeasurable (fun z : Space3 × Space3 => delayPartialPosition F t z.1 z.2)
      ((volume : Measure Space3).prod volume) := by
  have htime : Measurable (fun w : (Space3 × Space3) × Space3 =>
      -(t * (‖w.2‖ + ‖w.1.1 - w.2‖))) := by fun_prop
  have hpos : Measurable (fun w : (Space3 × Space3) × Space3 =>
      (2 * Real.pi) * ⟪w.2, w.1.2⟫_ℝ) := by fun_prop
  exact ((measurable_cis_delay htime).mul ((measurable_cis_delay hpos).mul
    (hF.comp (measurable_fst.fst.prodMk measurable_snd)))).aestronglyMeasurable.integral_prod_right'

private theorem delayPartialPosition_norm_le (F : Space3 × Space3 → ℂ) (t : ℝ)
    (P x : Space3) (hF : Integrable (fun k => F (P, k))) :
    ‖delayPartialPosition F t P x‖ ≤ ∫ k, ‖F (P, k)‖ := by
  apply norm_integral_le_of_norm_le hF.norm
  exact Eventually.of_forall fun k => by simp only [norm_mul, norm_cis_delay, one_mul, le_refl]

private theorem delayFirstMomentum_energy (ϑ : Cutoff) (P : Space3) (z : Angle × ℝ) :
    ‖delayFirstMomentum ϑ P z‖ + ‖P - delayFirstMomentum ϑ P z‖ =
      (momentumAt ϑ P z.2).1 := by
  let q := boostedRestPair (momentumAt ϑ P z.2) z.1
  have htotal : total q = momentumAt ϑ P z.2 :=
    total_boostedRestPair (momentumAt ϑ P z.2) (momentumAt_future ϑ P z.2) z.1
  have hsum : total q = nullVec (q 0) + nullVec (q 1) := Fin.sum_univ_two _
  have hspatial := congrArg (fun Q : Four => Q.2) htotal
  rw [hsum] at hspatial
  change q 0 + q 1 = P at hspatial
  have htime := congrArg (fun Q : Four => Q.1) htotal
  rw [hsum] at htime
  change ‖q 0‖ + ‖q 1‖ = (momentumAt ϑ P z.2).1 at htime
  change ‖q 0‖ + ‖P - q 0‖ = _
  have hrest : P - q 0 = q 1 := by rw [← hspatial, add_sub_cancel_left]
  rw [hrest]
  exact htime

set_option maxHeartbeats 250000 in
/-- The exact fixed-total change of variables identifies the Cartesian
relative Fourier integral with the radial fibre limit. -/
theorem delayPartialPosition_eq_radial (ϑ : Cutoff) {F : Space3 × Space3 → ℂ}
    (hF : Measurable F) (t : ℝ) (P x : Space3)
    (hP : ∀ᵐ k : Space3 ∂volume, delayCartesianPair P k ∈ pairTimelike)
    (hI : Integrable (fun k => F (P, k))) :
    let f (z : Angle × ℝ) :=
      (delayPairJacobian ϑ P z : ℂ) * F (P, delayFirstMomentum ϑ P z)
    Integrable f (phaseTwo.prod volume) ∧
      delayPartialPosition F t P x = relativePairPosition ϑ P f t x := by
  intro f
  let D (z : Angle × ℝ) := ENNReal.ofReal (delayPairJacobian ϑ P z)
  have hD : Measurable D := (delayPairChart_measurable ϑ P).2
  have hrealD (z : Angle × ℝ) : (D z).toReal = delayPairJacobian ϑ P z :=
    ENNReal.toReal_ofReal (delayPairJacobian_pos ϑ P z).le
  have hfin : ∀ᵐ z ∂phaseTwo.prod volume, D z < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hmp := delayFirstMomentum_preserving ϑ P hP
  let U (k : Space3) := F (P, k)
  have hI' : Integrable (U ∘ delayFirstMomentum ϑ P) ((phaseTwo.prod volume).withDensity D) :=
    hmp.integrable_comp_of_integrable (g := U) hI
  refine ⟨?_, ?_⟩
  · simpa only [hrealD, Complex.real_smul, U, Function.comp_apply] using
      (integrable_withDensity_iff_integrable_smul' hD hfin).mp hI'
  let G (k : Space3) :=
    cis (-(t * (‖k‖ + ‖P - k‖))) * (cis ((2 * Real.pi) * ⟪k, x⟫_ℝ) * F (P, k))
  have hmTime : Measurable (fun k : Space3 => -(t * (‖k‖ + ‖P - k‖))) := by fun_prop
  have hmPosition : Measurable (fun k : Space3 => (2 * Real.pi) * ⟪k, x⟫_ℝ) := by fun_prop
  have hmColumn : Measurable (fun k : Space3 => F (P, k)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have hG : Measurable G := (measurable_cis_delay hmTime).mul
    ((measurable_cis_delay hmPosition).mul hmColumn)
  have hchange : (∫ k, G k) = ∫ z, (D z).toReal • G (delayFirstMomentum ϑ P z)
      ∂phaseTwo.prod volume := by
    calc
      _ = ∫ k, G k ∂Measure.map (delayFirstMomentum ϑ P) ((phaseTwo.prod volume).withDensity D) := by
        rw [hmp.map_eq]
      _ = ∫ z, G (delayFirstMomentum ϑ P z) ∂(phaseTwo.prod volume).withDensity D :=
        integral_map hmp.measurable.aemeasurable (f := G) (by
          rw [hmp.map_eq]
          exact hG.aestronglyMeasurable)
      _ = _ := integral_withDensity_eq_integral_toReal_smul hD hfin _
  change (∫ k, G k) = _
  rw [hchange]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  change (D z).toReal • G (delayFirstMomentum ϑ P z) =
    cis (-(t * (momentumAt ϑ P z.2).1)) *
      (cis ((2 * Real.pi) * ⟪delayFirstMomentum ϑ P z, x⟫_ℝ) * f z)
  simp only [G, hrealD, Complex.real_smul, delayFirstMomentum_energy, f]
  ring

private theorem delayLegFourierIntegral (f : Space3 → ℂ) (t : ℝ) (x : Space3) :
    delayLegPosition f t x = ∫ k, cis ((2 * Real.pi) * ⟪k, x⟫_ℝ) * delayLegMomentum f t k := by
  rw [delayLegPosition, Real.fourierInv_eq']
  apply integral_congr_ae
  refine Eventually.of_forall fun k => ?_
  change Complex.exp _ • delayLegMomentum f t k = cis _ * delayLegMomentum f t k
  rw [smul_eq_mul]
  unfold cis
  rw [mul_comm Complex.I]

private theorem delayPairShearVolume :
    MeasurePreserving (fun z : Space3 × Space3 => (z.2, z.1 - z.2))
      ((volume : Measure Space3).prod volume) ((volume : Measure Space3).prod volume) := by
  simpa only [sub_eq_add_neg, add_comm] using
    (measurePreserving_prod_neg_add_swap (volume : Measure Space3) volume)

private theorem delayPairShearEmbedding :
    MeasurableEmbedding (fun z : Space3 × Space3 => (z.2, z.1 - z.2)) := by
  let e : Space3 × Space3 ≃ᵐ Space3 × Space3 :=
    { toEquiv :=
        { toFun := fun z => (z.2, z.1 - z.2)
          invFun := fun z => (z.2 + z.1, z.1)
          left_inv := fun _ => by simp
          right_inv := fun _ => by simp }
      measurable_toFun := measurable_snd.prodMk (measurable_fst.sub measurable_snd)
      measurable_invFun := (measurable_snd.add measurable_fst).prodMk measurable_fst }
  exact e.measurableEmbedding

/-- The inverse Fourier transform in total momentum recovers the two leg
coordinate product at positions `x + y` and `y`. -/
theorem delayPairPosition_fourierInv {f₀ f₁ : Space3 → ℂ}
    (h₀ : Integrable f₀) (h₁ : Integrable f₁) (t : ℝ) (x y : Space3) :
    𝓕⁻ (fun P => delayPartialPosition (fun z => f₀ z.2 * f₁ (z.1 - z.2)) t P x) y =
      delayLegPosition f₀ t (x + y) * delayLegPosition f₁ t y := by
  let A (k : Space3) := cis ((2 * Real.pi) * ⟪k, x + y⟫_ℝ) * delayLegMomentum f₀ t k
  let C (k : Space3) := cis ((2 * Real.pi) * ⟪k, y⟫_ℝ) * delayLegMomentum f₁ t k
  have hA : Integrable A := by
    refine h₀.mono (((measurable_cis_delay (by fun_prop)).aestronglyMeasurable.mul
      ((measurable_cis_delay (by fun_prop)).aestronglyMeasurable.mul
        h₀.aestronglyMeasurable))) ?_
    exact Eventually.of_forall fun _ => by simp [A, delayLegMomentum, norm_cis_delay]
  have hC : Integrable C := by
    refine h₁.mono (((measurable_cis_delay (by fun_prop)).aestronglyMeasurable.mul
      ((measurable_cis_delay (by fun_prop)).aestronglyMeasurable.mul
        h₁.aestronglyMeasurable))) ?_
    exact Eventually.of_forall fun _ => by simp [C, delayLegMomentum, norm_cis_delay]
  rw [delayLegFourierIntegral, delayLegFourierIntegral]
  change _ = (∫ q, A q) * ∫ q, C q
  rw [← integral_prod_mul A C]
  let G (z : Space3 × Space3) := A z.1 * C z.2
  change _ = ∫ z, G z ∂(volume : Measure Space3).prod volume
  let J (z : Space3 × Space3) := G (z.2, z.1 - z.2)
  refine Eq.trans ?_ (delayPairShearVolume.integral_comp delayPairShearEmbedding G)
  change _ = ∫ z, J z ∂(volume : Measure Space3).prod volume
  have hJ : Integrable J ((volume : Measure Space3).prod volume) :=
    delayPairShearVolume.integrable_comp_of_integrable
      (show Integrable G ((volume : Measure Space3).prod volume) from hA.mul_prod hC)
  rw [integral_prod J hJ]
  rw [Real.fourierInv_eq']
  apply integral_congr_ae
  refine Eventually.of_forall fun P => ?_
  dsimp only
  rw [smul_eq_mul, delayPartialPosition, ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun k => ?_
  rw [show Complex.exp ((2 * Real.pi * ⟪P, y⟫_ℝ : ℝ) * Complex.I) =
    cis ((2 * Real.pi) * ⟪P, y⟫_ℝ) by rw [cis, mul_comm]]
  have hp : (2 * Real.pi) * ⟪P, y⟫_ℝ + (2 * Real.pi) * ⟪k, x⟫_ℝ =
      (2 * Real.pi) * ⟪k, x + y⟫_ℝ + (2 * Real.pi) * ⟪P - k, y⟫_ℝ := by
    rw [inner_add_right, inner_sub_left]
    ring
  have ht : -(t * (‖k‖ + ‖P - k‖)) = -(t * ‖k‖) + -(t * ‖P - k‖) := by ring
  simp only [J, G, A, C, delayLegMomentum, ht, cis_add_delay]
  calc
    _ = cis ((2 * Real.pi) * ⟪P, y⟫_ℝ + (2 * Real.pi) * ⟪k, x⟫_ℝ) *
        (cis (-(t * ‖k‖)) * cis (-(t * ‖P - k‖)) * (f₀ k * f₁ (P - k))) := by
      rw [cis_add_delay]
      ring
    _ = _ := by rw [hp, cis_add_delay]; ring

private theorem boundedSupport_integrable {A E : Type*}
    [MeasurableSpace A] [NormedAddCommGroup E] {μ : Measure A} {S : Set A}
    (hS : μ S < ∞) {u : A → E} (hu : AEStronglyMeasurable u μ) {K : ℝ}
    (hK : ∀ x, ‖u x‖ ≤ K) (hzero : ∀ x, x ∉ S → u x = 0) : Integrable u μ :=
  IntegrableOn.integrable_of_forall_notMem_eq_zero
    (IntegrableOn.of_bound hS hu.restrict K (Eventually.of_forall hK)) hzero

private theorem delayPartialPosition_aestronglyMeasurable_left
    {F : Space3 × Space3 → ℂ} (hF : Measurable F) (t : ℝ) (x : Space3) :
    AEStronglyMeasurable (fun P => delayPartialPosition F t P x) volume := by
  have hp : Measurable (fun w : Space3 × Space3 => -(t * (‖w.2‖ + ‖w.1 - w.2‖))) :=
    by fun_prop
  have hx : Measurable (fun w : Space3 × Space3 => (2 * Real.pi) * ⟪w.2, x⟫_ℝ) :=
    by fun_prop
  exact ((measurable_cis_delay hp).mul
    ((measurable_cis_delay hx).mul hF)).aestronglyMeasurable.integral_prod_right'

private theorem delayPartialPosition_aestronglyMeasurable_right
    {F : Space3 × Space3 → ℂ} (hF : Measurable F) (t : ℝ) (P : Space3) :
    AEStronglyMeasurable (delayPartialPosition F t P) volume := by
  have hp : Measurable (fun w : Space3 × Space3 => -(t * (‖w.2‖ + ‖P - w.2‖))) :=
    by fun_prop
  have hx : Measurable (fun w : Space3 × Space3 => (2 * Real.pi) * ⟪w.2, w.1⟫_ℝ) :=
    by fun_prop
  exact ((measurable_cis_delay hp).mul ((measurable_cis_delay hx).mul
    (hF.comp (measurable_const.prodMk measurable_snd)))).aestronglyMeasurable.integral_prod_right'

theorem delayCompact_integrable {f : Space3 → ℂ} {R : ℝ} (hf : MemLp f 2 volume)
    (hs : ∀ k, k ∉ Metric.closedBall (0 : Space3) R → f k = 0) : Integrable f := by
  exact memLp_one_iff_integrable.mp
    (hf.mono_exponent_of_measure_support_ne_top hs measure_closedBall_lt_top.ne (by norm_num))

theorem delayLegPosition_normSq {f : Space3 → ℂ} (h₁ : Integrable f)
    (h₂ : MemLp f 2 volume) (t : ℝ) :
    MemLp (delayLegPosition f t) 2 volume ∧
    (∫ z : Space3, ‖delayLegPosition f t z‖ ^ 2) = ∫ k : Space3, ‖f k‖ ^ 2 := by
  have hm : Measurable (fun k : Space3 => cis (-(t * ‖k‖))) :=
    measurable_cis_delay (by fun_prop)
  have hn (k : Space3) : ‖delayLegMomentum f t k‖ = ‖f k‖ := by
    simp [delayLegMomentum, norm_cis_delay]
  have ht₁ : Integrable (delayLegMomentum f t) :=
    h₁.mono (hm.aestronglyMeasurable.mul h₁.aestronglyMeasurable)
      (Eventually.of_forall fun k => (hn k).le)
  have ht₂ : MemLp (delayLegMomentum f t) 2 volume :=
    Recognition.bbTimes ⟨hm, 1, fun k => (norm_cis_delay _).le⟩ h₂
  let F := ht₂.toLp (delayLegMomentum f t)
  let G := (Lp.fourierTransformₗᵢ Space3 ℂ).symm F
  have he : ⇑G =ᵐ[volume] delayLegPosition f t := fourierInv_Lp_ae ht₁ ht₂
  refine ⟨MemLp.ae_eq he (Lp.memLp G), ?_⟩
  calc
    _ = ∫ z, ‖G z‖ ^ 2 :=
      integral_congr_ae (he.mono fun z h => congrArg (fun a : ℂ => ‖a‖ ^ 2) h.symm)
    _ = ‖G‖ ^ 2 := by
      have h := Recognition.sqNorm (Lp.memLp G)
      rw [Recognition.sqRepEq (Lp.memLp G), Lp.toLp_coeFn] at h
      exact h.symm
    _ = ‖F‖ ^ 2 := by rw [show ‖G‖ = ‖F‖ from (Lp.fourierTransformₗᵢ Space3 ℂ).symm.norm_map F]
    _ = _ := by
      have h := Recognition.sqNorm ht₂
      rw [Recognition.sqRepEq ht₂] at h
      change ‖F‖ ^ 2 = _ at h
      rw [h]
      simp_rw [hn]

theorem delayLegPosition_memLp {f : Space3 → ℂ} (h₁ : Integrable f)
    (h₂ : MemLp f 2 volume) (t : ℝ) : MemLp (delayLegPosition f t) 2 volume :=
  (delayLegPosition_normSq h₁ h₂ t).1

/-- The relative position multiplier vanishes for two free Cartesian legs.
Bounded finite momentum supports give the dense input class. -/
theorem delayLegPair_bump_tendsto (ϑ : Cutoff) (g : Canonical.RadialDelay.Bump)
    {scale : ℝ} (hscale : scale ≠ 0) {f₀ f₁ : Space3 → ℂ}
    (hm₀ : Measurable f₀) (hm₁ : Measurable f₁) {R : ℝ}
    (h₂₀ : MemLp f₀ 2 volume) (h₂₁ : MemLp f₁ 2 volume)
    (hs₀ : ∀ k, k ∉ Metric.closedBall (0 : Space3) R → f₀ k = 0)
    (hs₁ : ∀ k, k ∉ Metric.closedBall (0 : Space3) R → f₁ k = 0) :
    Tendsto (fun t : ℝ => ∫ z : Space3 × Space3,
      ‖(g.g (scale • (z.1 - z.2)) : ℂ) *
        (delayLegPosition f₀ t z.1 * delayLegPosition f₁ t z.2)‖ ^ 2
        ∂(volume : Measure Space3).prod volume) (cocompact ℝ) (𝓝 0) := by
  let F (z : Space3 × Space3) := f₀ z.2 * f₁ (z.1 - z.2)
  let A (t : ℝ) (P x : Space3) := delayPartialPosition F t P x
  let Pball := Metric.closedBall (0 : Space3) (2 * R)
  let b (x : Space3) : ℂ := g.g (scale • x)
  have hb : Continuous b := Complex.continuous_ofReal.comp
    (g.g.continuous.comp (continuous_const_smul scale))
  have hb2 : Integrable (fun x => ‖b x‖ ^ 2) := by
    simpa only [b, Complex.norm_real] using
      (((g.g.memLp 2 volume).integrable_norm_pow (by norm_num)).comp_smul hscale)
  have hF : Measurable F :=
    (hm₀.comp measurable_snd).mul (hm₁.comp (measurable_fst.sub measurable_snd))
  have hZP (P k) (hP : P ∉ Pball) : F (P, k) = 0 := by
    by_cases hk : k ∈ Metric.closedBall (0 : Space3) R
    · have hn : P - k ∉ Metric.closedBall (0 : Space3) R := by
        intro hPk
        apply hP
        rw [Metric.mem_closedBall, dist_zero_right] at hk hPk ⊢
        calc
          ‖P‖ = ‖k + (P - k)‖ := by rw [add_sub_cancel]
          _ ≤ ‖k‖ + ‖P - k‖ := norm_add_le _ _
          _ ≤ 2 * R := by linarith
      simp [F, hs₁ (P - k) hn]
    · simp [F, hs₀ k hk]
  have hshift (P : Space3) : MemLp (fun k => f₁ (P - k)) 2 volume :=
    h₂₁.comp_measurePreserving (volume.measurePreserving_sub_left P)
  have hI (P : Space3) : Integrable (fun k => F (P, k)) :=
    h₂₀.integrable_mul (hshift P)
  let K := (∫ k, ‖f₀ k‖ ^ 2 / 2) + ∫ k, ‖f₁ k‖ ^ 2 / 2
  have hKpos : 0 ≤ K :=
    add_nonneg (integral_nonneg fun _ => by positivity)
      (integral_nonneg fun _ => by positivity)
  have hA (t P x) : ‖A t P x‖ ≤ K := by
    apply (delayPartialPosition_norm_le F t P x (hI P)).trans
    have hpres : MeasurePreserving (fun k : Space3 => P - k) volume volume :=
      volume.measurePreserving_sub_left P
    calc
      _ ≤ ∫ k, ‖f₀ k‖ ^ 2 / 2 + ‖f₁ (P - k)‖ ^ 2 / 2 := by
        refine integral_mono_ae (hI P).norm
          (((h₂₀.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).div_const 2).add
            (((hshift P).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).div_const 2))
          (Eventually.of_forall fun k => ?_)
        simp only [F, norm_mul]
        nlinarith [sq_nonneg (‖f₀ k‖ - ‖f₁ (P - k)‖)]
      _ = K := by
        rw [integral_add ((h₂₀.integrable_norm_pow (by norm_num)).div_const 2)
          (((hshift P).integrable_norm_pow (by norm_num)).div_const 2)]
        congr 1
        calc
          _ = ∫ k, ‖f₁ k‖ ^ 2 / 2 ∂Measure.map (fun k : Space3 => P - k) volume :=
            (integral_map hpres.aemeasurable
              (hm₁.norm.pow_const 2 |>.div_const 2).aestronglyMeasurable).symm
          _ = _ := by rw [hpres.map_eq]
  have hAZ (t P x) (hP : P ∉ Pball) : A t P x = 0 := by
    simp [A, delayPartialPosition, hZP P _ hP]
  have hA1 (t x) : Integrable (fun P => A t P x) :=
    boundedSupport_integrable (S := Pball) measure_closedBall_lt_top
      (delayPartialPosition_aestronglyMeasurable_left hF t x) (fun P => hA t P x)
      (fun P hP => hAZ t P x hP)
  have hA2 (t x) : MemLp (fun P => A t P x) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm
      (delayPartialPosition_aestronglyMeasurable_left hF t x)).mpr ?_
    exact boundedSupport_integrable measure_closedBall_lt_top
      ((delayPartialPosition_aestronglyMeasurable_left hF t x).norm.pow 2)
      (fun P => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact
        pow_le_pow_left₀ (norm_nonneg _) (hA t P x) 2)
      (fun P hP => by
        change ‖A t P x‖ ^ 2 = 0
        rw [hAZ t P x hP, norm_zero]
        norm_num)
  have hfield (t : ℝ) :
      Integrable (fun z : Space3 × Space3 => ‖b z.2 * A t z.1 z.2‖ ^ 2)
        ((volume : Measure Space3).prod volume) := by
    let C (P : Space3) := Pball.indicator (fun _ => K ^ 2) P
    have hC : Integrable C := (integrableOn_const (μ := (volume : Measure Space3))
      (s := Pball) (C := K ^ 2) measure_closedBall_lt_top.ne).integrable_indicator
        measurableSet_closedBall
    refine (hC.mul_prod hb2).mono
      (((hb.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).mul
        (delayPartialPosition_aestronglyMeasurable hF t)).norm.pow 2) ?_
    refine Eventually.of_forall fun z => ?_
    by_cases hz : z.1 ∈ Pball
    · simp only [Real.norm_of_nonneg (sq_nonneg _), C, indicator_of_mem hz,
        norm_mul, mul_pow, mul_comm (K ^ 2)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hA t z.1 z.2) 2) (sq_nonneg _)
    · simp [C, hz, hAZ t z.1 z.2 hz]
  have hlim : Tendsto (fun t : ℝ => ∫ P : Space3, ∫ x : Space3, ‖b x * A t P x‖ ^ 2)
      (cocompact ℝ) (𝓝 0) := by
    let C (P : Space3) := Pball.indicator (fun _ => K ^ 2) P
    have hC : Integrable C := (integrableOn_const (μ := (volume : Measure Space3))
      (s := Pball) (C := K ^ 2) measure_closedBall_lt_top.ne).integrable_indicator
        measurableSet_closedBall
    let _ : (cocompact ℝ).IsCountablyGenerated := by
      rw [cocompact_eq_atBot_atTop]
      infer_instance
    rw [← integral_zero Space3 ℝ]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun P => C P * (∫ x : Space3, ‖b x‖ ^ 2))
      (Eventually.of_forall fun t => (hfield t).1.integral_prod_right') ?_
      (hC.mul_const _) ?_
    · exact Eventually.of_forall fun t => Eventually.of_forall fun P => by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _), ← integral_const_mul]
        apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
          (hb2.const_mul (C P))
        refine Eventually.of_forall fun x => ?_
        change ‖b x * A t P x‖ ^ 2 ≤ C P * ‖b x‖ ^ 2
        by_cases hP : P ∈ Pball
        · rw [norm_mul, mul_pow, show C P = K ^ 2 from indicator_of_mem hP _, mul_comm (K ^ 2)]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hA t P x) 2) (sq_nonneg _)
        · simp [C, hP, hAZ t P x hP]
    · filter_upwards [ae_delayCartesianPair_timelike] with P hP
      have hf := (delayPartialPosition_eq_radial ϑ hF 0 P 0 hP (hI P)).1
      refine (relativePairPosition_bump_normSq_tendsto g ϑ P hscale hf).congr fun t => ?_
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        dsimp only
        rw [show A t P x = _ from (delayPartialPosition_eq_radial ϑ hF t P x hP (hI P)).2]
  refine hlim.congr fun t => ?_
  have hn (x : Space3) : ∫ y : Space3,
      ‖b x * (delayLegPosition f₀ t (x + y) * delayLegPosition f₁ t y)‖ ^ 2 =
      ∫ P : Space3, ‖b x * A t P x‖ ^ 2 := by
    have hf0 := delayCompact_integrable h₂₀ hs₀
    have hf1 := delayCompact_integrable h₂₁ hs₁
    have hrep := (fourierInv_Lp_ae (hA1 t x) (hA2 t x)).mono fun y hy =>
      hy.trans (delayPairPosition_fourierInv hf0 hf1 t x y)
    have hnorm := (Lp.fourierTransformₗᵢ Space3 ℂ).symm.norm_map ((hA2 t x).toLp _)
    calc
      _ = ‖b x‖ ^ 2 * ∫ y : Space3, ‖delayLegPosition f₀ t (x + y) *
            delayLegPosition f₁ t y‖ ^ 2 := by simp_rw [norm_mul, mul_pow, integral_const_mul]
      _ = ‖b x‖ ^ 2 * ‖(𝓕⁻ (hA2 t x).toLp : Lp ℂ 2 (volume : Measure Space3))‖ ^ 2 := by
        congr 1
        let u : Lp ℂ 2 (volume : Measure Space3) := 𝓕⁻ (hA2 t x).toLp
        have hu := Recognition.sqNorm (Lp.memLp u)
        rw [Recognition.sqRepEq (Lp.memLp u), Lp.toLp_coeFn] at hu
        change _ = ‖u‖ ^ 2
        rw [hu]
        exact integral_congr_ae (hrep.mono fun _ h => congrArg (fun a : ℂ => ‖a‖ ^ 2) h.symm)
      _ = ‖b x‖ ^ 2 * ‖(hA2 t x).toLp _‖ ^ 2 := by rw [← hnorm]; rfl
      _ = _ := by rw [← Recognition.sqRepEq (hA2 t x), Recognition.sqNorm (hA2 t x)];
                  simp_rw [norm_mul, mul_pow, integral_const_mul]
  let Ψ (z : Space3 × Space3) := ‖b (z.1 - z.2) *
    (delayLegPosition f₀ t z.1 * delayLegPosition f₁ t z.2)‖ ^ 2
  let e : Space3 × Space3 ≃ᵐ Space3 × Space3 :=
    { toEquiv :=
        { toFun := fun z => (z.1 - z.2, z.2)
          invFun := fun z => (z.1 + z.2, z.2)
          left_inv := fun _ => by simp
          right_inv := fun _ => by simp }
      measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd
      measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_snd }
  have he : MeasurePreserving e ((volume : Measure Space3).prod volume)
      ((volume : Measure Space3).prod volume) := measurePreserving_sub_prod _ _
  have ψeq : (fun z : Space3 × Space3 => Ψ (e.symm z)) =
      fun z => ‖b z.1 *
        (delayLegPosition f₀ t (z.1 + z.2) * delayLegPosition f₁ t z.2)‖ ^ 2 := by
    funext z
    simp [Ψ, e]
  have hψ : Integrable (Ψ ∘ e.symm) ((volume : Measure Space3).prod volume) := by
    have hleg₀ := delayLegPosition_memLp (delayCompact_integrable h₂₀ hs₀) h₂₀ t
    have hleg₁ := delayLegPosition_memLp (delayCompact_integrable h₂₁ hs₁) h₂₁ t
    have h0 := hleg₀.integrable_norm_pow (by norm_num)
    have h1 := hleg₁.integrable_norm_pow (by norm_num)
    have hmain : Integrable Ψ ((volume : Measure Space3).prod volume) := by
      refine (h0.mul_prod h1).mono ?_ ?_
      · exact ((hb.aestronglyMeasurable.comp_measurable
            (measurable_fst.sub measurable_snd)).mul
          ((hleg₀.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst).mul
           (hleg₁.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd))).norm.pow 2
      · refine Eventually.of_forall fun z => ?_
        have hz := g.bounds (scale • (z.1 - z.2))
        change ‖Ψ z‖ ≤ ‖‖delayLegPosition f₀ t z.1‖ ^ 2 * ‖delayLegPosition f₁ t z.2‖ ^ 2‖
        change ‖‖(g.g (scale • (z.1 - z.2)) : ℂ) *
          (delayLegPosition f₀ t z.1 * delayLegPosition f₁ t z.2)‖ ^ 2‖ ≤ _
        rw [Real.norm_of_nonneg (sq_nonneg _),
          Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), ← mul_pow,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg hz.1]
        rw [← norm_mul (delayLegPosition f₀ t z.1) (delayLegPosition f₁ t z.2)]
        exact pow_le_pow_left₀ (mul_nonneg hz.1 (norm_nonneg _))
          (mul_le_of_le_one_left (norm_nonneg _) hz.2) 2
    exact (he.symm e).integrable_comp_of_integrable hmain
  change (∫ P : Space3, ∫ x : Space3, ‖b x * A t P x‖ ^ 2) = ∫ z, Ψ z
    ∂(volume : Measure Space3).prod volume
  calc
    _ = ∫ x : Space3, ∫ P : Space3, ‖b x * A t P x‖ ^ 2 :=
      integral_integral_swap (hfield t)
    _ = ∫ z, (Ψ ∘ e.symm) z ∂(volume : Measure Space3).prod volume := by
      rw [integral_prod _ hψ]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        calc
          _ = _ := (hn x).symm
          _ = _ := integral_congr_ae (Eventually.of_forall fun y =>
            (congrFun ψeq (x, y)).symm)
    _ = _ := (he.symm e).integral_comp e.symm.measurableEmbedding Ψ


end QG.Scalar.Scattering
