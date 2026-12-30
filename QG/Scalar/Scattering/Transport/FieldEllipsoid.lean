import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedAngleNull
import QG.Scalar.Scattering.SoftLimits.Packets.MarkMeasurable
import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornCosineLaw
import QG.Scalar.Scattering.PhaseSpace.PairBoostScreen
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Noncritical angular orbits for the sum of two shifted energies. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private poleCosine poleCosine_measurable cosineDensity poleCosine_push
  from QG.Scalar.Scattering.Trees.Recoil.MixedRestBornCosineLaw
open private markMeasurable_mass markMeasurable_boost from QG.Scalar.Scattering.SoftLimits.Packets.MarkMeasurable

private local instance : IsFiniteMeasure phaseTwo :=
  ⟨by rw [phaseTwo_univ_eq]; exact ENNReal.ofReal_lt_top⟩

private theorem fieldEllipsoid_solid_inner_ne (w : Space3) (hw : w ≠ 0) (k : ℝ) :
    ∀ᵐ l : Angle ∂solid, ⟪l.val, w⟫_ℝ ≠ k := by
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  let u : Angle := ⟨‖w‖⁻¹ • w, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)), inv_mul_cancel₀ hn]⟩
  have hu : ‖w‖ • u.val = w := by
    change ‖w‖ • (‖w‖⁻¹ • w) = w
    rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  have hmap : ∀ᵐ x ∂Measure.map (poleCosine u) phaseTwo, x ≠ k / ‖w‖ := by
    rw [poleCosine_push, cosineDensity, ae_iff]
    simp only [not_ne_iff, ofPred_eq_eq_singleton, Measure.smul_apply]
    rw [Measure.restrict_apply (measurableSet_singleton _),
      measure_mono_null inter_subset_left (measure_singleton _), smul_zero]
  have hae := (ae_map_iff (poleCosine_measurable u).aemeasurable
    (measurableSet_singleton (k / ‖w‖)).compl).mp hmap
  have hphase : ∀ᵐ l : Angle ∂phaseTwo, ⟪l.val, w⟫_ℝ ≠ k := by
    filter_upwards [hae] with l hl
    intro he
    have he' : ‖w‖ * poleCosine u l = k := by
      rw [poleCosine, ← real_inner_smul_left, hu, real_inner_comm]
      exact he
    exact hl ((eq_div_iff hn).2 (by rw [mul_comm]; exact he'))
  change ∀ᵐ l : Angle ∂(ENNReal.ofReal (32 * Real.pi ^ 2)⁻¹ • solid), _ at hphase
  exact (Measure.ae_ennreal_smul_measure_iff (by positivity :
    ENNReal.ofReal (32 * Real.pi ^ 2)⁻¹ ≠ 0)).mp hphase

/-- Each direction cosine level set of a nonzero velocity is volume-null. -/
private theorem fieldEllipsoid_ae_direction_ne (w : Space3) (hw : w ≠ 0) (k : ℝ) :
    ∀ᵐ z : Space3 ∂volume, ⟪z, w⟫_ℝ / ‖z‖ ≠ k := by
  let ρ := Measure.volumeIoiPow (Module.finrank ℝ Space3 - 1)
  have hm : Measurable (fun p : Angle × Ioi (0 : ℝ) => ⟪p.1.val, w⟫_ℝ) := by fun_prop
  have hp : ∀ᵐ p ∂solid.prod ρ, ⟪p.1.val, w⟫_ℝ ≠ k := by
    exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm measurable_const).compl).mpr
      ((fieldEllipsoid_solid_inner_ne w hw k).mono fun _ hl => Eventually.of_forall fun _ => hl)
  have hpolar := (volume : Measure Space3).measurePreserving_homeomorphUnitSphereProd
  have hs : ∀ᵐ z : ↑(({(0 : Space3)} : Set Space3)ᶜ) ∂Measure.comap Subtype.val volume,
      ⟪z.val, w⟫_ℝ / ‖z.val‖ ≠ k := by
    filter_upwards [hpolar.quasiMeasurePreserving.ae hp] with z hz
    simpa only [homeomorphUnitSphereProd_apply_fst_coe, real_inner_smul_left, inv_mul_eq_div] using hz
  have hr := (ae_restrict_iff_subtype (μ := (volume : Measure Space3))
    (p := fun z => ⟪z, w⟫_ℝ / ‖z‖ ≠ k) (measurableSet_singleton (0 : Space3)).compl).2 hs
  rwa [restrict_compl_singleton] at hr

private theorem fieldEllipsoid_norm_deriv {f : ℝ → Space3} {v : Space3}
    (hf : HasStrictDerivAt f v 0) (hne : f 0 ≠ 0) :
    HasStrictDerivAt (fun s => ‖f s‖) (⟪f 0,v⟫_ℝ / ‖f 0‖) 0 := by
  have hsq : HasStrictDerivAt (fun s => ‖f s‖ ^ 2) (2 * ⟪f 0,v⟫_ℝ) 0 := by
    have h := (hasStrictFDerivAt_norm_sq (f 0)).comp_hasStrictDerivAt 0 hf
    change HasStrictDerivAt (fun s => ‖f s‖ ^ 2) _ 0 at h
    simpa only [two_smul, add_apply, innerSL_apply_apply, two_mul] using h
  have h := hsq.sqrt (pow_ne_zero _ (norm_ne_zero_iff.mpr hne))
  simpa only [Real.sqrt_sq (norm_nonneg _), mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
    using h

private def fieldEllipsoidShifted (P : Four) (a : Space3) (l : Angle) (j : Fin 2) : Space3 :=
  boostedRestPair P l j + a

private def fieldEllipsoidVelocity (P : Four) (w : Space3) : Space3 :=
  (boostTo P (0, (invariantMass P / 2) • w)).2

private def fieldEllipsoidDerivative (V : Angle → Space3) (P : Four)
    (a b : Space3) (l : Angle) : ℝ :=
  let x := fieldEllipsoidShifted P a l 0
  let y := fieldEllipsoidShifted P b l 1
  let w := fieldEllipsoidVelocity P (V l)
  ⟪x, w⟫_ℝ / ‖x‖ + ⟪y, -w⟫_ℝ / ‖y‖

private def fieldEllipsoidRegular (V : Angle → Space3) (P : Four)
    (a b : Space3) (l : Angle) : Prop :=
  fieldEllipsoidShifted P a l 0 ≠ 0 ∧ fieldEllipsoidShifted P b l 1 ≠ 0 ∧
    fieldEllipsoidDerivative V P a b l ≠ 0

private theorem fieldEllipsoid_regular_measurable {Ω : Type} [MeasurableSpace Ω]
    (V : Angle → Space3) (hv : Measurable V) {P : Ω → Four} {a b : Ω → Space3} {l : Ω → Angle}
    (hP : Measurable P) (ha : Measurable a) (hb : Measurable b) (hl : Measurable l) :
    MeasurableSet {q | fieldEllipsoidRegular V (P q) (a q) (b q) (l q)} := by
  have hmPair := measurable_boostedRestPair.comp (hP.prodMk hl)
  have hmFirst : Measurable (fun q => fieldEllipsoidShifted (P q) (a q) (l q) 0) :=
    ((measurable_pi_apply 0).comp hmPair).add ha
  have hmSecond : Measurable (fun q => fieldEllipsoidShifted (P q) (b q) (l q) 1) :=
    ((measurable_pi_apply 1).comp hmPair).add hb
  have hmVelocity : Measurable (fun q => fieldEllipsoidVelocity (P q) (V (l q))) :=
    (markMeasurable_boost hP
      (measurable_const.prodMk (((markMeasurable_mass hP).div_const 2).smul (hv.comp hl)))).snd
  have hmDeriv : Measurable (fun q => fieldEllipsoidDerivative V (P q) (a q) (b q) (l q)) :=
    ((hmFirst.inner hmVelocity).div hmFirst.norm).add ((hmSecond.inner hmVelocity.neg).div hmSecond.norm)
  change MeasurableSet ({q | fieldEllipsoidShifted (P q) (a q) (l q) 0 = 0}ᶜ ∩
    ({q | fieldEllipsoidShifted (P q) (b q) (l q) 1 = 0}ᶜ ∩
      {q | fieldEllipsoidDerivative V (P q) (a q) (b q) (l q) = 0}ᶜ))
  exact (measurableSet_eq_fun hmFirst measurable_const).compl.inter
    ((measurableSet_eq_fun hmSecond measurable_const).compl.inter
      (measurableSet_eq_fun hmDeriv measurable_const).compl)

private theorem fieldEllipsoid_atTotal
    (R : ℝ → Angle → Angle) (V : Angle → Space3)
    (h0 : ∀ l, R 0 l = l) (hv : Measurable V) (hne : ∀ᵐ l ∂phaseTwo, V l ≠ 0)
    (hd : ∀ l, HasStrictDerivAt (fun s => (R s l).val) (V l) 0)
    (P : Four) (hP : P ∈ futureCone) (b : Space3) :
    (∀ᵐ a : Space3 ∂volume, ∀ᵐ l ∂phaseTwo, fieldEllipsoidRegular V P a b l) ∧
    ∀ (a : Space3) (l : Angle), fieldEllipsoidRegular V P a b l → ∃ d : ℝ, d ≠ 0 ∧ HasStrictDerivAt
      (fun s => ‖boostedRestPair P (R s l) 0 + a‖ + ‖boostedRestPair P (R s l) 1 + b‖) d 0 := by
  let L := pairBoost P hP
  let S := (ContinuousLinearMap.snd ℝ ℝ Space3).comp
    L.L.toContinuousLinearEquiv.toContinuousLinearMap
  let A := S.comp (ContinuousLinearMap.inr ℝ ℝ Space3)
  let r := invariantMass P / 2
  let c := S (r, 0)
  have hr : 0 < r := half_pos (invariantMass_pos_of_future P hP)
  have hInjective : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).2
    intro w hw
    change (L.L (0, w)).2 = 0 at hw
    have hm := L.metric (0, w) (0, w)
    simp only [minkowski, hw, inner_zero_right, add_zero,
      real_inner_self_eq_norm_sq] at hm
    have hn : ‖w‖ = 0 := by nlinarith only [hm, sq_nonneg (L.L (0, w)).1, sq_nonneg ‖w‖]
    exact norm_eq_zero.mp hn
  have hLeg (j : Fin 2) (l : Angle) :
      boostedRestPair P l j = c + A (opposite (invariantMass P) l.val j) := by
    have hunit : ‖l.val‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using l.property
    have hnorm : ‖opposite (invariantMass P) l.val j‖ = r := by
      fin_cases j <;> simp [opposite, r, norm_smul, hunit, abs_of_pos (invariantMass_pos_of_future P hP)]
    change S (‖opposite (invariantMass P) l.val j‖, opposite (invariantMass P) l.val j) = _
    rw [hnorm]
    have he : (r, opposite (invariantMass P) l.val j) =
        (r, 0) + (0, opposite (invariantMass P) l.val j) := by
      rw [Prod.mk_add_mk, add_zero, zero_add]
    rw [he, map_add]
    rfl
  have hFirst (l : Angle) : boostedRestPair P l 0 = c + r • A l.val := by
    rw [hLeg]
    exact congrArg (c + ·) (map_smul A r l.val)
  have hSecond (l : Angle) : boostedRestPair P l 1 = c + (-r) • A l.val := by
    rw [hLeg]
    rw [show opposite (invariantMass P) l.val 1 = (-r) • l.val by
      simp [opposite, r, neg_div], map_smul]
  let X (a : Space3) (l : Angle) := c + r • A l.val + a
  let Y (l : Angle) := c + (-r) • A l.val + b
  let W (l : Angle) := r • A (V l)
  let d (a : Space3) (l : Angle) :=
    ⟪X a l, W l⟫_ℝ / ‖X a l‖ + ⟪Y l, -W l⟫_ℝ / ‖Y l‖
  have hY : ∀ᵐ l ∂phaseTwo, Y l ≠ 0 := by
    by_cases h : ∃ l, Y l = 0
    · obtain ⟨l₀, hl₀⟩ := h
      have hae : ∀ᵐ l ∂phaseTwo, l ≠ l₀ := by
        rw [ae_iff]
        simpa only [not_ne_iff, ofPred_eq_eq_singleton] using phaseTwo_singleton_zero l₀
      filter_upwards [hae] with l hl
      intro hz
      apply hl
      apply Subtype.ext
      apply hInjective
      have he : (-r) • A l.val = (-r) • A l₀.val :=
        add_left_cancel (add_right_cancel (hz.trans hl₀.symm))
      exact (smul_right_injective Space3 (neg_ne_zero.mpr hr.ne')) he
    · exact Eventually.of_forall fun l hl => h ⟨l, hl⟩
  have hLocal (a : Space3) (l : Angle) :
      fieldEllipsoidRegular V P a b l ↔ X a l ≠ 0 ∧ Y l ≠ 0 ∧ d a l ≠ 0 := by
    have hw : fieldEllipsoidVelocity P (V l) = W l := map_smul A r (V l)
    have hx : fieldEllipsoidShifted P a l 0 = X a l := by
      change boostedRestPair P l 0 + a = _
      rw [hFirst]
    have hy : fieldEllipsoidShifted P b l 1 = Y l := by
      change boostedRestPair P l 1 + b = _
      rw [hSecond]
    simp only [fieldEllipsoidRegular, fieldEllipsoidDerivative, hx, hy, hw, d]
  constructor
  · have hmFibre : MeasurableSet {p : Space3 × Angle | fieldEllipsoidRegular V P p.1 b p.2} :=
      fieldEllipsoid_regular_measurable V hv measurable_const measurable_fst measurable_const measurable_snd
    apply (Measure.ae_ae_comm hmFibre).mpr
    filter_upwards [hne, hY] with l hl hyl
    have hw : W l ≠ 0 :=
      smul_ne_zero hr.ne' (fun h => hl (hInjective (h.trans A.map_zero.symm)))
    let k := -(⟪Y l, -W l⟫_ℝ / ‖Y l‖)
    have hdir := fieldEllipsoid_ae_direction_ne (W l) hw k
    have hz : ∀ᵐ z : Space3 ∂volume, z ≠ 0 := by
      rw [ae_iff]
      simpa only [not_ne_iff, ofPred_eq_eq_singleton] using measure_singleton (0 : Space3)
    have hTrans := (measurePreserving_add_left (volume : Measure Space3)
      (c + r • A l.val)).quasiMeasurePreserving
    filter_upwards [hTrans.ae hz, hTrans.ae hdir] with a ha hda
    apply (hLocal a l).2
    refine ⟨ha, hyl, ?_⟩
    intro he
    exact hda (eq_neg_of_add_eq_zero_left he)
  · intro a l hl
    obtain ⟨hx, hy, hdne⟩ := (hLocal a l).1 hl
    have hA := A.hasStrictFDerivAt.comp_hasStrictDerivAt 0 (hd l)
    have hF : HasStrictDerivAt (fun s => boostedRestPair P (R s l) 0 + a) (W l) 0 := by
      simpa only [Pi.smul_apply, Function.comp_apply, hFirst, W] using
        ((hA.const_smul r).const_add c).add_const a
    have hG : HasStrictDerivAt (fun s => boostedRestPair P (R s l) 1 + b) (-W l) 0 := by
      simpa only [Pi.smul_apply, Function.comp_apply, hSecond, W, neg_smul] using
        ((hA.const_smul (-r)).const_add c).add_const b
    have hx₀ : boostedRestPair P (R 0 l) 0 + a = X a l := by rw [h0, hFirst]
    have hy₀ : boostedRestPair P (R 0 l) 1 + b = Y l := by rw [h0, hSecond]
    refine ⟨d a l, hdne, ?_⟩
    have hh := (fieldEllipsoid_norm_deriv hF (hx₀ ▸ hx)).add
      (fieldEllipsoid_norm_deriv hG (hy₀ ▸ hy))
    change HasStrictDerivAt
      (fun s => ‖boostedRestPair P (R s l) 0 + a‖ + ‖boostedRestPair P (R s l) 1 + b‖) _ 0 at hh
    rw [hx₀, hy₀] at hh
    exact hh

/-- A measurable set of total momenta and shifts with noncritical angular
orbits, conull in the first shift at each timelike total and second shift. -/
theorem fieldEllipsoid_good
    (R : ℝ → Angle → Angle) (V : Angle → Space3)
    (h0 : ∀ l, R 0 l = l) (hv : Measurable V) (hne : ∀ᵐ l ∂phaseTwo, V l ≠ 0)
    (hd : ∀ l, HasStrictDerivAt (fun s => (R s l).val) (V l) 0) :
    ∃ G : Set (Four × Space3 × Space3), MeasurableSet G ∧
      (∀ P ∈ futureCone, ∀ b : Space3, ∀ᵐ a : Space3 ∂volume, (P, a, b) ∈ G) ∧
      ∀ (P : Four) (a b : Space3), P ∈ futureCone → (P, a, b) ∈ G →
        ∀ᵐ l ∂phaseTwo, ∃ d : ℝ, d ≠ 0 ∧ HasStrictDerivAt
          (fun s => ‖boostedRestPair P (R s l) 0 + a‖ + ‖boostedRestPair P (R s l) 1 + b‖) d 0 := by
  let G : Set (Four × Space3 × Space3) :=
    {t | ∀ᵐ l ∂phaseTwo, fieldEllipsoidRegular V t.1 t.2.1 t.2.2 l}
  have hmJoint : MeasurableSet {q : (Four × Space3 × Space3) × Angle |
      fieldEllipsoidRegular V q.1.1 q.1.2.1 q.1.2.2 q.2} := by
    apply fieldEllipsoid_regular_measurable V hv <;> fun_prop
  have hmG : MeasurableSet G := by
    have hm := measurable_measure_prodMk_left (ν := phaseTwo) hmJoint.compl
    exact measurableSet_eq_fun hm measurable_const
  refine ⟨G, hmG, fun P hP b => (fieldEllipsoid_atTotal R V h0 hv hne hd P hP b).1, ?_⟩
  intro P a b hP ha
  change ∀ᵐ l ∂phaseTwo, fieldEllipsoidRegular V P a b l at ha
  exact ha.mono (fun l hl => (fieldEllipsoid_atTotal R V h0 hv hne hd P hP b).2 a l hl)

/-- For a nonzero angular orbit velocity, almost every first shift gives a
nonzero strict derivative of the sum of both shifted boosted energies. -/
theorem fieldEllipsoid_noncritical
    (R : ℝ → Angle → Angle) (V : Angle → Space3)
    (h0 : ∀ l, R 0 l = l) (hv : Measurable V) (hne : ∀ᵐ l ∂phaseTwo, V l ≠ 0)
    (hd : ∀ l, HasStrictDerivAt (fun s => (R s l).val) (V l) 0)
    (P : Four) (hP : P ∈ futureCone) (b : Space3) :
    ∀ᵐ a : Space3 ∂volume, ∀ᵐ l ∂phaseTwo, ∃ d : ℝ, d ≠ 0 ∧
      HasStrictDerivAt
        (fun s => ‖boostedRestPair P (R s l) 0 + a‖ + ‖boostedRestPair P (R s l) 1 + b‖) d 0 := by
  obtain ⟨G, _, hae, hderiv⟩ := fieldEllipsoid_good R V h0 hv hne hd
  exact (hae P hP b).mono fun a ha => hderiv P a b hP ha

end QG.Scalar.Scattering
