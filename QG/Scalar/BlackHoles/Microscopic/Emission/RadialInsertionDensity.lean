import QG.Scalar.BlackHoles.Microscopic.Emission.RadialDensity
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertSymmetry

/-! The full-shape measure and the explicit measurable polygon half-density
in the physical Cartesian chart. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical QG.Canonical.BindingRanges
open QG.Scalar.Binding
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Microscopic.RadialInsertion

open private coareaLength_pos coareaEnergy_eq vacancyMovingSlope vacancyMovingSlope_eq_deriv
  vacancyMovingEnergy_contDiffAt vacancyRestRate_continuous vacancyRestRate_lower
  from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyCoarea
open private shape_moved_scaled polygon_eq_moved from QG.Scalar.BlackHoles.Microscopic.Emission.RadialDensity
open private vacancyShape_neg from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertSymmetry

/-- The full normalized oriented shape of a free-leg direction. -/
def directionShape {n : ℕ} (u : VacancyDirection n) : Shell (n + 1) :=
  (∑ i, ‖vacancyRestClose u.val i‖)⁻¹ • vacancyRestClose u.val

private theorem directionShape_scale_pos (c : Constants) {n : ℕ} (u : VacancyDirection n) :
    0 < ∑ i, ‖vacancyRestClose u.val i‖ := by
  have h := vacancyRestRate_pos c u
  change 0 < Body.energy c (vacancyRestClose u.val) at h
  rw [coareaEnergy_eq] at h
  exact pos_of_mul_pos_right h (coareaLength_pos c).le

theorem directionShape_measurable (n : ℕ) : Measurable (directionShape (n := n)) := by
  have hclose : Continuous (fun u : VacancyDirection n => vacancyRestClose u.val) :=
    (vacancyRestClose_continuous n).comp continuous_subtype_val
  have hsum := continuous_finsetSum Finset.univ fun i _ =>
    ((continuous_apply i).comp hclose).norm
  exact hsum.measurable.inv.smul hclose.measurable

theorem directionShape_normalized (c : Constants) {n : ℕ} (u : VacancyDirection n) :
    directionShape u ∈ normalizedShapeSpace (n + 1) := by
  have hpos := directionShape_scale_pos c u
  constructor
  · simp only [directionShape, Pi.smul_apply, ← Finset.smul_sum, vacancyRestClose_sum, smul_zero]
  · change (∑ i, ‖directionShape u i‖) = 1
    simp only [directionShape, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      ← Finset.mul_sum, inv_mul_cancel₀ hpos.ne']

theorem shape_atTotals (c : Constants) {n : ℕ} {z : VacancyTotals}
    (hz : ‖z.2‖ < z.1) (u : VacancyDirection n) :
    BindingRanges.shape (vacancyMovingAtTotals c z u) = directionShape u :=
  shape_moved_scaled c z.2 (vacancyMovingRadius_spec c hz u).1
    (vacancyRestClose_sum u.val) (directionShape_scale_pos c u)

/-- The Jacobian left over after using the canonical polygon half-density,
pushed forward to full shape with its orientation. -/
def fullShapeMeasure (c : Constants) (n : ℕ) : Measure (Shell (n + 1)) :=
  Measure.map directionShape ((vacancyDirectionMeasure n).withDensity fun u =>
    ENNReal.ofReal ((c.length ^ 3)⁻¹ * (vacancyRestRate c u ^ (3 * n))⁻¹))

theorem lintegral_fullShape (c : Constants) {n : ℕ} {f : Shell (n + 1) → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ y, f y ∂fullShapeMeasure c n) =
      ENNReal.ofReal ((c.length ^ 3)⁻¹) *
        ∫⁻ u, ENNReal.ofReal ((vacancyRestRate c u ^ (3 * n))⁻¹) *
          f (directionShape u) ∂vacancyDirectionMeasure n := by
  have h : Measurable (fun u : VacancyDirection n =>
      ENNReal.ofReal ((c.length ^ 3)⁻¹ * (vacancyRestRate c u ^ (3 * n))⁻¹)) :=
    (measurable_const.mul ((vacancyRestRate_continuous c n).measurable.pow_const _).inv).ennreal_ofReal
  rw [fullShapeMeasure, lintegral_map hf (directionShape_measurable n)]
  have hg : Measurable (fun u : VacancyDirection n => f (directionShape u)) :=
    hf.comp (directionShape_measurable n)
  rw [lintegral_withDensity_eq_lintegral_mul _ h hg]
  simp only [ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg (coareaLength_pos c).le _)), Pi.mul_apply, mul_assoc]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

instance (c : Constants) (n : ℕ) : IsFiniteMeasure (fullShapeMeasure c n) where
  measure_univ_lt_top := by
    rw [← lintegral_one, lintegral_fullShape c measurable_const]
    simp only [mul_one]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((lintegral_mono (fun u => ENNReal.ofReal_le_ofReal
        (inv_anti₀ (pow_pos (coareaLength_pos c) _) (pow_le_pow_left₀
          (coareaLength_pos c).le (vacancyRestRate_lower c u) _)))).trans_lt ?_)
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- The derivative of physical energy with respect to the canonical
polygon radius, expressed pointwise at the labelled physical shell. -/
def polygonSlope {n : ℕ} (k : Shell n) : ℝ :=
  ∑ i, ⟪k i, BindingRanges.shape k i⟫_ℝ / ‖k i‖

/-- A measurable representative of the inverse polygon half-density. -/
def inverseHalfDensity (c : Constants) {n : ℕ} (k : Shell n) : ℝ :=
  Real.sqrt (polygonSlope k / (c.length * ∑ i, ‖centred k i‖) ^ (3 * n - 4))

theorem inverseHalfDensity_measurable (c : Constants) (n : ℕ) :
    Measurable (inverseHalfDensity c (n := n)) := by
  have hshape := vacancyShape_measurable n
  have hcenter (i : Fin n) : Measurable (fun k : Shell n => centred k i) := by
    unfold centred
    fun_prop
  have hSlope : Measurable (polygonSlope (n := n)) := by
    unfold polygonSlope
    refine Finset.measurable_sum _ fun i _ => ?_
    exact (((measurable_pi_apply i).inner ((measurable_pi_apply i).comp hshape)).div
      (measurable_pi_apply i).norm)
  have hsum : Measurable (fun k : Shell n => ∑ i, ‖centred k i‖) :=
    Finset.measurable_sum _ fun i _ => (hcenter i).norm
  exact Real.continuous_sqrt.measurable.comp
    (hSlope.div ((measurable_const.mul hsum).pow_const _))

private theorem centred_perm {n : ℕ} (k : Shell n) (π : Equiv.Perm (Fin n)) :
    centred (k ∘ π) = centred k ∘ π := by
  funext i
  unfold centred
  simp only [Function.comp_apply, Equiv.sum_comp π k]

private theorem centred_neg {n : ℕ} (k : Shell n) : centred (-k) = -centred k := by
  funext i
  simp only [centred, Pi.neg_apply, Finset.sum_neg_distrib, smul_neg]
  abel

theorem inverseHalfDensity_perm (c : Constants) {n : ℕ} (k : Shell n)
    (π : Equiv.Perm (Fin n)) : inverseHalfDensity c (k ∘ π) = inverseHalfDensity c k := by
  unfold inverseHalfDensity polygonSlope
  rw [vacancyShape_perm, centred_perm]
  simp only [Function.comp_apply]
  congr 2
  · exact Equiv.sum_comp π (fun i => ⟪k i, BindingRanges.shape k i⟫_ℝ / ‖k i‖)
  · rw [Equiv.sum_comp π (fun i => ‖centred k i‖)]

theorem inverseHalfDensity_neg (c : Constants) {n : ℕ} (k : Shell n) :
    inverseHalfDensity c (-k) = inverseHalfDensity c k := by
  simp only [inverseHalfDensity, polygonSlope, vacancyShape_neg, centred_neg, Pi.neg_apply,
    norm_neg, inner_neg_left, inner_neg_right, neg_neg]

/-- Pointwise agreement with the canonical half-density at any regular
shell point with nonzero centred size. -/
private theorem inverseHalfDensity_properties (c : Constants) {n : ℕ} (k : Shell (n + 1))
    (hsize : 0 < ∑ i, ‖centred k i‖) (hlegs : ∀ i, k i ≠ 0) :
    inverseHalfDensity c k = (EmissionProfile.halfDensity c k)⁻¹ ∧
      (‖Body.momentum c k‖ < Body.energy c k → 0 < EmissionProfile.halfDensity c k) := by
  let p := Body.momentum c k
  let y := BindingRanges.shape k
  let a := ∑ i, ‖centred k i‖
  let ρ := c.length * a
  have hlen := coareaLength_pos c
  have ha : 0 < a := hsize
  have hcenter : vacancyCentre c p n = ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ j, k j := by
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    change ((((n + 1 : ℕ) : ℝ) * c.length)⁻¹) • (c.length • ∑ j, k j) = _
    rw [smul_smul]
    congr 1
    field_simp [hn, hlen.ne']
  have hpoint : vacancyMoved c p a y = k := by
    funext i
    change vacancyCentre c p n + a • (a⁻¹ • centred k i) = k i
    rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul, hcenter]
    simp only [centred, add_sub_cancel]
  have heq : (fun s => Body.energy c (BodyPlacement.partnerPolygon c p s 1 y)) =
      fun s => vacancyMovingEnergy c p y (s / c.length) := by
    funext s
    rw [show BodyPlacement.partnerPolygon c p s 1 y =
      vacancyMoved c p (s / (c.length * (1 : ℝ))) y from by
        simpa only [inv_one, one_smul] using (polygon_eq_moved c p s y one_ne_zero)]
    rw [mul_one]
    rfl
  have hlegs' : ∀ i, vacancyMoved c p a y i ≠ 0 := hpoint.symm ▸ hlegs
  have hD : HasDerivAt (vacancyMovingEnergy c p y) (vacancyMovingSlope c y k) a := by
    rw [← hpoint, vacancyMovingSlope_eq_deriv c p y a hlegs']
    exact ((vacancyMovingEnergy_contDiffAt c p y hlegs').differentiableAt one_ne_zero).hasDerivAt
  have hlin : HasDerivAt (fun s : ℝ => s / c.length) c.length⁻¹ ρ := by
    simpa only [div_eq_mul_inv, one_mul, id_eq] using (hasDerivAt_id ρ).mul_const c.length⁻¹
  have heval : ρ / c.length = a := by unfold ρ; field_simp
  have hD' : HasDerivAt (vacancyMovingEnergy c p y) (vacancyMovingSlope c y k) (ρ / c.length) :=
    heval.symm ▸ hD
  have hder : deriv (fun s => Body.energy c (BodyPlacement.partnerPolygon c p s 1 y)) ρ =
      polygonSlope k := by
    rw [heq]
    have h := (hD'.comp ρ hlin).deriv
    change deriv (fun s => vacancyMovingEnergy c p y (s / c.length)) ρ =
      vacancyMovingSlope c y k * c.length⁻¹ at h
    rw [h, vacancyMovingSlope, mul_comm, ← mul_assoc, inv_mul_cancel₀ hlen.ne', one_mul]
    rfl
  constructor
  · change Real.sqrt (polygonSlope k / ρ ^ (3 * (n + 1) - 4)) = _
    unfold EmissionProfile.halfDensity BodyPlacement.polygonDensity
    change _ = (Real.sqrt (ρ ^ (3 * (n + 1) - 4) /
      deriv (fun s => Body.energy c (BodyPlacement.partnerPolygon c p s 1 y)) ρ))⁻¹
    rw [hder, ← Real.sqrt_inv, inv_div]
  · intro ht
    have hbound := vacancyMovingEnergy_deriv_ge c p y ha hlegs'
    rw [hD.deriv] at hbound
    change (Body.energy c (vacancyMoved c p a y) - ‖p‖) / a ≤ _ at hbound
    rw [hpoint] at hbound
    have hpos := (div_pos (sub_pos.mpr ht) ha).trans_le hbound
    change 0 < c.length * polygonSlope k at hpos
    have hslope := pos_of_mul_pos_right hpos hlen.le
    unfold EmissionProfile.halfDensity BodyPlacement.polygonDensity
    change 0 < Real.sqrt (ρ ^ (3 * (n + 1) - 4) /
      deriv (fun s => Body.energy c (BodyPlacement.partnerPolygon c p s 1 y)) ρ)
    rw [hder]
    exact Real.sqrt_pos.2 (div_pos (pow_pos (mul_pos hlen ha) _) hslope)

theorem inverseHalfDensity_eq (c : Constants) {n : ℕ} (k : Shell (n + 1))
    (hsize : 0 < ∑ i, ‖centred k i‖) (hlegs : ∀ i, k i ≠ 0) :
    inverseHalfDensity c k = (EmissionProfile.halfDensity c k)⁻¹ :=
  (inverseHalfDensity_properties c k hsize hlegs).1

theorem halfDensity_pos (c : Constants) {n : ℕ} (k : Shell (n + 1))
    (hsize : 0 < ∑ i, ‖centred k i‖) (hreg : vacancyRegularTotals c k) :
    0 < EmissionProfile.halfDensity c k :=
  (inverseHalfDensity_properties c k hsize hreg.2).2 hreg.1

end QG.Scalar.Microscopic.RadialInsertion
