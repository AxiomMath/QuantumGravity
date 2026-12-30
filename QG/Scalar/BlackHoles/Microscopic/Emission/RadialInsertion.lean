import QG.Scalar.BlackHoles.Microscopic.Emission.RadialInsertionDensity
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyLegMargin

/-! The scalar Fock insertion with a fixed energy profile on each full
polygon shape piece. Its coefficient measure is on momentum and full
oriented shape. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Canonical
open QG.Canonical.BindingRanges QG.Scalar.Binding
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace QG.Scalar.Microscopic.RadialInsertion

open private coareaLength_pos lintegral_vacancyMovingFibre vacancyRestRate_lower
  from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyCoarea
open private centred_moved from QG.Scalar.BlackHoles.Microscopic.Emission.RadialDensity
open private directionShape_scale_pos from QG.Scalar.BlackHoles.Microscopic.Emission.RadialInsertionDensity
open private eLpNorm_two_ofReal from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertMap

variable {c : Constants} {n : ℕ} {I : Set ℝ}

abbrev Coefficient (n : ℕ) := Space3 × Shell (n + 1) → ℂ

/-- Coefficients are supported on near-equal shapes and on momenta that
satisfy the canonical cone throughout the radial strip. -/
def Supported (I : Set ℝ) (a : Coefficient n) : Prop :=
  ∀ p y, a (p, y) ≠ 0 →
    y ∈ vacancyNearEqual (n + 1) ∧ ∀ d ∈ I, ‖p‖ < d / 10

/-- The physical wave obtained by undoing the polygon half-density. -/
def wave (c : Constants) (P : EmissionProfile.Profile (n + 1) I)
    (a : Coefficient n) (k : Shell (n + 1)) : ℂ :=
  let z := vacancyTotals c k
  let y := BindingRanges.shape k
  (inverseHalfDensity c k : ℂ) * (P.radial (P.piece y) z.2 z.1 * a (z.2, y))

private theorem measurable_radial (P : EmissionProfile.Profile (n + 1) I) :
    Measurable (fun v : VacancyTotals × Shell (n + 1) =>
      P.radial (P.piece v.2) v.1.2 v.1.1) := by
  have hpair : Measurable (fun v : VacancyTotals × Shell (n + 1) =>
      (v.1.2, v.1.1)) := measurable_fst.snd.prodMk measurable_fst.fst
  have h : Measurable (fun v : ℕ × (Space3 × ℝ) =>
      P.radial v.1 v.2.1 v.2.2) :=
    measurable_from_prod_countable_right (fun j => P.measurable j)
  exact h.comp ((P.partition.comp measurable_snd).prodMk hpair)

theorem wave_measurable (P : EmissionProfile.Profile (n + 1) I)
    {a : Coefficient n} (ha : Measurable a) : Measurable (wave c P a) := by
  let hz := vacancyTotals_measurable c (n + 1)
  let hy := vacancyShape_measurable (n + 1)
  exact (Complex.continuous_ofReal.measurable.comp (inverseHalfDensity_measurable c _)).mul
    (((measurable_radial P).comp (hz.prodMk hy)).mul (ha.comp (hz.snd.prodMk hy)))

theorem wave_perm (P : EmissionProfile.Profile (n + 1) I) (a : Coefficient n)
    (hP : ∀ (π : Equiv.Perm (Fin (n + 1))) y, P.piece (y ∘ π) = P.piece y)
    (ha : ∀ (π : Equiv.Perm (Fin (n + 1))) p y, a (p, y ∘ π) = a (p, y))
    (π : Equiv.Perm (Fin (n + 1))) (k : Shell (n + 1)) :
    wave c P a (k ∘ π) = wave c P a k := by
  simp only [wave, vacancyTotals_perm, vacancyShape_perm, inverseHalfDensity_perm, hP, ha]

private theorem legs_atTotals
    (hn : n + 1 = 5 ∨ n + 1 = 6) {z : VacancyTotals}
    (hz : ‖z.2‖ < z.1 / 10) (u : VacancyDirection n)
    (hy : directionShape u ∈ vacancyNearEqual (n + 1)) :
    ∀ i, vacancyMovingAtTotals c z u i ≠ 0 := by
  have ht : ‖z.2‖ < z.1 := by linarith [norm_nonneg z.2]
  have h := vacancyNearEqual_scalarLegs hn c (vacancyMovingAtTotals c z u)
    (shape_atTotals c ht u ▸ directionShape_normalized c u)
    (shape_atTotals c ht u ▸ hy)
    (by rw [vacancyMovingAtTotals_eq c ht u]; exact hz)
  intro i hi
  have hlo := (h i).2.1
  change (1 / 10 : ℝ) < frequency c (vacancyMovingAtTotals c z u i) /
    (vacancyTotals c (vacancyMovingAtTotals c z u)).1 at hlo
  norm_num [hi, vacancyMovingAtTotals_eq c ht u, frequency] at hlo

private theorem halfDensity_atTotals_mul (hn : 0 < n) {z : VacancyTotals}
    (hz : ‖z.2‖ < z.1) (u : VacancyDirection n)
    (hlegs : ∀ i, vacancyMovingAtTotals c z u i ≠ 0) (b : ℂ) :
    let k := vacancyMovingAtTotals c z u
    vacancyMovingDensity c z u * ENNReal.ofReal
      (‖(inverseHalfDensity c k : ℂ) * b‖ ^ 2) =
      ENNReal.ofReal ((vacancyRestRate c u ^ (3 * n))⁻¹) * ENNReal.ofReal (‖b‖ ^ 2) := by
  let k := vacancyMovingAtTotals c z u
  let R := vacancyMovingRadius c z u
  let D := vacancyMovingDensity c z u
  let A := vacancyRestRate c u ^ (3 * n)
  have ha : 0 < A := pow_pos (vacancyRestRate_pos c u) _
  have hs : 0 < ∑ i, ‖centred k i‖ := by
    change 0 < ∑ i, ‖centred (vacancyMoved c z.2 R (vacancyRestClose u.val)) i‖
    rw [centred_moved c z.2 R (vacancyRestClose_sum u.val)]
    have hR := (vacancyMovingRadius_spec c hz u).1
    change 0 < ∑ i, ‖(R • vacancyRestClose u.val) i‖
    simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (show 0 ≤ R from hR.le), ← Finset.mul_sum]
    exact mul_pos hR (directionShape_scale_pos c u)
  have hhalf : 0 < EmissionProfile.halfDensity c k := by
    have hh := congrArg Complex.re (halfDensity_pointwise_compensation c hn hz u hlegs 1)
    simp only [mul_one, ← Complex.ofReal_mul, Complex.ofReal_re] at hh
    exact pos_of_mul_pos_left (hh.symm ▸ Real.sqrt_pos.2 ha) (Real.sqrt_nonneg _)
  have hd : D ≠ ⊤ := by
    change vacancyMovingDensity c z u ≠ ⊤
    simp [vacancyMovingDensity, hz, hlegs]
  change D * ENNReal.ofReal (‖(inverseHalfDensity c k : ℂ) * b‖ ^ 2) = _
  rw [inverseHalfDensity_eq c k hs hlegs, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hhalf.le), mul_pow, inv_pow,
    halfDensity_sq_atTotals c hn hz u hlegs]
  have hdpos : 0 < D.toReal := by
    have hsq := halfDensity_sq_atTotals c hn hz u hlegs
    change (EmissionProfile.halfDensity c k) ^ 2 = A * D.toReal at hsq
    exact pos_of_mul_pos_right (hsq ▸ pow_pos hhalf 2) ha.le
  change D * ENNReal.ofReal ((A * D.toReal)⁻¹ * ‖b‖ ^ 2) = _
  rw [← ENNReal.ofReal_toReal hd,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)]
  congr 1
  simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  field_simp [ha.ne', hdpos.ne']

private theorem fibre_sq (hn : n + 1 = 5 ∨ n + 1 = 6)
    (P : EmissionProfile.Profile (n + 1) I) {a : Coefficient n}
    (ha : Measurable a) (hS : Supported I a) (z : VacancyTotals) :
    (∫⁻ k, ENNReal.ofReal (‖wave c P a k‖ ^ 2) ∂vacancyMovingFibre c z) =
      ∫⁻ y, ENNReal.ofReal (‖P.radial (P.piece y) z.2 z.1 * a (z.2, y)‖ ^ 2)
        ∂fullShapeMeasure c n := by
  have hG := (measurable_radial P).mul (ha.comp
    (measurable_fst.snd.prodMk measurable_snd))
  have hsec : Measurable (fun y : Shell (n + 1) =>
      P.radial (P.piece y) z.2 z.1 * a (z.2, y)) :=
    hG.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_vacancyMovingFibre c z (((wave_measurable P ha).norm.pow_const 2).ennreal_ofReal),
    lintegral_fullShape c (hsec.norm.pow_const 2).ennreal_ofReal]
  congr 1
  apply lintegral_congr
  intro u
  let y := directionShape u
  let k := vacancyMovingAtTotals c z u
  let b := P.radial (P.piece y) z.2 z.1 * a (z.2, y)
  change vacancyMovingDensity c z u * ENNReal.ofReal (‖wave c P a k‖ ^ 2) =
    ENNReal.ofReal ((vacancyRestRate c u ^ (3 * n))⁻¹) * ENNReal.ofReal (‖b‖ ^ 2)
  by_cases hreg : ‖z.2‖ < z.1
  · have hW : wave c P a k = (inverseHalfDensity c k : ℂ) * b := by
      simp only [wave, k, b, y, vacancyMovingAtTotals_eq c hreg u, shape_atTotals c hreg u]
    rw [hW]
    by_cases h : b = 0
    · simp [h]
    · have ha0 : a (z.2, y) ≠ 0 := by
        intro ha0
        exact h (mul_eq_zero.mpr (Or.inr ha0))
      have hI : z.1 ∈ I := by
        by_contra hI
        exact h (mul_eq_zero.mpr (Or.inl (P.support _ _ _ hI)))
      obtain ⟨hy, hc⟩ := hS z.2 y ha0
      exact halfDensity_atTotals_mul (by omega) hreg u
        (legs_atTotals hn (hc _ hI) u hy) b
  · have hb : b = 0 := by
      by_contra h
      have ha0 : a (z.2, y) ≠ 0 := fun ha0 => h (mul_eq_zero.mpr (Or.inr ha0))
      have hI : z.1 ∈ I := by
        by_contra hI
        exact h (mul_eq_zero.mpr (Or.inl (P.support _ _ _ hI)))
      have hc := (hS z.2 y ha0).2 _ hI
      exact hreg (by linarith [norm_nonneg z.2])
    simp [vacancyMovingDensity, hreg, hb]


/-- Momentum Lebesgue measure times the full oriented shape measure. -/
def coefficientMeasure (c : Constants) (n : ℕ) : Measure (Space3 × Shell (n + 1)) :=
  (volume : Measure Space3).prod (fullShapeMeasure c n)

private theorem radial_sqIntegral (P : EmissionProfile.Profile (n + 1) I)
    (p : Space3) (y : Shell (n + 1)) (b : ℂ) :
    (∫⁻ d, ENNReal.ofReal (‖P.radial (P.piece y) p d * b‖ ^ 2)) =
      ENNReal.ofReal (‖b‖ ^ 2) := by
  let f (d : ℝ) := ‖P.radial (P.piece y) p d‖ ^ 2
  have hf : Measurable f :=
    (((P.measurable (P.piece y)).comp (measurable_const.prodMk measurable_id)).norm.pow_const _)
  have hunit : ∫ d, f d = 1 := P.unit (P.piece y) p
  have hfi : Integrable f := by
    by_contra hf
    rw [integral_undef hf] at hunit
    exact zero_ne_one hunit
  simp only [norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  change (∫⁻ d, ENNReal.ofReal (f d) * ENNReal.ofReal (‖b‖ ^ 2)) = _
  rw [lintegral_mul_const _ hf.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal hfi (Filter.Eventually.of_forall fun _ => sq_nonneg _),
    hunit, ENNReal.ofReal_one, one_mul]

private theorem totals_shape_fubini {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [SFinite μ] (F : VacancyTotals × Y → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z : VacancyTotals, ∫⁻ y, F (z, y) ∂μ) =
      ∫⁻ p : Space3, ∫⁻ y, (∫⁻ d : ℝ, F ((d, p), y)) ∂μ := by
  have hp : ∀ p : Space3, Measurable (fun t : ℝ × Y => F ((t.1, p), t.2)) := by
    intro p
    exact hF.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  calc
    _ = ∫⁻ p : Space3, ∫⁻ d : ℝ, ∫⁻ y, F ((d, p), y) ∂μ :=
      lintegral_prod_symm' (fun z => ∫⁻ y, F (z, y) ∂μ) hF.lintegral_prod_right'
    _ = _ := lintegral_congr fun p =>
      lintegral_lintegral_swap (μ := (volume : Measure ℝ)) (ν := μ)
        (f := fun d y => F ((d, p), y)) (hp p).aemeasurable

/-- Exact squared norm, including the Cartesian momentum Jacobian and
the full shape factor. The radial normalization is used on every
momentum and shape before taking the outer integral. -/
theorem wave_sqIntegral (hn : n + 1 = 5 ∨ n + 1 = 6)
    (P : EmissionProfile.Profile (n + 1) I) {a : Coefficient n}
    (ha : Measurable a) (hS : Supported I a) :
    (∫⁻ k, ENNReal.ofReal (‖wave c P a k‖ ^ 2)) =
      ∫⁻ v, ENNReal.ofReal (‖a v‖ ^ 2) ∂coefficientMeasure c n := by
  let : NeZero n := ⟨by omega⟩
  let μ := fullShapeMeasure c n
  let G (v : VacancyTotals × Shell (n + 1)) :=
    ENNReal.ofReal (‖P.radial (P.piece v.2) v.1.2 v.1.1 * a (v.1.2, v.2)‖ ^ 2)
  have hG : Measurable G :=
    (((measurable_radial P).mul (ha.comp
      (measurable_fst.snd.prodMk measurable_snd))).norm.pow_const _).ennreal_ofReal
  let F (v : VacancyTotals × Shell (n + 1)) := ENNReal.ofReal (‖wave c P a v.2‖ ^ 2)
  have hF : Measurable F :=
    (((wave_measurable P ha).norm.pow_const 2).ennreal_ofReal).comp measurable_snd
  calc
    _ = ∫⁻ z : VacancyTotals, ∫⁻ y, G (z, y) ∂μ :=
      (lintegral_vacancyPhysicalGraph c hF).trans (lintegral_congr (fibre_sq hn P ha hS))
    _ = ∫⁻ p : Space3, ∫⁻ y, (∫⁻ d : ℝ, G ((d, p), y)) ∂μ :=
      totals_shape_fubini μ G hG
    _ = ∫⁻ p : Space3, ∫⁻ y, ENNReal.ofReal (‖a (p, y)‖ ^ 2) ∂μ :=
      lintegral_congr fun p => lintegral_congr fun y => radial_sqIntegral P p y (a (p, y))
    _ = _ := (lintegral_prod (μ := (volume : Measure Space3)) (ν := μ)
      (fun v => ENNReal.ofReal (‖a v‖ ^ 2)) (ha.norm.pow_const 2).ennreal_ofReal.aemeasurable).symm

theorem wave_eLpNorm (hn : n + 1 = 5 ∨ n + 1 = 6)
    (P : EmissionProfile.Profile (n + 1) I) {a : Coefficient n}
    (ha : Measurable a) (hS : Supported I a) :
    eLpNorm (wave c P a) 2 volume = eLpNorm a 2 (coefficientMeasure c n) := by
  rw [eLpNorm_two_ofReal (wave_measurable P ha).aestronglyMeasurable,
    eLpNorm_two_ofReal ha.aestronglyMeasurable, wave_sqIntegral hn P ha hS]

theorem wave_memLp (hn : n + 1 = 5 ∨ n + 1 = 6)
    (P : EmissionProfile.Profile (n + 1) I) {a : Coefficient n}
    (ha : Measurable a) (hS : Supported I a) (hL : MemLp a 2 (coefficientMeasure c n)) :
    MemLp (wave c P a) 2 volume := by
  change eLpNorm (wave c P a) 2 volume < ⊤
  rw [wave_eLpNorm hn P ha hS]
  exact hL.eLpNorm_lt_top

private theorem halfDensity_wave (hn : 0 < n)
    (P : EmissionProfile.Profile (n + 1) I) {a : Coefficient n} (hS : Supported I a) :
    ∀ᵐ k ∂volume, let z := vacancyTotals c k
      let y := BindingRanges.shape k
      (EmissionProfile.halfDensity c k : ℂ) * wave c P a k =
        P.radial (P.piece y) z.2 z.1 * a (z.2, y) := by
  let : NeZero n := ⟨hn.ne'⟩
  filter_upwards [ae_vacancyRegularTotals (n := n) c] with k hk
  let z := vacancyTotals c k
  let y := BindingRanges.shape k
  let B := P.radial (P.piece y) z.2 z.1 * a (z.2, y)
  change (EmissionProfile.halfDensity c k : ℂ) * ((inverseHalfDensity c k : ℂ) * B) = B
  by_cases ha0 : a (z.2, y) = 0
  · simp [B, ha0]
  have hy := (hS _ _ ha0).1
  have hs : 0 < ∑ i, ‖centred k i‖ := by
    by_contra! hz
    have hz' := le_antisymm hz (Finset.sum_nonneg fun i _ => norm_nonneg (centred k i))
    have hzero : y 0 = 0 := by change (∑ i, ‖centred k i‖)⁻¹ • centred k 0 = 0; simp [hz']
    have hh := (hy 0).1
    rw [hzero, norm_zero] at hh
    exact (not_lt_of_ge (by positivity)) hh
  have hhalf := (halfDensity_pos c k hs hk).ne'
  rw [inverseHalfDensity_eq c k hs hk.2, Complex.ofReal_inv, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hhalf), one_mul]

end QG.Scalar.Microscopic.RadialInsertion
