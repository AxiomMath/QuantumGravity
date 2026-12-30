import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyOrbit
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Fixed-total vacancy charts for Volume V, `sp:V:install`. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.Canonical.BindingRanges
open scoped BigOperators ENNReal InnerProductSpace Classical

namespace QG.Scalar.Binding

private theorem coareaLength_pos (c : Constants) : 0 < c.length :=
  Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)

/-- Polar directions in the Cartesian coordinates of the free legs. -/
abbrev VacancyDirection (n : ℕ) := Metric.sphere (0 : Shell n) 1

/-- Angular measure induced by Lebesgue measure on the free legs. -/
def vacancyDirectionMeasure (n : ℕ) : Measure (VacancyDirection n) :=
  (volume : Measure (Shell n)).toSphere

instance (n : ℕ) : IsFiniteMeasure (vacancyDirectionMeasure n) where
  measure_univ_lt_top := by
    rw [vacancyDirectionMeasure, Measure.toSphere_apply_univ]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) measure_ball_lt_top

private def vacancyRadialPower (n : ℕ) : ℕ := Module.finrank ℝ (Shell n) - 1

theorem vacancyRadialPower_eq (n : ℕ) : vacancyRadialPower n = 3 * n - 1 := by
  change Module.finrank ℝ (Fin n → EuclideanSpace ℝ (Fin 3)) - 1 = _
  rw [Module.finrank_pi_fintype]
  simp [Nat.mul_comm]


private theorem coareaEnergy_eq {n : ℕ} (c : Constants) (k : Shell n) :
    BH.Body.energy c k = c.length * ∑ i, ‖k i‖ := by
  simp only [BH.Body.energy, BH.frequency, Finset.mul_sum]

private theorem coareaEnergy_continuous (c : Constants) (n : ℕ) :
    Continuous (BH.Body.energy c (n := n)) := by
  have he : BH.Body.energy c (n := n) = fun k => c.length * ∑ i, ‖k i‖ :=
    funext (coareaEnergy_eq c)
  rw [he]
  exact continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_apply i).norm)

private theorem vacancyRestClose_smul {n : ℕ} (r : ℝ) (q : Shell n) :
    vacancyRestClose (r • q) = r • vacancyRestClose q := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [vacancyRestClose, Fin.snoc_last, Pi.smul_apply, Finset.smul_sum, smul_neg]
  · simp only [vacancyRestClose, Fin.snoc_castSucc, Pi.smul_apply]

private theorem coareaEnergy_smul {n : ℕ} (c : Constants) {r : ℝ} (hr : 0 ≤ r) (k : Shell n) :
    BH.Body.energy c (r • k) = r * BH.Body.energy c k := by
  simp only [coareaEnergy_eq, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr,
    ← Finset.mul_sum]
  ring

/-- Energy per unit radius at zero total momentum. -/
def vacancyRestRate (c : Constants) {n : ℕ} (u : VacancyDirection n) : ℝ :=
  BH.Body.energy c (vacancyRestClose u.val)

private theorem vacancyRestRate_continuous (c : Constants) (n : ℕ) :
    Continuous (vacancyRestRate c (n := n)) :=
  (coareaEnergy_continuous c _).comp ((vacancyRestClose_continuous n).comp continuous_subtype_val)

private theorem vacancyRestRate_lower (c : Constants) {n : ℕ} (u : VacancyDirection n) :
    c.length ≤ vacancyRestRate c u := by
  have hu : ‖u.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using u.property
  have hsum : 0 ≤ ∑ i, ‖vacancyRestClose u.val i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h : ‖u.val‖ ≤ ∑ i, ‖vacancyRestClose u.val i‖ := by
    apply (pi_norm_le_iff_of_nonneg hsum).2
    intro i
    have h := Finset.single_le_sum (f := fun j => ‖vacancyRestClose u.val j‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i.castSucc)
    simpa only [vacancyRestClose, Fin.snoc_castSucc] using h
  rw [hu] at h
  rw [vacancyRestRate, coareaEnergy_eq]
  exact le_mul_of_one_le_right (coareaLength_pos c).le h

theorem vacancyRestRate_pos (c : Constants) {n : ℕ} (u : VacancyDirection n) :
    0 < vacancyRestRate c u :=
  (coareaLength_pos c).trans_le (vacancyRestRate_lower c u)

/-- The full labelled momentum tuple on the zero-momentum fibre at energy `d`. -/
def vacancyRestAtEnergy (c : Constants) {n : ℕ} (d : ℝ) (u : VacancyDirection n) :
    Shell (n + 1) :=
  vacancyRestClose ((d / vacancyRestRate c u) • u.val)

theorem vacancyRestAtEnergy_totals (c : Constants) {n : ℕ} {d : ℝ} (hd : 0 ≤ d)
    (u : VacancyDirection n) :
    BH.Body.energy c (vacancyRestAtEnergy c d u) = d ∧
      BH.Body.momentum c (vacancyRestAtEnergy c d u) = 0 := by
  constructor
  · rw [vacancyRestAtEnergy, vacancyRestClose_smul,
      coareaEnergy_smul c (div_nonneg hd (vacancyRestRate_pos c u).le)]
    exact div_mul_cancel₀ d (vacancyRestRate_pos c u).ne'
  · exact vacancyRestClose_momentum c _

private theorem vacancyRestAtEnergy_continuous (c : Constants) (n : ℕ) :
    Continuous (fun p : ℝ × VacancyDirection n => vacancyRestAtEnergy c p.1 p.2) :=
  (vacancyRestClose_continuous n).comp
    ((continuous_fst.div ((vacancyRestRate_continuous c n).comp continuous_snd)
      (fun p => (vacancyRestRate_pos c p.2).ne')).smul
      (continuous_subtype_val.comp continuous_snd))

private theorem vacancyRestAtEnergy_measurable (c : Constants) (n : ℕ) (d : ℝ) :
    Measurable (vacancyRestAtEnergy c (n := n) d) := by
  change Measurable (fun u : VacancyDirection n => vacancyRestClose ((d / vacancyRestRate c u) • u.val))
  exact (vacancyRestClose_continuous n).measurable.comp
    ((measurable_const.div (vacancyRestRate_continuous c n).measurable).smul measurable_subtype_coe)

/-- Lebesgue density after replacing the free-leg radius by physical energy
at zero total momentum. The radial power is the free-leg real dimension minus one. -/
def vacancyRestDensity (c : Constants) {n : ℕ} (d : ℝ) (u : VacancyDirection n) : ℝ≥0∞ :=
  ENNReal.ofReal ((d / vacancyRestRate c u) ^ vacancyRadialPower n / vacancyRestRate c u)

private theorem vacancyRestDensity_measurable (c : Constants) (n : ℕ) :
    Measurable (fun p : ℝ × VacancyDirection n => vacancyRestDensity c p.1 p.2) := by
  have hr : Measurable (fun p : ℝ × VacancyDirection n => vacancyRestRate c p.2) :=
    (vacancyRestRate_continuous c n).measurable.comp measurable_snd
  exact (((measurable_fst.div hr).pow_const _).div hr).ennreal_ofReal

/-- The fixed-energy measure in the zero-total-momentum Cartesian free-leg chart. -/
def vacancyRestFibre (c : Constants) {n : ℕ} (d : ℝ) : Measure (Shell (n + 1)) :=
  Measure.map (vacancyRestAtEnergy c d)
    ((vacancyDirectionMeasure n).withDensity (vacancyRestDensity c d))

theorem vacancyRestFibre_totals (c : Constants) {n : ℕ} {d : ℝ} (hd : 0 ≤ d) :
    ∀ᵐ k ∂vacancyRestFibre c (n := n) d, BH.Body.energy c k = d ∧ BH.Body.momentum c k = 0 := by
  have hm := vacancyRestAtEnergy_measurable c n d
  have he : IsClosed {k : Shell (n + 1) | BH.Body.energy c k = d} :=
    isClosed_eq (coareaEnergy_continuous c _) continuous_const
  have hs : Continuous (fun k : Shell (n + 1) => ∑ i, k i) :=
    continuous_finsetSum _ fun i _ => continuous_apply i
  have hc : Continuous (fun k : Shell (n + 1) => c.length • ∑ i, k i) :=
    hs.const_smul c.length
  have hp : IsClosed {k : Shell (n + 1) | BH.Body.momentum c k = 0} :=
    isClosed_eq hc continuous_const
  have h : MeasurableSet {k : Shell (n + 1) |
      BH.Body.energy c k = d ∧ BH.Body.momentum c k = 0} :=
    he.measurableSet.inter hp.measurableSet
  exact (ae_map_iff hm.aemeasurable h).2
    (Filter.Eventually.of_forall (vacancyRestAtEnergy_totals c hd))

private theorem lintegral_vacancyPolar {n : ℕ} [NeZero n] {G : Shell n → ℝ≥0∞}
    (hG : Measurable G) :
    (∫⁻ q, G q) = ∫⁻ u, (∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ vacancyRadialPower n) * G (r • u.val)) ∂vacancyDirectionMeasure n := by
  let μ : Measure (Shell n) := volume
  have hμ : μ {0} = 0 := by
    have hn : NullSingletonClass (Measure.pi (fun _ : Fin n => (volume : Measure Space3))) :=
      Measure.pi_nullSingletonClass (μ := fun _ : Fin n => (volume : Measure Space3)) 0
    exact hn.measure_singleton _
  let g : VacancyDirection n × Ioi (0 : ℝ) → ℝ≥0∞ := fun p => G (p.2.val • p.1.val)
  have hg : Measurable g :=
    hG.comp ((measurable_subtype_coe.comp measurable_snd).smul
      (measurable_subtype_coe.comp measurable_fst))
  calc
    (∫⁻ q, G q ∂μ) = ∫⁻ q : ({0}ᶜ : Set (Shell n)), G q.val ∂(μ.comap Subtype.val) := by
      have hz : μ.restrict {(0 : Shell n)} = 0 := Measure.restrict_eq_zero.mpr hμ
      have hre := Measure.restrict_add_restrict_compl (μ := μ) (measurableSet_singleton (0 : Shell n))
      rw [hz, zero_add] at hre
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl, hre]
    _ = ∫⁻ p, g p ∂(vacancyDirectionMeasure n).prod (Measure.volumeIoiPow (vacancyRadialPower n)) := by
      have he := μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp hg
      simpa only [g, Function.comp_def, ← homeomorphUnitSphereProd_symm_apply_coe,
        Homeomorph.symm_apply_apply, vacancyDirectionMeasure, vacancyRadialPower] using he
    _ = ∫⁻ u, (∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ vacancyRadialPower n) * G (r • u.val)) ∂vacancyDirectionMeasure n := by
      rw [lintegral_prod _ hg.aemeasurable]
      apply lintegral_congr
      intro u
      have hgu : Measurable (fun r : Ioi (0 : ℝ) => g (u, r)) :=
        hg.comp (measurable_const.prodMk measurable_id)
      rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _
        (measurable_subtype_coe.pow_const _).ennreal_ofReal hgu]
      exact lintegral_subtype_comap measurableSet_Ioi
        (fun r : ℝ => ENNReal.ofReal (r ^ vacancyRadialPower n) * G (r • u.val))

private theorem lintegral_vacancyRestRadial {n : ℕ} (c : Constants) (u : VacancyDirection n)
    (F : ℝ × Shell (n + 1) → ℝ≥0∞) :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ vacancyRadialPower n) *
      F (BH.Body.energy c (vacancyRestClose (r • u.val)), vacancyRestClose (r • u.val))) =
    ∫⁻ d in Ioi (0 : ℝ), vacancyRestDensity c d u * F (d, vacancyRestAtEnergy c d u) := by
  let a := vacancyRestRate c u
  have ha : 0 < a := vacancyRestRate_pos c u
  have him : (fun r : ℝ => r * a) '' Ioi 0 = Ioi 0 := by
    ext d
    refine ⟨?_, fun hd => ⟨d / a, div_pos hd ha, div_mul_cancel₀ _ ha.ne'⟩⟩
    rintro ⟨r, hr, rfl⟩
    exact mul_pos hr ha
  have hj : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun r : ℝ => r * a) a (Ioi 0) r := by
    intro r _
    simpa only [id_eq, one_mul] using ((hasDerivAt_id r).mul_const a).hasDerivWithinAt (s := Ioi 0)
  have hi : InjOn (fun r : ℝ => r * a) (Ioi 0) :=
    fun r _ s _ hrs => mul_right_cancel₀ ha.ne' hrs
  conv_rhs => rw [← him,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hj hi]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with r hr
  have hr' : 0 < r := hr
  have he : BH.Body.energy c (vacancyRestClose (r • u.val)) = r * a := by
    rw [vacancyRestClose_smul, coareaEnergy_smul c hr'.le]
    rfl
  change _ = ENNReal.ofReal |a| *
    (ENNReal.ofReal (((r * a / a) ^ vacancyRadialPower n) / a) *
      F (r * a, vacancyRestClose ((r * a / a) • u.val)))
  rw [he, mul_div_cancel_right₀ _ ha.ne', abs_of_pos ha, ← mul_assoc, ← ENNReal.ofReal_mul ha.le,
    mul_div_cancel₀ _ ha.ne']

set_option maxHeartbeats 1000000 in
/-- The full fixed-energy disintegration of Cartesian free-leg volume at
zero total momentum, tested against any nonnegative measurable graph function. -/
theorem lintegral_vacancyRestCoarea {n : ℕ} [NeZero n] (c : Constants)
    {F : ℝ × Shell (n + 1) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ q : Shell n, F (BH.Body.energy c (vacancyRestClose q), vacancyRestClose q)) =
      ∫⁻ d in Ioi (0 : ℝ), (∫⁻ k, F (d, k) ∂vacancyRestFibre c (n := n) d) := by
  have hG : Measurable (fun q : Shell n =>
      F (BH.Body.energy c (vacancyRestClose q), vacancyRestClose q)) :=
    hF.comp (((coareaEnergy_continuous c _).measurable.comp
      (vacancyRestClose_continuous n).measurable).prodMk (vacancyRestClose_continuous n).measurable)
  rw [lintegral_vacancyPolar hG]
  have hf : Measurable (fun p : ℝ × VacancyDirection n =>
      vacancyRestDensity c p.1 p.2 * F (p.1, vacancyRestAtEnergy c p.1 p.2)) :=
    (vacancyRestDensity_measurable c n).mul (hF.comp (measurable_fst.prodMk
      (vacancyRestAtEnergy_continuous c n).measurable))
  calc
    _ = ∫⁻ u, (∫⁻ d in Ioi (0 : ℝ),
        vacancyRestDensity c d u * F (d, vacancyRestAtEnergy c d u)) ∂vacancyDirectionMeasure n :=
      lintegral_congr fun u => lintegral_vacancyRestRadial c u F
    _ = ∫⁻ d in Ioi (0 : ℝ), (∫⁻ u,
        vacancyRestDensity c d u * F (d, vacancyRestAtEnergy c d u) ∂vacancyDirectionMeasure n) :=
      lintegral_lintegral_swap (hf.comp measurable_swap).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro d
      have hmk : Measurable (fun k : Shell (n + 1) => F (d, k)) :=
        hF.comp (measurable_const.prodMk measurable_id)
      have hu := vacancyRestAtEnergy_measurable c n d
      have hdw : Measurable (vacancyRestDensity c (n := n) d) := by
        change Measurable (fun u : VacancyDirection n =>
          ENNReal.ofReal ((d / vacancyRestRate c u) ^ vacancyRadialPower n / vacancyRestRate c u))
        exact (((measurable_const.div (vacancyRestRate_continuous c n).measurable).pow_const _).div
          (vacancyRestRate_continuous c n).measurable).ennreal_ofReal
      rw [vacancyRestFibre, lintegral_map hmk hu]
      exact (lintegral_withDensity_eq_lintegral_mul _ hdw
        (show Measurable (fun u => F (d, vacancyRestAtEnergy c d u)) from hmk.comp hu)).symm



theorem vacancyShape_measurable (n : ℕ) : Measurable (shape (n := n)) := by
  have hsum : Continuous (fun k : Shell n => ∑ i, k i) :=
    continuous_finsetSum _ fun i _ => continuous_apply i
  have hc : Continuous (centred (n := n)) :=
    continuous_pi fun i => (continuous_apply i).sub (hsum.const_smul (n : ℝ)⁻¹)
  have hl : Continuous (fun k : Shell n => ∑ i, ‖centred k i‖) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hc).norm
  exact Measurable.of_eval fun i => hl.measurable.inv.smul ((continuous_apply i).comp hc).measurable

private theorem vacancyRestDensity_single_measurable (c : Constants) (n : ℕ) (d : ℝ) :
    Measurable (vacancyRestDensity c (n := n) d) := by
  change Measurable (fun u : VacancyDirection n =>
    ENNReal.ofReal ((d / vacancyRestRate c u) ^ vacancyRadialPower n / vacancyRestRate c u))
  let hr := (vacancyRestRate_continuous c n).measurable
  exact (((measurable_const.div hr).pow_const _).div hr).ennreal_ofReal

theorem vacancyRestFibre_univ_lt_top (c : Constants) {n : ℕ} {d : ℝ} (hd : 0 ≤ d) :
    vacancyRestFibre c (n := n) d univ < ⊤ := by
  let B := ENNReal.ofReal ((d / c.length) ^ vacancyRadialPower n / c.length)
  have hB (u : VacancyDirection n) : vacancyRestDensity c d u ≤ B := by
    apply ENNReal.ofReal_le_ofReal
    have hRate := vacancyRestRate_pos c u
    have hle := vacancyRestRate_lower c u
    have hquot := div_le_div_of_nonneg_left hd (coareaLength_pos c) hle
    have hpow := pow_le_pow_left₀ (div_nonneg hd hRate.le) hquot (vacancyRadialPower n)
    exact (div_le_div_of_nonneg_right hpow hRate.le).trans
      (div_le_div_of_nonneg_left (pow_nonneg (div_nonneg hd (coareaLength_pos c).le) _)
        (coareaLength_pos c) hle)
  rw [vacancyRestFibre, Measure.map_apply (vacancyRestAtEnergy_measurable c n d) MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h := lintegral_mono (μ := vacancyDirectionMeasure n) hB
  rw [lintegral_const] at h
  exact h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (vacancyDirectionMeasure n) univ))

private theorem vacancyRestAtEnergy_hits {n : ℕ} (c : Constants) (d : ℝ)
    {y : Shell (n + 1)} (hy : y ∈ normalizedShapeSpace (n + 1)) :
    ∃ u : VacancyDirection n, vacancyRestAtEnergy c d u = fun i => (d / c.length) • y i := by
  let q := Fin.init y
  have hclose : vacancyRestClose q = y := vacancyRestClose_init hy.1
  have hnorm : ∑ i, ‖y i‖ = 1 := hy.2
  have hq : q ≠ 0 := by
    intro h
    have hzero : vacancyRestClose (0 : Shell n) = 0 := by
      simpa only [zero_smul] using vacancyRestClose_smul 0 q
    rw [h, hzero] at hclose
    rw [← hclose] at hnorm
    simp at hnorm
  have hq' := norm_pos_iff.mpr hq
  let u : VacancyDirection n := ⟨‖q‖⁻¹ • q, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq'.le),
      inv_mul_cancel₀ hq'.ne']⟩
  have he : BH.Body.energy c y = c.length := by rw [coareaEnergy_eq, hnorm, mul_one]
  have hrate : vacancyRestRate c u = ‖q‖⁻¹ * c.length := by
    change BH.Body.energy c (vacancyRestClose (‖q‖⁻¹ • q)) = _
    rw [vacancyRestClose_smul, coareaEnergy_smul c (inv_nonneg.mpr hq'.le), hclose, he]
  refine ⟨u, ?_⟩
  rw [vacancyRestAtEnergy, hrate]
  change vacancyRestClose ((d / (‖q‖⁻¹ * c.length)) • (‖q‖⁻¹ • q)) = _
  rw [vacancyRestClose_smul, vacancyRestClose_smul, hclose, smul_smul]
  have hs : (d / (‖q‖⁻¹ * c.length)) * ‖q‖⁻¹ = d / c.length := by
    field_simp [(coareaLength_pos c).ne', hq'.ne']
  rw [hs]
  rfl

/-- Each nonempty relatively open regular side has positive measure at
every fixed positive rest energy for the Cartesian coarea measure. -/
theorem vacancyRestFibre_shape_pos (c : Constants) {n : ℕ} {d : ℝ} (hd : 0 < d)
    {S : Set (Shell (n + 1))}
    (hS : ∃ U, IsOpen U ∧ S = normalizedShapeSpace (n + 1) ∩ U)
    (hne : S.Nonempty) (hr : ∀ y ∈ S, VacancyRegular y) :
    0 < vacancyRestFibre c d (shape ⁻¹' S) := by
  let q : VacancyDirection n → Shell n := fun u => (d / vacancyRestRate c u) • u.val
  let U := q ⁻¹' vacancyRestBand c 0 (d + 1) S
  have hq : Continuous q :=
    (continuous_const.div (vacancyRestRate_continuous c n)
      (fun u => (vacancyRestRate_pos c u).ne')).smul continuous_subtype_val
  have hU : IsOpen U := (vacancyRestBand_isOpen c le_rfl hS).preimage hq
  have hpre : vacancyRestAtEnergy c d ⁻¹' (shape ⁻¹' S) = U := by
    ext u
    change shape (vacancyRestAtEnergy c d u) ∈ S ↔
      BH.Body.energy c (vacancyRestClose (q u)) ∈ Ioo 0 (d + 1) ∧
        shape (vacancyRestAtEnergy c d u) ∈ S
    change _ ↔ BH.Body.energy c (vacancyRestAtEnergy c d u) ∈ _ ∧ _
    rw [(vacancyRestAtEnergy_totals c hd.le u).1]
    exact ⟨fun h => ⟨⟨hd, by linarith⟩, h⟩, And.right⟩
  obtain ⟨y, hy⟩ := hne
  obtain ⟨V, hV, hSV⟩ := hS
  have hSN : MeasurableSet S := hSV ▸ (normalizedShapeSpace_closed (n + 1)).measurableSet.inter hV.measurableSet
  have hN : y ∈ normalizedShapeSpace (n + 1) := (hSV.subset hy).1
  obtain ⟨u, hu⟩ := vacancyRestAtEnergy_hits c d hN
  have hY : shape (vacancyRestAtEnergy c d u) = y := by
    rw [hu]
    exact (vacancy_rest hN (hr y hy) c (div_pos hd (coareaLength_pos c))).1
  have hUn : U.Nonempty := ⟨u, hpre.subset (by change shape (vacancyRestAtEnergy c d u) ∈ S; rwa [hY])⟩
  have hμ : (vacancyDirectionMeasure n).IsOpenPosMeasure :=
    inferInstanceAs ((volume : Measure (Shell n)).toSphere.IsOpenPosMeasure)
  rw [vacancyRestFibre, Measure.map_apply (vacancyRestAtEnergy_measurable c n d)
    (hSN.preimage (vacancyShape_measurable _)), hpre, withDensity_apply _ hU.measurableSet,
    lintegral_pos_iff_support (vacancyRestDensity_single_measurable c n d)]
  have hsup : Function.support (vacancyRestDensity c (n := n) d) = univ := by
    ext u
    simp only [Function.mem_support, mem_univ, iff_true, ne_eq, vacancyRestDensity, ENNReal.ofReal_eq_zero]
    exact not_le_of_gt
      (div_pos (pow_pos (div_pos hd (vacancyRestRate_pos c u)) _) (vacancyRestRate_pos c u))
  rw [hsup, Measure.restrict_apply_univ]
  exact hU.measure_pos _ hUn

/-- Give each leg its equal share of the prescribed physical total momentum. -/
def vacancyCentre (c : Constants) (p : Space3) (n : ℕ) : Space3 :=
  (((n + 1 : ℕ) : ℝ) * c.length)⁻¹ • p

/-- Scale the centred shape and add the prescribed centre of momentum. -/
def vacancyMoved {n : ℕ} (c : Constants) (p : Space3) (r : ℝ) (y : Shell (n + 1)) :
    Shell (n + 1) :=
  fun i => vacancyCentre c p n + r • y i

/-- Physical energy along a radial ray with prescribed total momentum. -/
def vacancyMovingEnergy {n : ℕ} (c : Constants) (p : Space3) (y : Shell (n + 1)) (r : ℝ) : ℝ :=
  BH.Body.energy c (vacancyMoved c p r y)

private theorem vacancyCentre_norm (c : Constants) (p : Space3) (n : ℕ) :
    c.length * ‖vacancyCentre c p n‖ = ‖p‖ / (n + 1 : ℕ) := by
  have hc := coareaLength_pos c
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [vacancyCentre, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg hn.le hc.le))]
  field_simp

private theorem vacancyCentre_sum (c : Constants) (p : Space3) (n : ℕ) :
    c.length • (∑ _ : Fin (n + 1), vacancyCentre c p n) = p := by
  have hc := (coareaLength_pos c).ne'
  have hn : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, vacancyCentre, smul_smul]
  have h : c.length * ((n + 1 : ℕ) * (((n + 1 : ℕ) : ℝ) * c.length)⁻¹) = 1 := by
    field_simp
  rw [h, one_smul]

theorem vacancyMoved_momentum {n : ℕ} (c : Constants) (p : Space3) (r : ℝ)
    {y : Shell (n + 1)} (hy : ∑ i, y i = 0) : BH.Body.momentum c (vacancyMoved c p r y) = p := by
  simp only [BH.Body.momentum, vacancyMoved, Finset.sum_add_distrib, ← Finset.smul_sum, hy,
    smul_zero, add_zero]
  exact vacancyCentre_sum c p n

private theorem vacancyMovingEnergy_zero {n : ℕ} (c : Constants) (p : Space3) (y : Shell (n + 1)) :
    vacancyMovingEnergy c p y 0 = ‖p‖ := by
  rw [vacancyMovingEnergy, coareaEnergy_eq]
  simp only [vacancyMoved, zero_smul, add_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [mul_left_comm, vacancyCentre_norm, mul_div_cancel₀ _ (by positivity)]

private theorem vacancyMovingEnergy_continuous {n : ℕ}
    (c : Constants) (p : Space3) (y : Shell (n + 1)) :
    Continuous (vacancyMovingEnergy c p y) :=
  (coareaEnergy_continuous c _).comp
    (continuous_pi fun _ => continuous_const.add (continuous_id.smul continuous_const))

private theorem vacancyMovingEnergy_convex {n : ℕ} (c : Constants) (p : Space3) (y : Shell (n + 1)) :
    ConvexOn ℝ univ (vacancyMovingEnergy c p y) := by
  have h (i : Fin (n + 1)) : ConvexOn ℝ univ (fun r : ℝ => ‖vacancyMoved c p r y i‖) := by
    let f : ℝ →ᵃ[ℝ] Space3 :=
      AffineMap.const ℝ ℝ (vacancyCentre c p n) + (LinearMap.toSpanSingleton ℝ Space3 (y i)).toAffineMap
    have he : norm ∘ (f : ℝ → Space3) = fun r => ‖vacancyMoved c p r y i‖ := by
      funext r
      change ‖f r‖ = ‖vacancyMoved c p r y i‖
      rw [show f r = vacancyCentre c p n + r • y i by rfl]
      rfl
    rw [← he]
    simpa only [preimage_univ] using (convexOn_univ_norm (E := Space3)).comp_affineMap f
  refine ⟨convex_univ, ?_⟩
  intro s hs t ht a b ha hb hab
  simp only [vacancyMovingEnergy, coareaEnergy_eq, smul_eq_mul]
  rw [mul_left_comm a, mul_left_comm b, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (coareaLength_pos c).le
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (h i).2 hs ht ha hb hab

/-- Uniform triangle bounds relative to the rest energy at the same radius. -/
theorem vacancyMovingEnergy_bounds {n : ℕ} (c : Constants) (p : Space3) (y : Shell (n + 1))
    {r : ℝ} (hr : 0 ≤ r) :
    |vacancyMovingEnergy c p y r - r * BH.Body.energy c y| ≤ ‖p‖ := by
  let k : Shell (n + 1) := r • y
  have h₁ : BH.Body.energy c (vacancyMoved c p r y) ≤
      BH.Body.energy c (vacancyMoved c p 0 y) + BH.Body.energy c k := by
    simp only [coareaEnergy_eq, ← mul_add, vacancyMoved, zero_smul, add_zero, ← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => norm_add_le (vacancyCentre c p n) (k i)) (coareaLength_pos c).le
  have h₂ : BH.Body.energy c k ≤
      BH.Body.energy c (vacancyMoved c p r y) + BH.Body.energy c (vacancyMoved c p 0 y) := by
    simp only [coareaEnergy_eq, ← mul_add, vacancyMoved, zero_smul, add_zero, ← Finset.sum_add_distrib]
    apply mul_le_mul_of_nonneg_left _ (coareaLength_pos c).le
    apply Finset.sum_le_sum
    intro i _
    change ‖k i‖ ≤ ‖vacancyCentre c p n + k i‖ + ‖vacancyCentre c p n‖
    simpa only [add_sub_cancel_left] using norm_sub_le (vacancyCentre c p n + k i) (vacancyCentre c p n)
  change vacancyMovingEnergy c p y r ≤ vacancyMovingEnergy c p y 0 + BH.Body.energy c k at h₁
  change BH.Body.energy c k ≤ vacancyMovingEnergy c p y r + vacancyMovingEnergy c p y 0 at h₂
  rw [vacancyMovingEnergy_zero, coareaEnergy_smul c hr] at h₁ h₂
  exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

/-- A future timelike radial level belongs to the strictly increasing part of
the energy curve, even if some leg vanishes elsewhere on that curve. -/
theorem vacancyMovingEnergy_strict {n : ℕ} (c : Constants) (p : Space3) (y : Shell (n + 1))
    {r s : ℝ} (hr : 0 < r) (hrs : r < s) (he : ‖p‖ < vacancyMovingEnergy c p y r) :
    vacancyMovingEnergy c p y r < vacancyMovingEnergy c p y s := by
  have h := (vacancyMovingEnergy_convex c p y).slope_mono_adjacent
    (mem_univ (0 : ℝ)) (mem_univ s) hr hrs
  rw [vacancyMovingEnergy_zero, sub_zero] at h
  have hh : 0 < (vacancyMovingEnergy c p y s - vacancyMovingEnergy c p y r) / (s - r) :=
    (div_pos (sub_pos.mpr he) hr).trans_le h
  exact sub_pos.mp ((lt_div_iff₀ (sub_pos.mpr hrs)).mp hh |>.trans_le' (by simp))

/-- Every future timelike physical energy intersects each nonzero radial
direction at a unique positive radius. -/
theorem vacancyMovingRadius_exists {n : ℕ} (c : Constants) (p : Space3) (y : Shell (n + 1))
    (hy : 0 < BH.Body.energy c y) {d : ℝ} (hd : ‖p‖ < d) :
    ∃! r : ℝ, 0 < r ∧ vacancyMovingEnergy c p y r = d := by
  let R := (d + ‖p‖) / BH.Body.energy c y
  have hR : 0 < R := div_pos (by linarith only [hd, norm_nonneg p]) hy
  have hmul : R * BH.Body.energy c y = d + ‖p‖ := div_mul_cancel₀ _ hy.ne'
  have hupper : d ≤ vacancyMovingEnergy c p y R := by
    have h := (abs_le.mp (vacancyMovingEnergy_bounds c p y hR.le)).1
    linarith only [h, hmul]
  have hd' : d ∈ Icc (vacancyMovingEnergy c p y 0) (vacancyMovingEnergy c p y R) :=
    ⟨(vacancyMovingEnergy_zero c p y ▸ hd).le, hupper⟩
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc hR.le
    (vacancyMovingEnergy_continuous c p y).continuousOn hd'
  have hr' : 0 < r := hr.1.lt_of_ne (by intro h; rw [← h, vacancyMovingEnergy_zero] at he; exact hd.ne he)
  refine ⟨r, ⟨hr', he⟩, ?_⟩
  rintro s ⟨hs, hs'⟩
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · have hlt := vacancyMovingEnergy_strict c p y hs h (hs' ▸ hd)
    rw [he, hs'] at hlt
    exact (lt_irrefl _ hlt)
  · have hlt := vacancyMovingEnergy_strict c p y hr' h (he ▸ hd)
    rw [he, hs'] at hlt
    exact (lt_irrefl _ hlt)

private theorem vacancyMovingEnergy_contDiffAt {n : ℕ}
    (c : Constants) (p : Space3) (y : Shell (n + 1)) {r : ℝ}
    (hlegs : ∀ i, vacancyMoved c p r y i ≠ 0) :
    ContDiffAt ℝ 1 (vacancyMovingEnergy c p y) r := by
  have h (i : Fin (n + 1)) : ContDiffAt ℝ 1 (fun s => vacancyMoved c p s y i) r :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have he : vacancyMovingEnergy c p y = fun s => c.length * ∑ i, ‖vacancyMoved c p s y i‖ :=
    funext fun s => coareaEnergy_eq c _
  rw [he]
  exact contDiffAt_const.mul (ContDiffAt.sum fun i _ => (h i).norm ℝ (hlegs i))

/-- On the regular part of the ray the radial Jacobian is bounded below by
the secant from zero radius. -/
theorem vacancyMovingEnergy_deriv_ge {n : ℕ}
    (c : Constants) (p : Space3) (y : Shell (n + 1)) {r : ℝ} (hr : 0 < r)
    (hlegs : ∀ i, vacancyMoved c p r y i ≠ 0) :
    (vacancyMovingEnergy c p y r - ‖p‖) / r ≤ deriv (vacancyMovingEnergy c p y) r := by
  have h := (vacancyMovingEnergy_convex c p y).slope_le_deriv
    (mem_univ (0 : ℝ)) (mem_univ r) hr
    ((vacancyMovingEnergy_contDiffAt c p y hlegs).differentiableAt one_ne_zero)
  simpa only [slope_def_field, vacancyMovingEnergy_zero, sub_zero] using h

/-- Exact local radial change of variables on any measurable subset with
positive radii, future timelike energy and nonvanishing legs. -/
theorem lintegral_vacancyMovingRadial {n : ℕ}
    (c : Constants) (p : Space3) (y : Shell (n + 1)) {S : Set ℝ} (hS : MeasurableSet S)
    (hreg : ∀ r ∈ S, 0 < r ∧ ‖p‖ < vacancyMovingEnergy c p y r ∧
      ∀ i, vacancyMoved c p r y i ≠ 0) (F : ℝ → ℝ≥0∞) :
    (∫⁻ d in vacancyMovingEnergy c p y '' S, F d) = ∫⁻ r in S,
      ENNReal.ofReal (deriv (vacancyMovingEnergy c p y) r) * F (vacancyMovingEnergy c p y r) := by
  have hi : InjOn (vacancyMovingEnergy c p y) S := by
    intro r hr s hs he
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · exact (vacancyMovingEnergy_strict c p y (hreg r hr).1 h (hreg r hr).2.1).ne he
    · exact (vacancyMovingEnergy_strict c p y (hreg s hs).1 h (hreg s hs).2.1).ne he.symm
  have hD (r : ℝ) (hr : r ∈ S) :
      HasDerivWithinAt (vacancyMovingEnergy c p y) (deriv (vacancyMovingEnergy c p y) r) S r :=
    ((vacancyMovingEnergy_contDiffAt c p y (hreg r hr).2.2).differentiableAt
      one_ne_zero).hasDerivAt.hasDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_deriv_mul hS hD hi]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hS] with r hr
  obtain ⟨hr', ht, hlegs⟩ := hreg r hr
  have hp := (div_pos (sub_pos.mpr ht) hr').trans_le (vacancyMovingEnergy_deriv_ge c p y hr' hlegs)
  rw [abs_of_pos hp]



/-- The normalized centred shape is independent of the positive radius
and of the assigned total momentum. -/
theorem vacancyMoved_shape {n : ℕ} (c : Constants) (p : Space3) {r : ℝ} (hr : 0 < r)
    {y : Shell (n + 1)} (hy : y ∈ normalizedShapeSpace (n + 1)) :
    shape (vacancyMoved c p r y) = y := by
  have hn : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hs : ∑ i, vacancyMoved c p r y i = ((n + 1 : ℕ) : ℝ) • vacancyCentre c p n := by
    simp only [vacancyMoved, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Finset.smul_sum, hy.1, smul_zero, add_zero, Nat.cast_smul_eq_nsmul]
  have hc : centred (vacancyMoved c p r y) = r • y := by
    funext i
    change vacancyMoved c p r y i - (((n + 1 : ℕ) : ℝ))⁻¹ •
      (∑ j, vacancyMoved c p r y j) = r • y i
    rw [hs, smul_smul, inv_mul_cancel₀ hn, one_smul]
    exact add_sub_cancel_left _ _
  have hnorm : ∑ i, ‖y i‖ = 1 := hy.2
  have hl : ∑ i, ‖(r • y) i‖ = r := by
    simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hr.le, ← Finset.mul_sum, hnorm, mul_one]
  unfold shape
  rw [hc, hl]
  funext i
  simp only [Pi.smul_apply, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- A regular shape has no vanishing legs on the canonical small-total-momentum
cone. This makes the radial Jacobian bound applicable to every moved patch point. -/
theorem vacancyMoved_leg_ne_zero {n : ℕ} (c : Constants) (p : Space3) {r : ℝ} (hr : 0 < r)
    {y : Shell (n + 1)} (hy : y ∈ normalizedShapeSpace (n + 1)) (hreg : VacancyRegular y)
    (hp : ‖p‖ < vacancyMovingEnergy c p y r / 10) (i : Fin (n + 1)) :
    vacancyMoved c p r y i ≠ 0 := by
  let d := vacancyMovingEnergy c p y r
  have hyE : BH.Body.energy c y = c.length := by
    have h : ∑ i, ‖y i‖ = 1 := hy.2
    rw [coareaEnergy_eq, h, mul_one]
  have hrE : 0 < r * c.length := mul_pos hr (coareaLength_pos c)
  have hmin : d - ‖p‖ ≤ r * c.length := by
    have h := (abs_le.mp (vacancyMovingEnergy_bounds c p y hr.le)).2
    rw [hyE] at h
    linarith only [h]
  have hnorm := (hreg.1 i).1
  have hbound : (165 / 1000 : ℝ) * (d - ‖p‖) < r * c.length * ‖y i‖ :=
    (mul_le_mul_of_nonneg_left hmin (by norm_num)).trans_lt
      (by simpa only [mul_comm] using mul_lt_mul_of_pos_right hnorm hrE)
  intro hzero
  have hleg : r * ‖y i‖ = ‖vacancyCentre c p n‖ := by
    have hs : r • y i = -vacancyCentre c p n := by
      apply eq_neg_of_add_eq_zero_left
      simpa only [vacancyMoved, add_comm] using hzero
    have hn := congrArg norm hs
    simpa only [norm_smul, Real.norm_of_nonneg hr.le, norm_neg] using hn
  have he : r * c.length * ‖y i‖ ≤ ‖p‖ := by
    rw [mul_right_comm, hleg, mul_comm, vacancyCentre_norm]
    apply div_le_self (norm_nonneg p)
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  change ‖p‖ < d / 10 at hp
  linarith only [hbound, he, hp, norm_nonneg p]

/-- Canonical energy and physical momentum, together. -/
def vacancyTotals {n : ℕ} (c : Constants) (k : Shell n) : ℝ × Space3 :=
  (BH.Body.energy c k, BH.Body.momentum c k)

theorem vacancyTotals_measurable (c : Constants) (n : ℕ) :
    Measurable (vacancyTotals c (n := n)) := by
  have hs : Continuous (fun k : Shell n => ∑ i, k i) :=
    continuous_finsetSum _ fun i _ => continuous_apply i
  exact (coareaEnergy_continuous c n).measurable.prodMk (hs.const_smul c.length).measurable

theorem vacancyTotals_perm {n : ℕ} (c : Constants) (k : Shell n) (π : Equiv.Perm (Fin n)) :
    vacancyTotals c (k ∘ π) = vacancyTotals c k := by
  apply Prod.ext
  · simp only [vacancyTotals, BH.Body.energy, Function.comp_apply]
    exact Equiv.sum_comp π fun i => BH.frequency c (k i)
  · simp only [vacancyTotals, BH.Body.momentum, Function.comp_apply, Equiv.sum_comp π k]

/-- The physical supplier is a measurable family in canonical totals whose
graph law uses the full labelled Cartesian Lebesgue measure (all permutations
and the physical momentum Jacobian). -/
structure VacancyPhysicalDisintegration (c : Constants) (n : ℕ) where
  atTotals : ℝ × Space3 → Measure (Shell n)
  measurable : Measurable atTotals
  liesOver : ∀ z, ∀ᵐ k ∂atTotals z, vacancyTotals c k = z
  graph : ∀ F : (ℝ × Space3) × Shell n → ℝ≥0∞, Measurable F →
    (∫⁻ k, F (vacancyTotals c k, k)) = ∫⁻ z, (∫⁻ k, F (z, k) ∂atTotals z)

private def vacancyWeight {n : ℕ} (μ : Measure (Shell n)) (S T : Set (Shell n))
    (k : Shell n) : ℝ≥0∞ :=
  S.indicator (fun _ => (2 : ℝ≥0∞)⁻¹ * (μ S)⁻¹) k +
    T.indicator (fun _ => (2 : ℝ≥0∞)⁻¹ * (μ T)⁻¹) k

private theorem vacancyWeight_measurable {c : Constants} {n : ℕ}
    (D : VacancyPhysicalDisintegration c n) {S T : Set (Shell n)}
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    Measurable (fun zk : (ℝ × Space3) × Shell n => vacancyWeight (D.atTotals zk.1) S T zk.2) := by
  have side {A : Set (Shell n)} (hA : MeasurableSet A) :
      Measurable (fun zk : (ℝ × Space3) × Shell n =>
        A.indicator (fun _ => (2 : ℝ≥0∞)⁻¹ * (D.atTotals zk.1 A)⁻¹) zk.2) := by
    have hm : Measurable (fun zk : (ℝ × Space3) × Shell n => D.atTotals zk.1 A) :=
      (Measure.measurable_coe hA).comp (D.measurable.comp measurable_fst)
    have hf : Measurable (fun zk : (ℝ × Space3) × Shell n =>
        (2 : ℝ≥0∞)⁻¹ * (D.atTotals zk.1 A)⁻¹) := measurable_const.mul hm.inv
    exact hf.indicator (measurable_snd hA)
  exact (side hS).add (side hT)

private theorem vacancyWeight_finite {n : ℕ} {μ : Measure (Shell n)}
    {S T : Set (Shell n)} (hs : 0 < μ S) (ht : 0 < μ T) (k : Shell n) :
    vacancyWeight μ S T k ≠ ⊤ := by
  unfold vacancyWeight
  have h (A : Set (Shell n)) (ha : 0 < μ A) :
      A.indicator (fun _ => (2 : ℝ≥0∞)⁻¹ * (μ A)⁻¹) k ≠ ⊤ := by
    by_cases hk : k ∈ A
    · rw [indicator_of_mem hk]
      exact ENNReal.mul_ne_top (by norm_num) (ENNReal.inv_ne_top.mpr ha.ne')
    · rw [indicator_of_notMem hk]
      exact ENNReal.zero_ne_top
  exact ENNReal.add_ne_top.mpr ⟨h S hs, h T ht⟩

private theorem vacancyWeight_lintegral {n : ℕ} {μ : Measure (Shell n)} {S T : Set (Shell n)}
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hSp : 0 < μ S) (hSf : μ S < ⊤) (hTp : 0 < μ T) (hTf : μ T < ⊤) :
    ∫⁻ k, vacancyWeight μ S T k ∂μ = 1 := by
  have side {A : Set (Shell n)} (hA : MeasurableSet A) (ha : 0 < μ A) (hf : μ A < ⊤) :
      ∫⁻ k, A.indicator (fun _ => (2 : ℝ≥0∞)⁻¹ * (μ A)⁻¹) k ∂μ = (2 : ℝ≥0∞)⁻¹ := by
    rw [lintegral_indicator hA, lintegral_const, Measure.restrict_apply_univ, mul_assoc,
      ENNReal.inv_mul_cancel ha.ne' hf.ne, mul_one]
  unfold vacancyWeight
  rw [lintegral_add_left (measurable_const.indicator hS), side hS hSp hSf, side hT hTp hTf]
  rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

/-- The amplitude puts half the conditional squared norm on each of the
original and reflected sides. -/
def vacancyCopyWave {c : Constants} {n : ℕ} (D : VacancyPhysicalDisintegration c n)
    (S T : Set (Shell n)) (f : ℝ × Space3 → ℂ) (k : Shell n) : ℂ :=
  ((√(vacancyWeight (D.atTotals (vacancyTotals c k)) S T k).toReal : ℝ) : ℂ) *
    f (vacancyTotals c k)

/-- The square-integral identity for a coefficient on any measurable
spectral region with positive finite conditional volume on both sides. -/
theorem lintegral_sq_vacancyCopyWave {c : Constants} {n : ℕ}
    (D : VacancyPhysicalDisintegration c n) {S T : Set (Shell n)}
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    {Z : Set (ℝ × Space3)} (hmass : ∀ z ∈ Z, 0 < D.atTotals z S ∧ D.atTotals z S < ⊤ ∧
      0 < D.atTotals z T ∧ D.atTotals z T < ⊤)
    {f : ℝ × Space3 → ℂ} (hf : Measurable f) (hZ : ∀ z ∉ Z, f z = 0) :
    (∫⁻ k, ENNReal.ofReal (‖vacancyCopyWave D S T f k‖ ^ 2)) =
    ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) := by
  let W := fun zk : (ℝ × Space3) × Shell n => vacancyWeight (D.atTotals zk.1) S T zk.2
  let G := fun zk : (ℝ × Space3) × Shell n =>
    ((√(W zk).toReal : ℝ) : ℂ) * f zk.1
  have hW : Measurable W := vacancyWeight_measurable D hS hT
  have hr : Measurable (fun zk => ((√(W zk).toReal : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp hW.ennreal_toReal)
  have hG : Measurable G := hr.mul (hf.comp measurable_fst)
  have hTest : Measurable (fun zk => ENNReal.ofReal (‖G zk‖ ^ 2)) :=
    (hG.norm.pow_const _).ennreal_ofReal
  change (∫⁻ k, ENNReal.ofReal (‖G (vacancyTotals c k, k)‖ ^ 2)) = _
  rw [D.graph _ hTest]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ Z
  · obtain ⟨hSp, hSf, hTp, hTf⟩ := hmass z hz
    have hE (k : Shell n) : ENNReal.ofReal (‖G (z, k)‖ ^ 2) =
        W (z, k) * ENNReal.ofReal (‖f z‖ ^ 2) := by
      simp only [G, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      rw [ENNReal.ofReal_toReal (vacancyWeight_finite hSp hTp k)]
    simp_rw [hE]
    have hWz : Measurable (fun k : Shell n => W (z, k)) :=
      hW.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_mul_const _ hWz]
    change (∫⁻ k, vacancyWeight (D.atTotals z) S T k ∂D.atTotals z) * _ = _
    rw [vacancyWeight_lintegral hS hT hSp hSf hTp hTf, one_mul]
  · simp [G, hZ z hz]

def vacancyScalarSpin (n : ℕ) : Spins n := fun _ => sc

/-- A scalar wave in the canonical all-scalar component. -/
def vacancyScalarSector {n : ℕ} (f : Shell n → ℂ) : Sector n :=
  fun k σ => if σ = vacancyScalarSpin n then f k else 0

theorem vacancyScalarSector_valid {n : ℕ} {f : Shell n → ℂ} (hf : MemLp f 2 volume)
    (hperm : ∀ (π : Equiv.Perm (Fin n)) k, f (k ∘ π) = f k) :
    SymmetricSector (vacancyScalarSector f) := by
  refine ⟨fun σ => ?_, fun π => Filter.Eventually.of_forall fun k σ => ?_,
    Filter.Eventually.of_forall fun k σ j => ?_⟩
  · by_cases h : σ = vacancyScalarSpin n
    · simpa only [vacancyScalarSector, ite_eq_left h] using hf
    · simpa only [vacancyScalarSector, ite_eq_right h] using (MemLp.zero' : MemLp (0 : Shell n → ℂ) 2 volume)
  · have he : σ ∘ π = vacancyScalarSpin n ↔ σ = vacancyScalarSpin n := by
      constructor
      · intro h
        funext i
        have e := congrFun h (π.symm i)
        simpa only [Function.comp_apply, Equiv.apply_symm_apply, vacancyScalarSpin] using e
      · rintro rfl
        rfl
    simp only [vacancyScalarSector, he, hperm]
  · have hh (a b : Fin 3) : vacancyScalarSector f k (Function.update σ j (tt a b)) = 0 := by
      apply ite_eq_right
      intro h
      have e := congrFun h j
      simp [vacancyScalarSpin] at e
      cases e
    simp [Screen, hh]

private theorem vacancyScalarSector_pairing {n : ℕ} (f g : Shell n → ℂ) :
    sectorInner (vacancyScalarSector f) (vacancyScalarSector g) = ∫ k, star (f k) * g k := by
  unfold sectorInner
  apply integral_congr_ae
  filter_upwards with k
  rw [Finset.sum_eq_single (vacancyScalarSpin n)]
  · simp [vacancyScalarSector]
  · intro i _ hi
    simp [vacancyScalarSector, hi]
  · simp

theorem vacancyFock_singleSector {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    {n : ℕ} {f : Sector n} (hf : SymmetricSector f) :
    ∃ v : H.E, F.wave n v =ᵐ[volume] f ∧ ∀ m, m ≠ n → F.wave m v =ᵐ[volume] 0 := by
  let w (m : ℕ) : Sector m := if h : n = m then h ▸ f else 0
  have hw (m : ℕ) : SymmetricSector (w m) := by
    by_cases h : n = m
    · subst m
      simpa [w] using hf
    · have hz : vacancyScalarSector (0 : Shell m → ℂ) = 0 := by
        funext k σ
        simp [vacancyScalarSector]
      have hwm : w m = 0 := by simp [w, h]
      rw [hwm, ← hz]
      exact vacancyScalarSector_valid MemLp.zero' (fun _ _ => rfl)
  have hs : Summable (fun m => (sectorInner (w m) (w m)).re) := by
    apply summable_of_ne_finset_zero (s := {n})
    intro m hm
    simp [w, show n ≠ m by simpa [ne_comm] using hm, sectorInner]
  obtain ⟨v, hv⟩ := F.full w hw hs
  exact ⟨v, by simpa [w] using hv n, fun m hm => by simpa [w, hm.symm] using hv m⟩


private theorem vacancySectorInner_congr {n : ℕ} {f f' g g' : Sector n}
    (hf : f =ᵐ[volume] f') (hg : g =ᵐ[volume] g') : sectorInner f g = sectorInner f' g' := by
  apply integral_congr_ae
  filter_upwards [hf, hg] with k hfk hgk
  simp [hfk, hgk]

theorem vacancyFock_pairing {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    {n : ℕ} {v w : H.E} {f g : Sector n}
    (hf : F.wave n v =ᵐ[volume] f) (hg : F.wave n w =ᵐ[volume] g)
    (hzero : ∀ m, m ≠ n → F.wave m w =ᵐ[volume] 0) :
    ⟪v, w⟫_ℂ = sectorInner f g := by
  rw [← (F.inner v w).tsum_eq]
  have ho (m : ℕ) (hm : m ≠ n) : sectorInner (F.wave m v) (F.wave m w) = 0 := by
    rw [vacancySectorInner_congr Filter.EventuallyEq.rfl (hzero m hm)]
    simp [sectorInner]
  rw [tsum_eq_single n ho, vacancySectorInner_congr hf hg]

theorem vacancyScalarSector_L2 {n : ℕ} {f g : Shell n → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    sectorInner (vacancyScalarSector f) (vacancyScalarSector g) =
      ⟪hf.toLp f, hg.toLp g⟫_ℂ := by
  rw [vacancyScalarSector_pairing, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp hf, MemLp.coeFn_toLp hg] with k hk hK
  rw [hk, hK, RCLike.inner_apply']
  rfl

theorem vacancyCopyWave_measurable {c : Constants} {n : ℕ}
    (D : VacancyPhysicalDisintegration c n) {S T : Set (Shell n)}
    (hS : MeasurableSet S) (hT : MeasurableSet T) {f : ℝ × Space3 → ℂ} (hf : Measurable f) :
    Measurable (vacancyCopyWave D S T f) := by
  have hv : Measurable (fun k : Shell n => (vacancyTotals c k, k)) :=
    (vacancyTotals_measurable c n).prodMk measurable_id
  have hw := (vacancyWeight_measurable D hS hT).comp hv
  have h : Measurable (fun k : Shell n =>
      ((√(vacancyWeight (D.atTotals (vacancyTotals c k)) S T k).toReal : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp hw.ennreal_toReal)
  exact h.mul (hf.comp (vacancyTotals_measurable c n))

theorem vacancyCopyWave_perm {c : Constants} {n : ℕ}
    (D : VacancyPhysicalDisintegration c n) {S T : Set (Shell n)}
    (hS : ∀ (π : Equiv.Perm (Fin n)) (k : Shell n), k ∘ π ∈ S ↔ k ∈ S)
    (hT : ∀ (π : Equiv.Perm (Fin n)) (k : Shell n), k ∘ π ∈ T ↔ k ∈ T)
    (f : ℝ × Space3 → ℂ) (π : Equiv.Perm (Fin n)) (k : Shell n) :
    vacancyCopyWave D S T f (k ∘ π) = vacancyCopyWave D S T f k := by
  simp only [vacancyCopyWave, vacancyTotals_perm, vacancyWeight, Set.indicator, hS, hT]

theorem vacancyCopyWave_support {c : Constants} {n : ℕ}
    {D : VacancyPhysicalDisintegration c n} {S T : Set (Shell n)}
    {f : ℝ × Space3 → ℂ} {k : Shell n} (h : vacancyCopyWave D S T f k ≠ 0) :
    k ∈ S ∪ T ∧ f (vacancyTotals c k) ≠ 0 := by
  constructor
  · by_contra ho
    have hs : k ∉ S := fun h => ho (Or.inl h)
    have ht : k ∉ T := fun h => ho (Or.inr h)
    apply h
    simp [vacancyCopyWave, vacancyWeight, indicator_of_notMem hs, indicator_of_notMem ht]
  · intro hz
    exact h (by simp [vacancyCopyWave, hz])

private theorem vacancyUnitLp {n : ℕ} {g : Shell n → ℂ} (hg : Measurable g)
    (h1 : (∫⁻ k, ENNReal.ofReal (‖g k‖ ^ 2)) = 1) :
    ∃ hL : MemLp g 2 volume, ‖hL.toLp g‖ = 1 := by
  have hE : eLpNorm g 2 volume = 1 := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
    simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [h1, ENNReal.one_rpow]
  have hL : MemLp g 2 volume := by rw [memLp_iff, hE]; exact ENNReal.one_lt_top
  exact ⟨hL, by rw [Lp.norm_toLp, hE, ENNReal.toReal_one]⟩

/-- The full physical disintegration yields a unit vector in the symmetric
Fock sector for every normalized measurable spectral coefficient supported
where both allowed patches have positive finite conditional volume. -/
theorem vacancyFockCopy {c : Constants} (x : Realized c) {n : ℕ}
    (D : VacancyPhysicalDisintegration c n) {S T : Set (Shell n)}
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hpermS : ∀ (π : Equiv.Perm (Fin n)) (k : Shell n), k ∘ π ∈ S ↔ k ∈ S)
    (hpermT : ∀ (π : Equiv.Perm (Fin n)) (k : Shell n), k ∘ π ∈ T ↔ k ∈ T)
    {Z : Set (ℝ × Space3)} (hmass : ∀ z ∈ Z, 0 < D.atTotals z S ∧ D.atTotals z S < ⊤ ∧
      0 < D.atTotals z T ∧ D.atTotals z T < ⊤)
    {f : ℝ × Space3 → ℂ} (hf : Measurable f) (hZ : ∀ z ∉ Z, f z = 0)
    (hunit : (∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2)) = 1) :
    ∃ v : x.H.E, ‖v‖ = 1 ∧ x.F.wave n v =ᵐ[volume] vacancyScalarSector (vacancyCopyWave D S T f) ∧
      ∀ m, m ≠ n → x.F.wave m v =ᵐ[volume] 0 := by
  let g := vacancyCopyWave D S T f
  have hN : (∫⁻ k, ENNReal.ofReal (‖g k‖ ^ 2)) = 1 :=
    (lintegral_sq_vacancyCopyWave D hS hT hmass hf hZ).trans hunit
  obtain ⟨hLp, hLg⟩ := vacancyUnitLp (vacancyCopyWave_measurable D hS hT hf) hN
  have hvalid : SymmetricSector (vacancyScalarSector g) :=
    vacancyScalarSector_valid hLp (vacancyCopyWave_perm D hpermS hpermT f)
  obtain ⟨v, hv, hv0⟩ := vacancyFock_singleSector x.F hvalid
  refine ⟨v, ?_, hv, hv0⟩
  have he := (vacancyFock_pairing x.F hv hv hv0).trans (vacancyScalarSector_L2 hLp hLp)
  have heq : ‖v‖ ^ 2 = 1 := by
    have hr := congrArg (RCLike.re (K := ℂ)) he
    rwa [← norm_sq_eq_re_inner, ← norm_sq_eq_re_inner, hLg, one_pow] at hr
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using heq)

/-- Canonical waves remain supported in the chosen strip and patch whenever
the coefficient lives in the corresponding physical spectral region. -/
theorem vacancyFockCopy_wave {c : Constants} (x : Realized c) {n : ℕ}
    {D : VacancyPhysicalDisintegration c n} {S T : Set (Shell n)} {P : Patch n}
    {I : Set ℝ} {Z : Set (ℝ × Space3)} {f : ℝ × Space3 → ℂ} {v : x.H.E}
    (hZ : ∀ z ∉ Z, f z = 0) (hI : ∀ z ∈ Z, z.1 ∈ I ∧ ‖z.2‖ < z.1 / 10)
    (hP : ∀ k ∈ S ∪ T, shape k ∈ P.shapes ∧ scalarLegs c k (vacancyScalarSpin n))
    (hv : x.F.wave n v =ᵐ[volume] vacancyScalarSector (vacancyCopyWave D S T f)) :
    P.wave x I v := by
  filter_upwards [hv] with k hk
  intro σ hσ
  rw [hk, vacancyScalarSector] at hσ
  by_cases he : σ = vacancyScalarSpin n
  · subst σ
    rw [ite_eq_left rfl] at hσ
    obtain ⟨hSup, hcoe⟩ := vacancyCopyWave_support hσ
    have hz : vacancyTotals c k ∈ Z := by
      by_contra hz
      exact hcoe (hZ _ hz)
    exact ⟨(hI _ hz).1, (hI _ hz).2, (hP _ hSup).1, (hP _ hSup).2⟩
  · exact (hσ (ite_eq_right he)).elim

theorem vacancyCopyWave_pairing_zero {c : Constants} {n : ℕ}
    {D : VacancyPhysicalDisintegration c n} {S T S' T' : Set (Shell n)}
    {f g : ℝ × Space3 → ℂ} (h : Disjoint (S ∪ T) (S' ∪ T')) :
    sectorInner (vacancyScalarSector (vacancyCopyWave D S T f))
      (vacancyScalarSector (vacancyCopyWave D S' T' g)) = 0 := by
  rw [vacancyScalarSector_pairing]
  have he : (fun k => star (vacancyCopyWave D S T f k) * vacancyCopyWave D S' T' g k) = 0 := by
    funext k
    by_cases hk : vacancyCopyWave D S T f k = 0
    · simp [hk]
    · have h' : vacancyCopyWave D S' T' g k = 0 := by
        by_contra he
        exact Set.disjoint_left.mp h (vacancyCopyWave_support hk).1 (vacancyCopyWave_support he).1
      simp [h']
  rw [he]
  simp


/-- Data for one spectral coefficient on an allowed physical region.
The two supports come from the original and reflected sides of the same
vacancy patch. Their conditional volumes use the physical disintegration. -/
structure VacancyFockCopyInput {c : Constants} {n : ℕ}
    (D : VacancyPhysicalDisintegration c n) (P : Patch n) (I : Set ℝ) where
  side : Set (Shell n)
  mate : Set (Shell n)
  sideMeasured : MeasurableSet side
  mateMeasured : MeasurableSet mate
  sidePerm : ∀ (π : Equiv.Perm (Fin n)) (k : Shell n), k ∘ π ∈ side ↔ k ∈ side
  matePerm : ∀ (π : Equiv.Perm (Fin n)) (k : Shell n), k ∘ π ∈ mate ↔ k ∈ mate
  sideShape : ∀ k ∈ side, shape k ∈ P.side
  mateShape : ∀ k ∈ mate, shape k ∈ (fun y : Shell n => -y) '' P.side
  scalar : ∀ k ∈ side ∪ mate, scalarLegs c k (vacancyScalarSpin n)
  totalsRegion : Set (ℝ × Space3)
  strip : ∀ z ∈ totalsRegion, z.1 ∈ I ∧ ‖z.2‖ < z.1 / 10
  mass : ∀ z ∈ totalsRegion, 0 < D.atTotals z side ∧ D.atTotals z side < ⊤ ∧
    0 < D.atTotals z mate ∧ D.atTotals z mate < ⊤
  coefficient : ℝ × Space3 → ℂ
  coefficientMeasurable : Measurable coefficient
  coefficientSupport : ∀ z ∉ totalsRegion, coefficient z = 0
  coefficientUnit : (∫⁻ z, ENNReal.ofReal (‖coefficient z‖ ^ 2)) = 1

namespace VacancyFockCopyInput

variable {c : Constants} {n : ℕ} {D : VacancyPhysicalDisintegration c n}
  {P : Patch n} {I : Set ℝ}

theorem shape_mem (C : VacancyFockCopyInput D P I) {k : Shell n} (hk : k ∈ C.side ∪ C.mate) :
    shape k ∈ P.shapes :=
  hk.elim (fun h => Or.inl (C.sideShape k h)) (fun h => Or.inr (C.mateShape k h))

theorem supports_disjoint (C : VacancyFockCopyInput D P I) : Disjoint C.side C.mate :=
  Set.disjoint_left.mpr fun k hS hT => Set.disjoint_left.mp P.opposite (C.sideShape k hS) (C.mateShape k hT)

private theorem vector_exists (C : VacancyFockCopyInput D P I) (x : Realized c) :
    ∃ v : x.H.E, ‖v‖ = 1 ∧
      x.F.wave n v =ᵐ[volume] vacancyScalarSector (vacancyCopyWave D C.side C.mate C.coefficient) ∧
      ∀ m, m ≠ n → x.F.wave m v =ᵐ[volume] 0 :=
  vacancyFockCopy x D C.sideMeasured C.mateMeasured C.sidePerm C.matePerm C.mass
    C.coefficientMeasurable C.coefficientSupport C.coefficientUnit

/-- The actual symmetric Fock vector of a permitted spectral coefficient. -/
def vector (C : VacancyFockCopyInput D P I) (x : Realized c) : x.H.E :=
  (C.vector_exists x).choose

theorem vector_norm (C : VacancyFockCopyInput D P I) (x : Realized c) : ‖C.vector x‖ = 1 :=
  (C.vector_exists x).choose_spec.1

theorem vector_main (C : VacancyFockCopyInput D P I) (x : Realized c) :
    x.F.wave n (C.vector x) =ᵐ[volume]
      vacancyScalarSector (vacancyCopyWave D C.side C.mate C.coefficient) :=
  (C.vector_exists x).choose_spec.2.1

theorem vector_other (C : VacancyFockCopyInput D P I) (x : Realized c) (m : ℕ) (hm : m ≠ n) :
    x.F.wave m (C.vector x) =ᵐ[volume] 0 :=
  (C.vector_exists x).choose_spec.2.2 m hm

theorem vector_wave (C : VacancyFockCopyInput D P I) (x : Realized c) : P.wave x I (C.vector x) :=
  vacancyFockCopy_wave x C.coefficientSupport C.strip
    (fun _ hk => ⟨C.shape_mem hk, C.scalar _ hk⟩) (C.vector_main x)

theorem vector_orthogonal {Q : Patch n} {J : Set ℝ} (C : VacancyFockCopyInput D P I)
    (C' : VacancyFockCopyInput D Q J) (x : Realized c) (h : Disjoint P.shapes Q.shapes) :
    ⟪C.vector x, C'.vector x⟫_ℂ = 0 := by
  have hd : Disjoint (C.side ∪ C.mate) (C'.side ∪ C'.mate) :=
    Set.disjoint_left.mpr fun _ hk hk' => Set.disjoint_left.mp h (C.shape_mem hk) (C'.shape_mem hk')
  rw [vacancyFock_pairing x.F (C.vector_main x) (C'.vector_main x) (C'.vector_other x)]
  exact vacancyCopyWave_pairing_zero hd

theorem vector_orthogonal_count {m : ℕ} {D' : VacancyPhysicalDisintegration c m} {Q : Patch m}
    {J : Set ℝ} (C : VacancyFockCopyInput D P I) (C' : VacancyFockCopyInput D' Q J) (x : Realized c)
    (hn : n ≠ m) : ⟪C.vector x, C'.vector x⟫_ℂ = 0 := by
  rw [← (x.F.inner (C.vector x) (C'.vector x)).tsum_eq]
  have hz (l : ℕ) : sectorInner (x.F.wave l (C.vector x)) (x.F.wave l (C'.vector x)) = 0 := by
    by_cases hl : l = n
    · subst l
      rw [vacancySectorInner_congr Filter.EventuallyEq.rfl (C'.vector_other x _ hn)]
      simp [sectorInner]
    · rw [vacancySectorInner_congr (C.vector_other x _ hl) Filter.EventuallyEq.rfl]
      simp [sectorInner]
  simp [hz]

end VacancyFockCopyInput

private theorem vacancyPatch_wave_zero {c : Constants} (x : Realized c) {n : ℕ}
    {P : Patch n} {I : Set ℝ} {v : x.H.E} (h : x.F.wave n v =ᵐ[volume] 0) : P.wave x I v := by
  filter_upwards [h] with k hk σ hσ
  exact (hσ (congrFun hk σ)).elim

theorem vacancyFive_reads {c : Constants} (x : Realized c) {D : VacancyPhysicalDisintegration c 5}
    {I : Set ℝ} {V : Vacancy x I} (C : VacancyFockCopyInput D V.five I) :
    V.reads (C.vector x) :=
  ⟨fun n hn _ => C.vector_other x n hn, C.vector_wave x, vacancyPatch_wave_zero x
    (C.vector_other x 6 (by decide))⟩

theorem vacancySix_reads {c : Constants} (x : Realized c) {D : VacancyPhysicalDisintegration c 6}
    {I : Set ℝ} {V : Vacancy x I} (C : VacancyFockCopyInput D V.six I) :
    V.reads (C.vector x) :=
  ⟨fun n _ hn => C.vector_other x n hn, vacancyPatch_wave_zero x
    (C.vector_other x 5 (by decide)), C.vector_wave x⟩

private theorem vacancyCopyOrthonormal {c : Constants} (x : Realized c) {n : ℕ}
    {D : VacancyPhysicalDisintegration c n} {ι : Type*} {P : ι → Patch n} {I : ι → Set ℝ}
    (hP : Pairwise (fun i j => Disjoint (P i).shapes (P j).shapes))
    (C : ∀ i, VacancyFockCopyInput D (P i) (I i)) :
    Orthonormal ℂ (fun i => (C i).vector x) :=
  ⟨fun i => (C i).vector_norm x, fun i j hij => (C i).vector_orthogonal (C j) x (hP hij)⟩

/-- Install the full Hilbert sum of labelled coefficients in one symmetric
particle count. Every label uses the original and reflected physical patches. -/
def vacancyLabelIsometry {c : Constants} (x : Realized c) {n : ℕ}
    {D : VacancyPhysicalDisintegration c n} {ι : Type*} {P : ι → Patch n} {I : ι → Set ℝ}
    (hP : Pairwise (fun i j => Disjoint (P i).shapes (P j).shapes))
    (C : ∀ i, VacancyFockCopyInput D (P i) (I i)) : lp (fun _ : ι => ℂ) 2 →ₗᵢ[ℂ] x.H.E :=
  (vacancyCopyOrthonormal x hP C).orthogonalFamily.linearIsometry

theorem vacancyLabelIsometry_single {c : Constants} (x : Realized c) {n : ℕ}
    {D : VacancyPhysicalDisintegration c n} {ι : Type*} [DecidableEq ι]
    {P : ι → Patch n} {I : ι → Set ℝ}
    (hP : Pairwise (fun i j => Disjoint (P i).shapes (P j).shapes))
    (C : ∀ i, VacancyFockCopyInput D (P i) (I i)) (i : ι) (z : ℂ) :
    vacancyLabelIsometry x hP C (lp.single 2 i z) = z • (C i).vector x := by
  rw [vacancyLabelIsometry, OrthogonalFamily.linearIsometry_apply_single]
  rfl

theorem vacancyLabelIsometry_hasSum {c : Constants} (x : Realized c) {n : ℕ}
    {D : VacancyPhysicalDisintegration c n} {ι : Type*} {P : ι → Patch n} {I : ι → Set ℝ}
    (hP : Pairwise (fun i j => Disjoint (P i).shapes (P j).shapes))
    (C : ∀ i, VacancyFockCopyInput D (P i) (I i)) (u : lp (fun _ : ι => ℂ) 2) :
    HasSum (fun i => u i • (C i).vector x) (vacancyLabelIsometry x hP C u) :=
  (vacancyCopyOrthonormal x hP C).orthogonalFamily.hasSum_linearIsometry u


/-- Reflection on the canonical base of physical totals. -/
def vacancyReflectTotals (z : ℝ × Space3) : ℝ × Space3 := (z.1, -z.2)

theorem vacancyTotals_neg {n : ℕ} (c : Constants) (k : Shell n) :
    vacancyTotals c (-k) = vacancyReflectTotals (vacancyTotals c k) := by
  apply Prod.ext
  · simp [vacancyTotals, vacancyReflectTotals, BH.Body.energy, BH.frequency]
  · simp [vacancyTotals, vacancyReflectTotals, BH.Body.momentum, Finset.sum_neg_distrib, smul_neg]

/-- If physical disintegration intertwines reflection of momenta, the equal
half-weight profiles intertwine conjugation and momentum reversal for
coefficients with the corresponding symmetry. -/
theorem vacancyCopyWave_reflect {c : Constants} {n : ℕ} (D : VacancyPhysicalDisintegration c n)
    (hD : ∀ z, Measure.map (fun k : Shell n => -k) (D.atTotals z) =
      D.atTotals (vacancyReflectTotals z))
    {S : Set (Shell n)} (hS : MeasurableSet S) {f : ℝ × Space3 → ℂ}
    (hf : ∀ z, f (vacancyReflectTotals z) = star (f z)) (k : Shell n) :
    vacancyCopyWave D S ((fun q : Shell n => -q) '' S) f (-k) =
      star (vacancyCopyWave D S ((fun q : Shell n => -q) '' S) f k) := by
  let T := (fun q : Shell n => -q) '' S
  have hT₁ : (fun q : Shell n => -q) ⁻¹' S = T := by
    ext q
    constructor
    · exact fun h => ⟨-q, h, neg_neg q⟩
    · rintro ⟨q', hq, rfl⟩
      simpa only [mem_preimage, neg_neg] using hq
  have hT₂ : (fun q : Shell n => -q) ⁻¹' T = S := by
    rw [← hT₁]
    ext q
    simp only [mem_preimage, neg_neg]
  have hT := hT₁ ▸ continuous_neg.measurable hS
  let z := vacancyTotals c k
  have heS : D.atTotals (vacancyReflectTotals z) S = D.atTotals z T := by
    rw [← hD z, Measure.map_apply continuous_neg.measurable hS, hT₁]
  have heT : D.atTotals (vacancyReflectTotals z) T = D.atTotals z S := by
    rw [← hD z, Measure.map_apply continuous_neg.measurable hT, hT₂]
  have hs : -k ∈ S ↔ k ∈ T := by rw [← hT₁]; rfl
  have ht : -k ∈ T ↔ k ∈ S := by rw [← hT₂]; rfl
  have hw : vacancyWeight (D.atTotals (vacancyReflectTotals z)) S T (-k) =
      vacancyWeight (D.atTotals z) S T k := by
    simp only [vacancyWeight, Set.indicator, heS, heT, hs, ht]
    exact add_comm _ _
  change vacancyCopyWave D S T f (-k) = star (vacancyCopyWave D S T f k)
  simp only [vacancyCopyWave, vacancyTotals_neg, ← show z = vacancyTotals c k from rfl, hw, hf]
  simp [star_mul, mul_comm]

/-- Positive inverse radius of a timelike level, with zero extension. -/
def vacancyMovingRadius (c : Constants) {n : ℕ} (z : ℝ × Space3)
    (u : VacancyDirection n) : ℝ :=
  if h : ‖z.2‖ < z.1 then
    (vacancyMovingRadius_exists c z.2 (vacancyRestClose u.val) (vacancyRestRate_pos c u) h).exists.choose
  else 0

theorem vacancyMovingRadius_spec (c : Constants) {n : ℕ} {z : ℝ × Space3}
    (hz : ‖z.2‖ < z.1) (u : VacancyDirection n) :
    0 < vacancyMovingRadius c z u ∧
      vacancyMovingEnergy c z.2 (vacancyRestClose u.val) (vacancyMovingRadius c z u) = z.1 := by
  rw [vacancyMovingRadius, dite_eq_left hz]
  exact (vacancyMovingRadius_exists c z.2 (vacancyRestClose u.val)
    (vacancyRestRate_pos c u) hz).exists.choose_spec

private theorem vacancyMovingRadius_eq (c : Constants) {n : ℕ} {z : ℝ × Space3}
    (hz : ‖z.2‖ < z.1) (u : VacancyDirection n) {r : ℝ} (hr : 0 < r)
    (he : vacancyMovingEnergy c z.2 (vacancyRestClose u.val) r = z.1) :
    vacancyMovingRadius c z u = r := by
  obtain ⟨s, _, hu⟩ := vacancyMovingRadius_exists c z.2 (vacancyRestClose u.val)
    (vacancyRestRate_pos c u) hz
  exact (hu _ (vacancyMovingRadius_spec c hz u)).trans (hu _ ⟨hr, he⟩).symm

private theorem vacancyMoved_continuous (c : Constants) (n : ℕ) :
    Continuous (fun v : (Space3 × ℝ) × VacancyDirection n =>
      vacancyMoved c v.1.1 v.1.2 (vacancyRestClose v.2.val)) := by
  apply continuous_pi
  intro i
  have hp : Continuous (fun v : (Space3 × ℝ) × VacancyDirection n => v.1.1) :=
    continuous_fst.comp continuous_fst
  have hr : Continuous (fun v : (Space3 × ℝ) × VacancyDirection n => v.1.2) :=
    continuous_snd.comp continuous_fst
  exact ((continuous_const_smul ((((n + 1 : ℕ) : ℝ) * c.length)⁻¹)).comp hp).add
    (hr.smul
      ((continuous_apply i).comp
        ((vacancyRestClose_continuous n).comp (continuous_subtype_val.comp continuous_snd))))

private theorem vacancyMovingRadius_lt_iff (c : Constants) {n : ℕ}
    {z : ℝ × Space3} (hz : ‖z.2‖ < z.1) (u : VacancyDirection n)
    {t : ℝ} (ht : 0 < t) :
    vacancyMovingRadius c z u < t ↔
      z.1 < vacancyMovingEnergy c z.2 (vacancyRestClose u.val) t := by
  obtain ⟨hr, he⟩ := vacancyMovingRadius_spec c hz u
  constructor
  · intro h
    rw [← he]
    exact vacancyMovingEnergy_strict c _ _ hr h (he ▸ hz)
  · intro h
    rcases lt_trichotomy (vacancyMovingRadius c z u) t with hlt | heq | hgt
    · exact hlt
    · rw [heq] at he
      exact False.elim (h.ne he.symm)
    · have h' := vacancyMovingEnergy_strict c z.2 (vacancyRestClose u.val) ht hgt (hz.trans h)
      rw [he] at h'
      exact False.elim (lt_asymm h h')

theorem vacancyMovingRadius_measurable (c : Constants) (n : ℕ) :
    Measurable (fun v : (ℝ × Space3) × VacancyDirection n => vacancyMovingRadius c v.1 v.2) := by
  apply measurable_of_Iio
  intro t
  let T : Set ((ℝ × Space3) × VacancyDirection n) := {v | ‖v.1.2‖ < v.1.1}
  have hT : MeasurableSet T :=
    measurableSet_lt (measurable_snd.comp measurable_fst).norm (measurable_fst.comp measurable_fst)
  by_cases ht : 0 < t
  · let V : Set ((ℝ × Space3) × VacancyDirection n) :=
      {v | v.1.1 < vacancyMovingEnergy c v.1.2 (vacancyRestClose v.2.val) t}
    have hV : MeasurableSet V := by
      apply measurableSet_lt (measurable_fst.comp measurable_fst)
      exact (coareaEnergy_continuous c _).measurable.comp
        ((vacancyMoved_continuous c n).measurable.comp
          (((measurable_snd.comp measurable_fst).prodMk measurable_const).prodMk measurable_snd))
    convert (hT.inter hV).union hT.compl using 1
    ext v
    by_cases hz : ‖v.1.2‖ < v.1.1
    · simpa only [mem_preimage, mem_Iio, mem_union, mem_inter_iff, mem_compl_iff, T, V,
        mem_ofPred_eq, hz, true_and, not_true_eq_false, or_false] using vacancyMovingRadius_lt_iff c hz v.2 ht
    · simp [T, vacancyMovingRadius, hz, ht]
  · convert (MeasurableSet.empty : MeasurableSet (∅ : Set ((ℝ × Space3) × VacancyDirection n))) using 1
    ext v
    change vacancyMovingRadius c v.1 v.2 < t ↔ False
    by_cases hz : ‖v.1.2‖ < v.1.1
    · exact iff_false_intro (not_lt.mpr ((not_lt.mp ht).trans (vacancyMovingRadius_spec c hz v.2).1.le))
    · simp [vacancyMovingRadius, hz, ht]

/-- The shell point at fixed physical energy and momentum. -/
def vacancyMovingAtTotals (c : Constants) {n : ℕ} (z : ℝ × Space3)
    (u : VacancyDirection n) : Shell (n + 1) :=
  vacancyMoved c z.2 (vacancyMovingRadius c z u) (vacancyRestClose u.val)

theorem vacancyMovingAtTotals_measurable (c : Constants) (n : ℕ) :
    Measurable (fun v : (ℝ × Space3) × VacancyDirection n => vacancyMovingAtTotals c v.1 v.2) :=
  (vacancyMoved_continuous c n).measurable.comp
    (((measurable_snd.comp measurable_fst).prodMk (vacancyMovingRadius_measurable c n)).prodMk measurable_snd)

theorem vacancyMovingAtTotals_eq (c : Constants) {n : ℕ} {z : ℝ × Space3}
    (hz : ‖z.2‖ < z.1) (u : VacancyDirection n) :
    vacancyTotals c (vacancyMovingAtTotals c z u) = z :=
  Prod.ext (vacancyMovingRadius_spec c hz u).2
    (vacancyMoved_momentum c z.2 _ (vacancyRestClose_sum u.val))

private def vacancyMovingSlope {n : ℕ} (c : Constants) (y k : Shell (n + 1)) : ℝ :=
  c.length * ∑ i, ⟪k i, y i⟫_ℝ / ‖k i‖

private theorem vacancyMovingSlope_eq_deriv {n : ℕ} (c : Constants) (p : Space3) (y : Shell (n + 1))
    (r : ℝ) (hlegs : ∀ i, vacancyMoved c p r y i ≠ 0) :
    vacancyMovingSlope c y (vacancyMoved c p r y) = deriv (vacancyMovingEnergy c p y) r := by
  have h (i : Fin (n + 1)) :
      HasDerivAt (fun s => ‖vacancyMoved c p s y i‖)
        (⟪vacancyMoved c p r y i, y i⟫_ℝ / ‖vacancyMoved c p r y i‖) r := by
    have hlin : HasDerivAt (fun s : ℝ => vacancyMoved c p s y i) (y i) r := by
      exact ((hasDerivAt_id r).smul_const (y i)).const_add (vacancyCentre c p n) |>.congr_deriv (one_smul ℝ _)
    have hs := hlin.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hlegs i)))
    simp only [Real.sqrt_sq (norm_nonneg _)] at hs
    exact hs.congr_deriv (by ring)
  have hsum := (HasDerivAt.sum fun i (_ : i ∈ Finset.univ) => h i).const_mul c.length
  have he : vacancyMovingEnergy c p y =
      fun s => c.length * (∑ i, fun t => ‖vacancyMoved c p t y i‖) s := by
    funext s
    simp only [vacancyMovingEnergy, coareaEnergy_eq, Finset.sum_apply]
  rw [he, hsum.deriv]
  rfl

private theorem vacancyMovingSlope_measurable (c : Constants) (n : ℕ) :
    Measurable (fun v : Shell (n + 1) × Shell (n + 1) => vacancyMovingSlope c v.1 v.2) := by
  apply measurable_const.mul
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (((measurable_pi_apply i).comp measurable_snd).inner
    ((measurable_pi_apply i).comp measurable_fst)).div ((measurable_pi_apply i).comp measurable_snd).norm

/-- The polar density after elimination of the moving energy. The Cartesian
momentum coordinate adds the constant Jacobian `length⁻³`. -/
def vacancyMovingDensity (c : Constants) {n : ℕ} (z : ℝ × Space3) (u : VacancyDirection n) : ℝ≥0∞ :=
  if ‖z.2‖ < z.1 ∧ ∀ i, vacancyMovingAtTotals c z u i ≠ 0 then
    ENNReal.ofReal ((vacancyMovingRadius c z u) ^ vacancyRadialPower n /
      vacancyMovingSlope c (vacancyRestClose u.val) (vacancyMovingAtTotals c z u))
  else 0

theorem vacancyMovingDensity_measurable (c : Constants) (n : ℕ) :
    Measurable (fun v : (ℝ × Space3) × VacancyDirection n => vacancyMovingDensity c v.1 v.2) := by
  have hk := vacancyMovingAtTotals_measurable c n
  have hy : Measurable (fun v : (ℝ × Space3) × VacancyDirection n => vacancyRestClose v.2.val) :=
    (vacancyRestClose_continuous n).measurable.comp (measurable_subtype_coe.comp measurable_snd)
  refine Measurable.ite ?_ (((vacancyMovingRadius_measurable c n).pow_const _).div
    ((vacancyMovingSlope_measurable c n).comp (hy.prodMk hk))).ennreal_ofReal measurable_const
  refine (measurableSet_lt (measurable_snd.comp measurable_fst).norm
    (measurable_fst.comp measurable_fst)).inter ?_
  change MeasurableSet {v : (ℝ × Space3) × VacancyDirection n |
    ∀ i, vacancyMovingAtTotals c v.1 v.2 i ≠ 0}
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_eq_fun ((measurable_pi_apply i).comp hk) measurable_const).compl

private def vacancyMomentumShear (n : ℕ) : Space3 × Shell n ≃ᵐ Space3 × Shell n where
  toFun v := ((∑ i, v.2 i) + v.1, v.2)
  invFun v := (v.1 - ∑ i, v.2 i, v.2)
  left_inv v := Prod.ext (add_sub_cancel_left _ _) rfl
  right_inv v := Prod.ext (add_sub_cancel _ _) rfl
  measurable_toFun := by change Measurable (fun v : Space3 × Shell n => (_, _)); fun_prop
  measurable_invFun := by change Measurable (fun v : Space3 × Shell n => (_, _)); fun_prop

private def vacancyCentredShear (n : ℕ) : Space3 × Shell n ≃ᵐ Space3 × Shell n where
  toFun v := (v.1, fun i => v.2 i - (((n + 1 : ℕ) : ℝ)⁻¹ • v.1))
  invFun v := (v.1, fun i => v.2 i + (((n + 1 : ℕ) : ℝ)⁻¹ • v.1))
  left_inv v := Prod.ext rfl (funext fun _ => sub_add_cancel _ _)
  right_inv v := Prod.ext rfl (funext fun _ => add_sub_cancel_right _ _)
  measurable_toFun := by
    exact measurable_fst.prodMk (Measurable.of_eval fun i =>
      ((measurable_pi_apply i).comp measurable_snd).sub ((measurable_const_smul (((n + 1 : ℕ) : ℝ)⁻¹)).comp measurable_fst))
  measurable_invFun := by
    exact measurable_fst.prodMk (Measurable.of_eval fun i =>
      ((measurable_pi_apply i).comp measurable_snd).add ((measurable_const_smul (((n + 1 : ℕ) : ℝ)⁻¹)).comp measurable_fst))

private def vacancyCartesianChart (n : ℕ) : Shell (n + 1) ≃ᵐ Space3 × Shell n :=
  ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Space3) (Fin.last n)).trans
    (vacancyMomentumShear n)).trans (vacancyCentredShear n)

private theorem vacancyCartesianChart_preserving (n : ℕ) :
    MeasurePreserving (vacancyCartesianChart n) volume volume := by
  have hs : MeasurePreserving (vacancyMomentumShear n) volume volume := by
    have h := (MeasurePreserving.id (volume : Measure (Shell n))).skew_product
      (g := fun q : Shell n => fun t : Space3 => (∑ i, q i) + t) (by fun_prop)
      (Filter.Eventually.of_forall fun q => (measurePreserving_add_left volume (∑ i, q i)).map_eq)
    exact Measure.measurePreserving_swap.comp (h.comp Measure.measurePreserving_swap)
  have hc : MeasurePreserving (vacancyCentredShear n) volume volume := by
    refine (MeasurePreserving.id (volume : Measure Space3)).skew_product
      (g := fun p q => q - fun _ : Fin n => (((n + 1 : ℕ) : ℝ)⁻¹ • p)) ?_ ?_
    · exact Measurable.of_eval fun i =>
        ((measurable_pi_apply i).comp measurable_snd).sub ((measurable_const_smul (((n + 1 : ℕ) : ℝ)⁻¹)).comp measurable_fst)
    · exact Filter.Eventually.of_forall fun p =>
        (measurePreserving_sub_right volume (fun _ : Fin n => (((n + 1 : ℕ) : ℝ)⁻¹ • p))).map_eq
  exact hc.comp (hs.comp (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => Space3) (Fin.last n)))

private theorem vacancyCartesianChart_apply (n : ℕ) (k : Shell (n + 1)) :
    vacancyCartesianChart n k =
      (∑ i, k i, fun i => k i.castSucc - (((n + 1 : ℕ) : ℝ)⁻¹ • ∑ j, k j)) := by
  have h := Fin.sum_univ_castSucc k
  change ((∑ i : Fin n, k ((Fin.last n).succAbove i)) + k (Fin.last n), fun i =>
    k ((Fin.last n).succAbove i) - (((n + 1 : ℕ) : ℝ)⁻¹ •
      ((∑ i : Fin n, k ((Fin.last n).succAbove i)) + k (Fin.last n)))) = _
  simp only [Fin.succAbove_last, ← h]

/-- Recover all momenta from the physical total and the centred free legs. -/
def vacancyPhysicalAtMomentum (c : Constants) {n : ℕ} (p : Space3) (q : Shell n) :
    Shell (n + 1) :=
  vacancyMoved c p 1 (vacancyRestClose q)

private theorem vacancyPhysicalAtMomentum_measurable (c : Constants) (n : ℕ) :
    Measurable (fun v : Space3 × Shell n => vacancyPhysicalAtMomentum c v.1 v.2) := by
  apply Measurable.of_eval
  intro i
  exact ((measurable_const_smul ((((n + 1 : ℕ) : ℝ) * c.length)⁻¹)).comp measurable_fst).add
    ((measurable_const_smul (1 : ℝ)).comp ((measurable_pi_apply i).comp
      ((vacancyRestClose_continuous n).measurable.comp measurable_snd)))

private theorem vacancyCartesianChart_symm_physical (c : Constants) {n : ℕ}
    (t : Space3) (q : Shell n) :
    (vacancyCartesianChart n).symm (t, q) = vacancyPhysicalAtMomentum c (c.length • t) q := by
  apply (vacancyCartesianChart n).injective
  rw [MeasurableEquiv.apply_symm_apply, vacancyCartesianChart_apply]
  have hp := vacancyMoved_momentum c (c.length • t) 1 (vacancyRestClose_sum q)
  change c.length • (∑ i, vacancyPhysicalAtMomentum c (c.length • t) q i) = c.length • t at hp
  have hs := smul_right_injective Space3 (coareaLength_pos c).ne' hp
  have hc : vacancyCentre c (c.length • t) n = (((n + 1 : ℕ) : ℝ)⁻¹ • t) := by
    rw [vacancyCentre, smul_smul]
    have hn : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    congr 1
    field_simp [(coareaLength_pos c).ne']
  rw [hs]
  refine Prod.ext (show t = t from rfl) ?_
  funext i
  simp only [vacancyPhysicalAtMomentum, vacancyMoved, hc, one_smul, vacancyRestClose, Fin.snoc_castSucc]
  exact (add_sub_cancel_left _ _).symm

/-- Cartesian disintegration in physical momentum, before resolving the
energy. Eliminating the last momentum has determinant one in raw momentum,
so the only factor is the rescaling to physical momentum. -/
theorem lintegral_vacancyCartesian {n : ℕ} (c : Constants)
    {G : Space3 × Shell (n + 1) → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ k, G (BH.Body.momentum c k, k)) =
      ENNReal.ofReal ((c.length ^ 3)⁻¹) * ∫⁻ p : Space3, ∫⁻ q : Shell n,
        G (p, vacancyPhysicalAtMomentum c p q) := by
  let J := fun v : Space3 × Shell n => G (v.1, vacancyPhysicalAtMomentum c v.1 v.2)
  have hJ : Measurable J := hG.comp (measurable_fst.prodMk (vacancyPhysicalAtMomentum_measurable c n))
  let K := fun v : Space3 × Shell n => J (c.length • v.1, v.2)
  have hK : Measurable K := hJ.comp (((measurable_const_smul c.length).comp measurable_fst).prodMk measurable_snd)
  calc
    _ = ∫⁻ v : Space3 × Shell n, K v := by
      rw [((vacancyCartesianChart_preserving n).symm (vacancyCartesianChart n)).lintegral_map_equiv
        (fun k => G (BH.Body.momentum c k, k)) (vacancyCartesianChart n).symm]
      apply lintegral_congr
      rintro ⟨t, q⟩
      rw [vacancyCartesianChart_symm_physical c t q]
      change G (BH.Body.momentum c (vacancyMoved c (c.length • t) 1 (vacancyRestClose q)),
        vacancyPhysicalAtMomentum c (c.length • t) q) = _
      rw [vacancyMoved_momentum c _ _ (vacancyRestClose_sum q)]
    _ = ∫⁻ t : Space3, ∫⁻ q : Shell n, J (c.length • t, q) := lintegral_prod _ hK.aemeasurable
    _ = _ := by
      have hm : Measurable (fun p : Space3 => ∫⁻ q : Shell n, J (p, q)) := hJ.lintegral_prod_right
      rw [← lintegral_map hm (measurable_const_smul c.length),
        Measure.map_addHaar_smul _ (coareaLength_pos c).ne', finrank_euclideanSpace_fin,
        abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (coareaLength_pos c).le _)), lintegral_smul_measure]
      rfl

/-- The open set of timelike totals with all momentum legs nonzero. -/
def vacancyRegularTotals (c : Constants) {n : ℕ} (k : Shell n) : Prop :=
  ‖BH.Body.momentum c k‖ < BH.Body.energy c k ∧ ∀ i, k i ≠ 0

private theorem vacancyRegularTotals_measurable (c : Constants) (n : ℕ) :
    MeasurableSet {k : Shell n | vacancyRegularTotals c k} :=
  (measurableSet_lt ((vacancyTotals_measurable c n).snd.norm)
    (vacancyTotals_measurable c n).fst).inter
    (show MeasurableSet {k : Shell n | ∀ i, k i ≠ 0} by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i =>
        (measurableSet_eq_fun (measurable_pi_apply i) measurable_const).compl)

private theorem ae_vacancyOffLine (p : Space3) : ∀ᵐ x ∂(volume : Measure Space3),
    x ∉ Submodule.span ℝ {p} := by
  have hp : Submodule.span ℝ {p} ≠ ⊤ := by
    intro he
    by_cases hz : p = 0
    · simp [hz] at he
    · have h := finrank_span_singleton (K := ℝ) hz
      rw [he, finrank_top, finrank_euclideanSpace_fin] at h
      omega
  exact ae_iff.mpr (by simpa using Measure.addHaar_submodule volume _ hp)

private theorem vacancyTimelike_split {n : ℕ} (q : Shell n) (x : Space3)
    (hq : 0 < ∑ i, ‖q i‖) (hx : x ∉ Submodule.span ℝ {∑ i, q i}) :
    ‖(∑ i, q i) + x‖ < (∑ i, ‖q i‖) + ‖x‖ := by
  let t := ∑ i, q i
  have ht : ‖t‖ ≤ ∑ i, ‖q i‖ := norm_sum_le _ _
  refine lt_of_le_of_ne ((norm_add_le t x).trans (add_le_add_left ht ‖x‖)) ?_
  intro he
  have heq : ‖t + x‖ = ‖t‖ + ‖x‖ :=
    le_antisymm (norm_add_le t x) (he ▸ add_le_add_left ht ‖x‖)
  have ht' : ‖t‖ = ∑ i, ‖q i‖ := add_right_cancel (heq.symm.trans he)
  have h : ‖t‖ • x = ‖x‖ • t := norm_add_eq_iff_real.mp (by
    simpa only [add_comm x t, add_comm ‖x‖ ‖t‖] using heq)
  have hm : x = (‖t‖⁻¹ * ‖x‖) • t := by
    rw [← smul_smul, ← h, smul_smul, inv_mul_cancel₀ ((ht'.symm ▸ hq).ne'), one_smul]
  exact hx (Submodule.mem_span_singleton.mpr ⟨_, hm.symm⟩)

theorem ae_vacancyRegularTotals {n : ℕ} [NeZero n] (c : Constants) :
    ∀ᵐ k : Shell (n + 1) ∂volume, vacancyRegularTotals c k := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Space3) (Fin.last n)
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => Space3) (Fin.last n)).symm e
  have hm : MeasurableSet {v : Space3 × Shell n | vacancyRegularTotals c (e.symm v)} :=
    e.symm.measurable (vacancyRegularTotals_measurable c (n + 1))
  rw [← he.map_eq, ae_map_iff he.measurable.aemeasurable (vacancyRegularTotals_measurable c (n + 1))]
  change ∀ᵐ v ∂(volume : Measure Space3).prod (volume : Measure (Shell n)),
    vacancyRegularTotals c (e.symm v)
  rw [Measure.ae_prod_iff_ae_ae hm, Measure.ae_ae_comm hm]
  have haq : ∀ᵐ q : Shell n ∂volume, ∀ i, q i ≠ 0 :=
    ae_all_iff.mpr fun i => Measure.ae_eval_ne (μ := fun _ : Fin n => (volume : Measure Space3)) i 0
  filter_upwards [haq] with q hq
  filter_upwards [ae_vacancyOffLine (∑ i, q i)] with x hx
  have hqpos : 0 < ∑ i, ‖q i‖ :=
    Finset.sum_pos' (fun _ _ => norm_nonneg _) ⟨0, Finset.mem_univ _, norm_pos_iff.mpr (hq 0)⟩
  have hx0 : x ≠ 0 := fun h => hx (h ▸ Submodule.zero_mem _)
  have hclose : e.symm (x, q) = Fin.snoc q x := by
    apply e.injective
    rw [MeasurableEquiv.apply_symm_apply]
    let k : Shell (n + 1) := Fin.snoc q x
    change (x, q) = (k (Fin.last n), fun i => k ((Fin.last n).succAbove i))
    simp only [k, Fin.succAbove_last, Fin.snoc_last, Fin.snoc_castSucc]
  rw [hclose]
  refine ⟨?_, ?_⟩
  · rw [BH.Body.momentum, norm_smul, Real.norm_of_nonneg (coareaLength_pos c).le, coareaEnergy_eq]
    apply mul_lt_mul_of_pos_left _ (coareaLength_pos c)
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simpa only [Fin.snoc_castSucc, Fin.snoc_last] using vacancyTimelike_split q x hqpos hx
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using hx0
    · simpa only [Fin.snoc_castSucc] using hq j

private def vacancyRadialRegion (c : Constants) {n : ℕ} (p : Space3) (u : VacancyDirection n) :
    Set ℝ :=
  {r | 0 < r ∧ ‖p‖ < vacancyMovingEnergy c p (vacancyRestClose u.val) r ∧
    ∀ i, vacancyMoved c p r (vacancyRestClose u.val) i ≠ 0}

private theorem vacancyRadialRegion_measurable (c : Constants) {n : ℕ} (p : Space3)
    (u : VacancyDirection n) : MeasurableSet (vacancyRadialRegion c p u) := by
  refine measurableSet_Ioi.inter ((measurableSet_lt measurable_const
    (vacancyMovingEnergy_continuous c p (vacancyRestClose u.val)).measurable).inter ?_)
  change MeasurableSet {r : ℝ | ∀ i, vacancyMoved c p r (vacancyRestClose u.val) i ≠ 0}
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => (measurableSet_eq_fun ?_ measurable_const).compl
  exact (continuous_const.add (continuous_id.smul continuous_const) :
    Continuous (fun r : ℝ => vacancyCentre c p n + r • vacancyRestClose u.val i)).measurable

private theorem vacancyRadial_image (c : Constants) {n : ℕ} (p : Space3) (u : VacancyDirection n) :
    vacancyMovingEnergy c p (vacancyRestClose u.val) '' vacancyRadialRegion c p u =
      {d | ‖p‖ < d ∧ ∀ i, vacancyMovingAtTotals c (d, p) u i ≠ 0} := by
  let y : Shell (n + 1) := vacancyRestClose u.val
  ext d
  change (∃ r : ℝ, (0 < r ∧ ‖p‖ < vacancyMovingEnergy c p y r ∧
      ∀ i, vacancyMoved c p r y i ≠ 0) ∧ vacancyMovingEnergy c p y r = d) ↔
    ‖p‖ < d ∧ ∀ i, vacancyMovingAtTotals c (d, p) u i ≠ 0
  constructor
  · rintro ⟨r, ⟨hr, ht, hk⟩, he⟩
    have hd : ‖p‖ < d := he ▸ ht
    have hR : vacancyMovingRadius c (d, p) u = r :=
      vacancyMovingRadius_eq (z := (d, p)) c hd u hr he
    refine ⟨hd, ?_⟩
    change ∀ i, vacancyMoved c p (vacancyMovingRadius c (d, p) u) y i ≠ 0
    rwa [hR]
  · rintro ⟨ht, hk⟩
    let r := vacancyMovingRadius c (d, p) u
    have hR := vacancyMovingRadius_spec (z := (d, p)) c ht u
    have hr : 0 < r := hR.1
    have he : vacancyMovingEnergy c p y r = d := hR.2
    exact ⟨r, ⟨hr, he.symm ▸ ht, hk⟩, he⟩

attribute [local irreducible] vacancyMovingRadius vacancyMovingDensity
set_option maxHeartbeats 160000 in
private theorem lintegral_vacancyRadialKernel {n : ℕ} (c : Constants) (p : Space3) (u : VacancyDirection n)
    (F : (ℝ × Space3) × Shell (n + 1) → ℝ≥0∞) :
    (∫⁻ r in vacancyRadialRegion c p u, ENNReal.ofReal (r ^ vacancyRadialPower n) *
      F ((vacancyMovingEnergy c p (vacancyRestClose u.val) r, p),
        vacancyMoved c p r (vacancyRestClose u.val))) =
      ∫⁻ d, vacancyMovingDensity c (d, p) u * F ((d, p), vacancyMovingAtTotals c (d, p) u) := by
  let y : Shell (n + 1) := vacancyRestClose u.val
  let H : ℝ → ℝ≥0∞ := fun d => vacancyMovingDensity c (d, p) u * F ((d, p), vacancyMovingAtTotals c (d, p) u)
  let T := vacancyMovingEnergy c p y '' vacancyRadialRegion c p u
  have hT : MeasurableSet T := by
    dsimp only [T, y]
    rw [vacancyRadial_image]
    refine measurableSet_Ioi.inter ?_
    change MeasurableSet {d : ℝ | ∀ i, vacancyMovingAtTotals c (d, p) u i ≠ 0}
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => (measurableSet_eq_fun ?_ measurable_const).compl
    exact (measurable_pi_apply i).comp
      ((vacancyMovingAtTotals_measurable c n).comp ((measurable_id.prodMk measurable_const).prodMk measurable_const))
  have hH : T.indicator H = H := by
    funext d
    by_cases hd : d ∈ T
    · exact indicator_of_mem hd H
    · rw [indicator_of_notMem hd]
      have hbad : ¬ (‖p‖ < d ∧ ∀ i, vacancyMovingAtTotals c (d, p) u i ≠ 0) := by
        dsimp only [T, y] at hd
        rwa [vacancyRadial_image] at hd
      simp [H, vacancyMovingDensity, hbad]
  change _ = ∫⁻ d, H d
  rw [← hH, lintegral_indicator hT]
  change _ = ∫⁻ d in vacancyMovingEnergy c p y '' vacancyRadialRegion c p u, H d
  rw [lintegral_vacancyMovingRadial c p y (vacancyRadialRegion_measurable c p u) (fun _ h => h) H]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (vacancyRadialRegion_measurable c p u)] with r hr
  obtain ⟨hrp, ht, hk⟩ := hr
  have hR : vacancyMovingRadius c (vacancyMovingEnergy c p y r, p) u = r :=
    vacancyMovingRadius_eq (z := (vacancyMovingEnergy c p y r, p)) c ht u hrp rfl
  have hK : vacancyMovingAtTotals c (vacancyMovingEnergy c p y r, p) u = vacancyMoved c p r y := by
    rw [vacancyMovingAtTotals, hR]
  have hD := (div_pos (sub_pos.mpr ht) hrp).trans_le
    (vacancyMovingEnergy_deriv_ge c p y hrp hk)
  change _ = ENNReal.ofReal (deriv (vacancyMovingEnergy c p y) r) *
    (vacancyMovingDensity c (vacancyMovingEnergy c p y r, p) u *
      F ((vacancyMovingEnergy c p y r, p), vacancyMovingAtTotals c (vacancyMovingEnergy c p y r, p) u))
  rw [vacancyMovingDensity, hR, hK, ite_eq_left (show ‖p‖ < vacancyMovingEnergy c p y r ∧
    ∀ i, vacancyMoved c p r y i ≠ 0 from ⟨ht, hk⟩)]
  rw [vacancyMovingSlope_eq_deriv c p y r hk, ← mul_assoc,
    ← ENNReal.ofReal_mul hD.le, ← mul_div_assoc, mul_div_cancel_left₀ _ hD.ne']


/-- The physical fibre, with both the radial density and the Cartesian
rescaling of the three momentum coordinates. -/
def vacancyMovingFibre (c : Constants) {n : ℕ} (z : ℝ × Space3) : Measure (Shell (n + 1)) :=
  ENNReal.ofReal ((c.length ^ 3)⁻¹) •
    Measure.map (vacancyMovingAtTotals c z)
      ((vacancyDirectionMeasure n).withDensity (vacancyMovingDensity c z))

private theorem vacancyMovingAtTotals_sections (c : Constants) {n : ℕ} (z : ℝ × Space3) :
    Measurable (vacancyMovingAtTotals c (n := n) z) :=
  (vacancyMovingAtTotals_measurable c n).comp
    (measurable_const.prodMk (measurable_id (α := VacancyDirection n)))

private theorem vacancyMovingDensity_sections (c : Constants) {n : ℕ} (z : ℝ × Space3) :
    Measurable (vacancyMovingDensity c (n := n) z) :=
  Measurable.of_uncurry_left (f := fun w (u : VacancyDirection n) =>
    vacancyMovingDensity c w u) (vacancyMovingDensity_measurable c n)


private theorem lintegral_vacancyMovingFibre {n : ℕ} (c : Constants) (z : ℝ × Space3)
    {f : Shell (n + 1) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ k, f k ∂vacancyMovingFibre c z) = ENNReal.ofReal ((c.length ^ 3)⁻¹) *
      ∫⁻ u, vacancyMovingDensity c z u * f (vacancyMovingAtTotals c z u) ∂vacancyDirectionMeasure n := by
  rw [vacancyMovingFibre, lintegral_smul_measure,
    lintegral_map hf (vacancyMovingAtTotals_sections c z)]
  have h : Measurable (fun u : VacancyDirection n => f (vacancyMovingAtTotals c z u)) :=
    hf.comp (vacancyMovingAtTotals_sections c z)
  rw [lintegral_withDensity_eq_lintegral_mul _ (vacancyMovingDensity_sections c z) h]
  rfl

theorem vacancyMovingFibre_measurable (c : Constants) (n : ℕ) :
    Measurable (vacancyMovingFibre c (n := n)) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have hI : Measurable (S.indicator (1 : Shell (n + 1) → ℝ≥0∞)) :=
    measurable_const.indicator hS
  simp_rw [← lintegral_indicator_one hS, lintegral_vacancyMovingFibre c _ hI]
  exact measurable_const.mul (((vacancyMovingDensity_measurable c n).mul
    (hI.comp (vacancyMovingAtTotals_measurable c n))).lintegral_prod_right)

theorem vacancyMovingFibre_liesOver (c : Constants) (n : ℕ) (z : ℝ × Space3) :
    ∀ᵐ k ∂vacancyMovingFibre c (n := n) z, vacancyTotals c k = z := by
  by_cases hz : ‖z.2‖ < z.1
  · refine Measure.ae_smul_measure ?_ _
    rw [ae_map_iff (vacancyMovingAtTotals_sections c z).aemeasurable
      (measurableSet_eq_fun (vacancyTotals_measurable c (n + 1)) measurable_const)]
    exact Filter.Eventually.of_forall (vacancyMovingAtTotals_eq c hz)
  · have hzero : vacancyMovingDensity c (n := n) z = 0 := by
      funext u
      simp [vacancyMovingDensity, hz]
    simp [vacancyMovingFibre, hzero]

private theorem vacancyPhysicalAtMomentum_radial (c : Constants) {n : ℕ}
    (p : Space3) (u : VacancyDirection n) (r : ℝ) :
    vacancyPhysicalAtMomentum c p (r • u.val) = vacancyMoved c p r (vacancyRestClose u.val) := by
  rw [vacancyPhysicalAtMomentum, vacancyRestClose_smul]
  funext i
  unfold vacancyMoved
  rw [one_smul, Pi.smul_apply]

set_option maxHeartbeats 240000 in
/-- Joint disintegration of the full labelled Cartesian measure by
physical energy and three-momentum. Null singular shells are omitted. -/
theorem lintegral_vacancyPhysicalGraph {n : ℕ} [NeZero n] (c : Constants)
    {F : (ℝ × Space3) × Shell (n + 1) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ k, F (vacancyTotals c k, k)) =
      ∫⁻ z, ∫⁻ k, F (z, k) ∂vacancyMovingFibre c z := by
  let A : Set (Shell (n + 1)) := {k | vacancyRegularTotals c k}
  let G : Space3 × Shell (n + 1) → ℝ≥0∞ :=
    fun pk => A.indicator (fun k => F ((BH.Body.energy c k, pk.1), k)) pk.2
  have hA : MeasurableSet A := vacancyRegularTotals_measurable c (n + 1)
  have hG : Measurable G := by
    have h := hF.comp ((((coareaEnergy_continuous c _).measurable.comp measurable_snd).prodMk
      measurable_fst).prodMk measurable_snd)
    exact h.indicator (measurable_snd hA)
  have hswap : Measurable (fun v : (ℝ × Space3) × VacancyDirection n =>
      vacancyMovingDensity c v.1 v.2 * F (v.1, vacancyMovingAtTotals c v.1 v.2)) :=
    (vacancyMovingDensity_measurable c n).mul
      (hF.comp (measurable_fst.prodMk (vacancyMovingAtTotals_measurable c n)))
  calc
    _ = ∫⁻ k, G (BH.Body.momentum c k, k) := by
      apply lintegral_congr_ae
      filter_upwards [ae_vacancyRegularTotals (n := n) c] with k hk
      exact (indicator_of_mem (show k ∈ A from hk)
        (fun j => F ((BH.Body.energy c j, BH.Body.momentum c k), j))).symm
    _ = ENNReal.ofReal ((c.length ^ 3)⁻¹) * ∫⁻ p : Space3, ∫⁻ q : Shell n,
        G (p, vacancyPhysicalAtMomentum c p q) := lintegral_vacancyCartesian c hG
    _ = ENNReal.ofReal ((c.length ^ 3)⁻¹) * ∫⁻ p : Space3, ∫⁻ d : ℝ, ∫⁻ u,
        vacancyMovingDensity c (d, p) u * F ((d, p), vacancyMovingAtTotals c (d, p) u)
          ∂vacancyDirectionMeasure n := by
      congr 1
      apply lintegral_congr
      intro p
      have hm : Measurable (fun q : Shell n => G (p, vacancyPhysicalAtMomentum c p q)) :=
        hG.comp (measurable_const.prodMk
          ((vacancyPhysicalAtMomentum_measurable c n).comp (measurable_const.prodMk measurable_id)))
      let H : VacancyDirection n → ℝ → ℝ≥0∞ := fun u d =>
        vacancyMovingDensity c (d, p) u * F ((d, p), vacancyMovingAtTotals c (d, p) u)
      have hpd : Measurable (Function.uncurry H) :=
        hswap.comp ((measurable_snd.prodMk measurable_const).prodMk measurable_fst)
      rw [lintegral_vacancyPolar hm]
      change _ = ∫⁻ d : ℝ, ∫⁻ u, H u d ∂vacancyDirectionMeasure n
      conv_rhs => rw [← lintegral_lintegral_swap (f := H)
        (μ := vacancyDirectionMeasure n) (ν := (volume : Measure ℝ)) hpd.aemeasurable]
      apply lintegral_congr
      intro u
      rw [← lintegral_vacancyRadialKernel c p u F]
      let S := vacancyRadialRegion c p u
      have hS : MeasurableSet S := vacancyRadialRegion_measurable c p u
      have hsub : S ⊆ Ioi (0 : ℝ) := fun _ hr => hr.1
      have hre : (volume.restrict (Ioi (0 : ℝ))).restrict S = volume.restrict S := by
        rw [Measure.restrict_restrict hS, Set.inter_eq_left.mpr hsub]
      rw [← hre, ← lintegral_indicator hS]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with r hr
      rw [vacancyPhysicalAtMomentum_radial]
      let y := vacancyRestClose u.val
      have hp : BH.Body.momentum c (vacancyMoved c p r y) = p :=
        vacancyMoved_momentum c p r (vacancyRestClose_sum u.val)
      by_cases hs : r ∈ S
      · have hk : vacancyMoved c p r y ∈ A := by
          change ‖BH.Body.momentum c (vacancyMoved c p r y)‖ < vacancyMovingEnergy c p y r ∧ _
          rw [hp]
          exact hs.2
        rw [indicator_of_mem hs, show G (p, vacancyMoved c p r y) =
          F ((vacancyMovingEnergy c p y r, p), vacancyMoved c p r y) from indicator_of_mem hk _]
      · have hk : vacancyMoved c p r y ∉ A := by
          intro h
          change ‖BH.Body.momentum c (vacancyMoved c p r y)‖ < vacancyMovingEnergy c p y r ∧ _ at h
          rw [hp] at h
          exact hs ⟨hr, h⟩
        rw [indicator_of_notMem hs, show G (p, vacancyMoved c p r y) = 0 from indicator_of_notMem hk _, mul_zero]
    _ = _ := by
      have hEq (z : ℝ × Space3) :
          (∫⁻ k, F (z, k) ∂vacancyMovingFibre c z) = ENNReal.ofReal ((c.length ^ 3)⁻¹) *
            ∫⁻ u, vacancyMovingDensity c z u * F (z, vacancyMovingAtTotals c z u)
              ∂vacancyDirectionMeasure n :=
        lintegral_vacancyMovingFibre c z (hF.comp (measurable_const.prodMk measurable_id))
      simp_rw [hEq]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply congrArg (ENNReal.ofReal ((c.length ^ 3)⁻¹) * ·)
      let J : ℝ × Space3 → ℝ≥0∞ := fun z => ∫⁻ u,
        vacancyMovingDensity c z u * F (z, vacancyMovingAtTotals c z u) ∂vacancyDirectionMeasure n
      change (∫⁻ p : Space3, ∫⁻ d : ℝ, J (d, p)) =
        ∫⁻ z, J z ∂(volume : Measure ℝ).prod (volume : Measure Space3)
      exact (lintegral_prod_symm' J hswap.lintegral_prod_right').symm

/-- Physical disintegration for each sector with at least two legs. -/
def vacancyPhysicalDisintegration (c : Constants) (n : ℕ) [NeZero n] :
    VacancyPhysicalDisintegration c (n + 1) where
  atTotals := vacancyMovingFibre c
  measurable := vacancyMovingFibre_measurable c n
  liesOver := vacancyMovingFibre_liesOver c n
  graph := fun _ hF => lintegral_vacancyPhysicalGraph c hF

theorem vacancyMovingFibre_univ_lt_top (c : Constants) {n : ℕ} (z : ℝ × Space3) :
    vacancyMovingFibre c (n := n) z univ < ⊤ := by
  by_cases hz : ‖z.2‖ < z.1
  · let b := (z.1 + ‖z.2‖) / c.length
    let a := z.1 - ‖z.2‖
    have ha : 0 < a := sub_pos.mpr hz
    have hB (u : VacancyDirection n) : vacancyMovingDensity c z u ≤
        ENNReal.ofReal (b ^ (vacancyRadialPower n + 1) / a) := by
      unfold vacancyMovingDensity
      split
      next hu =>
        obtain ⟨hr, he⟩ := vacancyMovingRadius_spec c hz u
        let r := vacancyMovingRadius c z u
        let y := vacancyRestClose u.val
        have hx : r * vacancyRestRate c u ≤ z.1 + ‖z.2‖ := by
          have hb := (abs_le.mp (vacancyMovingEnergy_bounds c z.2 y hr.le)).1
          rw [he] at hb
          change -‖z.2‖ ≤ z.1 - r * vacancyRestRate c u at hb
          linarith only [hb]
        have hrb : r ≤ b := (le_div_iff₀ (coareaLength_pos c)).2
          ((mul_le_mul_of_nonneg_left (vacancyRestRate_lower c u) hr.le).trans hx)
        have hD := vacancyMovingEnergy_deriv_ge c z.2 y hr hu.2
        rw [he] at hD
        change a / r ≤ deriv (vacancyMovingEnergy c z.2 y) r at hD
        apply ENNReal.ofReal_le_ofReal
        change r ^ vacancyRadialPower n / vacancyMovingSlope c y (vacancyMoved c z.2 r y) ≤ _
        rw [vacancyMovingSlope_eq_deriv c z.2 y r hu.2]
        calc
          _ ≤ r ^ vacancyRadialPower n / (a / r) :=
            div_le_div_of_nonneg_left (pow_nonneg hr.le _) (div_pos ha hr) hD
          _ = r ^ (vacancyRadialPower n + 1) / a := by rw [div_div_eq_mul_div, pow_succ]
          _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ hr.le hrb _) ha.le
      next => exact zero_le
    rw [vacancyMovingFibre, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply (vacancyMovingAtTotals_sections c z) MeasurableSet.univ,
      preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hb := lintegral_mono (μ := vacancyDirectionMeasure n) hB
    rw [lintegral_const] at hb
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (vacancyDirectionMeasure n) univ)))
  · have hzero : vacancyMovingDensity c (n := n) z = 0 := by
      funext u
      simp [vacancyMovingDensity, hz]
    simp [vacancyMovingFibre, hzero]

private theorem vacancyDirection_shape (c : Constants) {n : ℕ} (z : ℝ × Space3)
    (hz : ‖z.2‖ < z.1) (u : VacancyDirection n) :
    ∃ y ∈ normalizedShapeSpace (n + 1), ∃ s t : ℝ, 0 < s ∧ 0 < t ∧
      vacancyRestAtEnergy c z.1 u = vacancyMoved c 0 s y ∧
      vacancyMovingAtTotals c z u = vacancyMoved c z.2 t y := by
  let Y := vacancyRestClose u.val
  let l := ∑ i, ‖Y i‖
  have hl : 0 < l := by
    have h := vacancyRestRate_pos c u
    change 0 < BH.Body.energy c Y at h
    rw [coareaEnergy_eq] at h
    exact pos_of_mul_pos_right h (coareaLength_pos c).le
  let y : Shell (n + 1) := l⁻¹ • Y
  have hy : y ∈ normalizedShapeSpace (n + 1) := by
    constructor
    · change (∑ i, l⁻¹ • Y i) = 0
      rw [← Finset.smul_sum, vacancyRestClose_sum, smul_zero]
    · change (∑ i, ‖l⁻¹ • Y i‖) = 1
      simp only [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hl.le), ← Finset.mul_sum]
      exact inv_mul_cancel₀ hl.ne'
  let s := (z.1 / vacancyRestRate c u) * l
  let t := vacancyMovingRadius c z u * l
  have hs : 0 < s := mul_pos (div_pos ((norm_nonneg _).trans_lt hz) (vacancyRestRate_pos c u)) hl
  have ht : 0 < t := mul_pos (vacancyMovingRadius_spec c hz u).1 hl
  have hscale (r : ℝ) : (r * l) • y = r • Y := by
    dsimp only [y]
    rw [smul_smul, mul_inv_cancel_right₀ hl.ne']
  refine ⟨y, hy, s, t, hs, ht, ?_, ?_⟩
  · rw [vacancyRestAtEnergy, vacancyRestClose_smul]
    funext i
    change ((z.1 / vacancyRestRate c u) • Y) i =
      vacancyCentre c 0 n + (s • y) i
    dsimp only [s]
    rw [hscale, vacancyCentre, smul_zero, zero_add]
  · funext i
    change vacancyCentre c z.2 n + (vacancyMovingRadius c z u • Y) i =
      vacancyCentre c z.2 n + (t • y) i
    dsimp only [t]
    rw [hscale]

/-- A nonempty regular shape patch has positive conditional volume at
every fixed total in the small-momentum cone. -/
theorem vacancyMovingFibre_shape_pos (c : Constants) {n : ℕ} {z : ℝ × Space3}
    (hz : ‖z.2‖ < z.1 / 10) {S : Set (Shell (n + 1))}
    (hS : ∃ U, IsOpen U ∧ S = normalizedShapeSpace (n + 1) ∩ U)
    (hne : S.Nonempty) (hr : ∀ y ∈ S, VacancyRegular y) :
    0 < vacancyMovingFibre c z (shape ⁻¹' S) := by
  have hd : 0 < z.1 := by linarith only [hz, norm_nonneg z.2]
  have ht : ‖z.2‖ < z.1 := by linarith only [hz, hd]
  have hSm : MeasurableSet (shape ⁻¹' S) := by
    obtain ⟨U, hU, rfl⟩ := hS
    exact (vacancyShape_measurable _)
      ((normalizedShapeSpace_closed _).measurableSet.inter hU.measurableSet)
  let U := vacancyRestAtEnergy c z.1 ⁻¹' (shape ⁻¹' S)
  have hU : MeasurableSet U := (vacancyRestAtEnergy_measurable c n z.1) hSm
  have hmass := vacancyRestFibre_shape_pos c hd hS hne hr
  rw [vacancyRestFibre, Measure.map_apply (vacancyRestAtEnergy_measurable c n z.1) hSm,
    withDensity_apply _ hU, setLIntegral_pos_iff (vacancyRestDensity_single_measurable c n z.1)] at hmass
  have hgood (u : VacancyDirection n) : (shape (vacancyMovingAtTotals c z u) ∈ S ↔ u ∈ U) ∧
      (u ∈ U → 0 < vacancyMovingDensity c z u) := by
    obtain ⟨y, hy, s, t, hs, htr, hrest, hmove⟩ := vacancyDirection_shape c z ht u
    have hyrest : shape (vacancyRestAtEnergy c z.1 u) = y := by
      rw [hrest, vacancyMoved_shape c 0 hs hy]
    have hymove : shape (vacancyMovingAtTotals c z u) = y := by
      rw [hmove, vacancyMoved_shape c z.2 htr hy]
    constructor
    · change shape (vacancyMovingAtTotals c z u) ∈ S ↔ shape (vacancyRestAtEnergy c z.1 u) ∈ S
      rw [hyrest, hymove]
    · intro hu
      have hyS : y ∈ S := by
        change shape (vacancyRestAtEnergy c z.1 u) ∈ S at hu
        rwa [hyrest] at hu
      have he : vacancyMovingEnergy c z.2 y t = z.1 := by
        change BH.Body.energy c (vacancyMoved c z.2 t y) = _
        rw [← hmove]
        exact congrArg Prod.fst (vacancyMovingAtTotals_eq c ht u)
      have hn (i : Fin (n + 1)) : vacancyMovingAtTotals c z u i ≠ 0 := by
        rw [hmove]
        apply vacancyMoved_leg_ne_zero c z.2 htr hy (hr y hyS) _ i
        rwa [he]
      rw [vacancyMovingDensity, ite_eq_left ⟨ht, hn⟩, ENNReal.ofReal_pos]
      obtain ⟨hR, hE⟩ := vacancyMovingRadius_spec c ht u
      rw [vacancyMovingAtTotals, vacancyMovingSlope_eq_deriv c z.2 _ _ hn]
      apply div_pos (pow_pos hR _)
      apply lt_of_lt_of_le (div_pos (sub_pos.mpr ht) hR)
      have hD := vacancyMovingEnergy_deriv_ge c z.2 (vacancyRestClose u.val) hR hn
      rwa [hE] at hD
  have hm : vacancyMovingAtTotals c z ⁻¹' (shape ⁻¹' S) = U := Set.ext fun u => (hgood u).1
  rw [vacancyMovingFibre, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (vacancyMovingAtTotals_sections c z) hSm, hm,
    withDensity_apply _ hU]
  refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos (coareaLength_pos c) _))).ne' ?_
  apply ne_of_gt
  rw [setLIntegral_pos_iff (vacancyMovingDensity_sections (n := n) c z)]
  apply hmass.trans_le (measure_mono ?_)
  intro u hu
  exact ⟨(hgood u).2 hu.2 |>.ne', hu.2⟩

theorem vacancyShape_perm {n : ℕ} (k : Shell n) (π : Equiv.Perm (Fin n)) :
    shape (k ∘ π) = shape k ∘ π := by
  have hc : centred (k ∘ π) = centred k ∘ π := by
    funext i
    unfold centred
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp π k]
  have hs : (∑ i, ‖centred (k ∘ π) i‖) = ∑ i, ‖centred k i‖ := by
    rw [hc]
    exact Equiv.sum_comp π (fun i => ‖centred k i‖)
  unfold shape
  rw [hs, hc]
  rfl

/-- Normalization of a physical two-sided vacancy without an assumed
disintegration or assumed conditional patch masses. This computes the norm
in the canonical Lebesgue Fock convention for every admitted coefficient. -/
theorem vacancyPhysicalFockCopy {c : Constants} (x : Realized c) {n : ℕ} [NeZero n]
    {S T : Set (Shell (n + 1))}
    (hS : ∃ U, IsOpen U ∧ S = normalizedShapeSpace (n + 1) ∩ U)
    (hT : ∃ U, IsOpen U ∧ T = normalizedShapeSpace (n + 1) ∩ U)
    (hSn : S.Nonempty) (hTn : T.Nonempty)
    (hSr : ∀ y ∈ S, VacancyRegular y) (hTr : ∀ y ∈ T, VacancyRegular y)
    (hSp : ∀ (π : Equiv.Perm (Fin (n + 1))) y, y ∘ π ∈ S ↔ y ∈ S)
    (hTp : ∀ (π : Equiv.Perm (Fin (n + 1))) y, y ∘ π ∈ T ↔ y ∈ T)
    {Z : Set (ℝ × Space3)} (hZcone : ∀ z ∈ Z, ‖z.2‖ < z.1 / 10)
    {f : ℝ × Space3 → ℂ} (hf : Measurable f) (hZ : ∀ z ∉ Z, f z = 0)
    (hunit : (∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2)) = 1) :
    ∃ v : x.H.E, ‖v‖ = 1 ∧
      x.F.wave (n + 1) v =ᵐ[volume] vacancyScalarSector
        (vacancyCopyWave (vacancyPhysicalDisintegration c n) (shape ⁻¹' S) (shape ⁻¹' T) f) ∧
      ∀ m, m ≠ n + 1 → x.F.wave m v =ᵐ[volume] 0 := by
  have hMeas {Q : Set (Shell (n + 1))}
      (hQ : ∃ U, IsOpen U ∧ Q = normalizedShapeSpace (n + 1) ∩ U) :
      MeasurableSet (shape ⁻¹' Q) := by
    obtain ⟨U, hU, rfl⟩ := hQ
    exact (vacancyShape_measurable _)
      ((normalizedShapeSpace_closed _).measurableSet.inter hU.measurableSet)
  refine vacancyFockCopy x (vacancyPhysicalDisintegration c n) (hMeas hS) (hMeas hT)
    (fun π k => by
      change shape (k ∘ π) ∈ S ↔ shape k ∈ S
      rw [vacancyShape_perm]
      exact hSp π (shape k))
    (fun π k => by
      change shape (k ∘ π) ∈ T ↔ shape k ∈ T
      rw [vacancyShape_perm]
      exact hTp π (shape k)) ?_ hf hZ hunit
  intro z hz
  change 0 < vacancyMovingFibre c z (shape ⁻¹' S) ∧
    vacancyMovingFibre c z (shape ⁻¹' S) < ⊤ ∧ 0 < vacancyMovingFibre c z (shape ⁻¹' T) ∧
    vacancyMovingFibre c z (shape ⁻¹' T) < ⊤
  have hfin := vacancyMovingFibre_univ_lt_top (n := n) c z
  exact ⟨vacancyMovingFibre_shape_pos c (hZcone z hz) hS hSn hSr,
    (measure_mono (subset_univ _)).trans_lt hfin,
    vacancyMovingFibre_shape_pos c (hZcone z hz) hT hTn hTr,
    (measure_mono (subset_univ _)).trans_lt hfin⟩

/-! The disintegration computes the normalization of vacancy copies.
The installation also needs the coordinate identification of the source
spectral subspaces by complete rotation types and the two graph estimates
through the occupied dynamics. -/

end QG.Scalar.Binding
