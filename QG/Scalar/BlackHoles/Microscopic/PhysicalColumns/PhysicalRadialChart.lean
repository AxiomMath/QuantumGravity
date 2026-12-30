import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.WaveSupport
import QG.Scalar.Scattering.LateTime.Waves.PairPolarMeasure

/-! The physical polar chart on one-particle coefficients. Angular
variables use the original solid-angle measure and the radial
Jacobian is absorbed in the coefficient. -/

noncomputable section

open MeasureTheory Filter Set QG.ScalarModel
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Microscopic

open private memLp_two_iff eLpNorm_two_pow from QG.Scalar.Scattering.Radial.RadialProduct

abbrev RadialMeasure := solid.prod (volume : Measure ℝ)
abbrev RadialCoefficients := Lp ℂ 2 RadialMeasure
abbrev CartesianCoefficients := Lp ℂ 2 (volume : Measure Space3)

private abbrev NonzeroMomentum := ↥(({(0 : Space3)} : Set Space3)ᶜ)
private abbrev directionChart := homeomorphUnitSphereProd Space3

/-- Pull a Cartesian coefficient to a solid-angle fibre, including the
square root of the radial Jacobian and zero extension to the real line. -/
def radialCoefficient (f : Space3 → ℂ) (p : Angle × ℝ) : ℂ :=
  if 0 < p.2 then (p.2 : ℂ) * f (p.2 • p.1.val) else 0

theorem radialCoefficient_measurable {f : Space3 → ℂ} (hf : Measurable f) :
    Measurable (radialCoefficient f) :=
  ((Complex.continuous_ofReal.measurable.comp measurable_snd).mul
    (hf.comp (measurable_snd.smul measurable_fst.subtype_val))).ite
      (measurableSet_lt measurable_const measurable_snd) measurable_const

theorem radialCoefficient_lintegral {f : Space3 → ℂ} (hf : Measurable f) :
    (∫⁻ p, ‖radialCoefficient f p‖ₑ ^ (2 : ℕ) ∂(RadialMeasure)) =
      ∫⁻ k, ‖f k‖ₑ ^ (2 : ℕ) ∂volume := by
  have hm := radialCoefficient_measurable hf
  rw [QG.Scalar.Scattering.lintegral_momentum_polar (hf.enorm.pow_const 2),
    lintegral_prod _ (hm.enorm.pow_const 2).aemeasurable]
  apply lintegral_congr
  intro n
  rw [← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro r
  by_cases hr : r ∈ Ioi (0 : ℝ)
  · have hr' : 0 < r := hr
    rw [indicator_of_mem hr]
    change ‖(if 0 < r then (r : ℂ) * f (r • n.val) else 0)‖ₑ ^ (2 : ℕ) = _
    rw [ite_eq_left hr', enorm_mul, mul_pow, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg hr'.le, ENNReal.ofReal_pow hr'.le]
  · rw [indicator_of_notMem hr]
    simp [radialCoefficient, show ¬0 < r from hr]

theorem radialCoefficient_memLp_iff {f : Space3 → ℂ} (hf : Measurable f) :
    MemLp (radialCoefficient f) 2 RadialMeasure ↔ MemLp f 2 volume := by
  rw [memLp_two_iff (radialCoefficient_measurable hf).aestronglyMeasurable,
    memLp_two_iff hf.aestronglyMeasurable, radialCoefficient_lintegral hf]

/-- Push a positive radial coefficient back to Cartesian momentum.
The value at the origin has no effect on the Lebesgue class. -/
def cartesianCoefficient (g : Angle × ℝ → ℂ) : Space3 → ℂ :=
  Function.extend (Subtype.val : NonzeroMomentum → Space3)
    (fun k => g ((directionChart k).1, (directionChart k).2.val) / (‖k.val‖ : ℂ)) 0

theorem cartesianCoefficient_measurable {g : Angle × ℝ → ℂ} (hg : Measurable g) :
    Measurable (cartesianCoefficient g) :=
  (MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : Space3)).compl).measurable_extend
    ((hg.comp ((measurable_fst.comp directionChart.measurable).prodMk
      ((measurable_snd.comp directionChart.measurable).subtype_val))).div
      (Complex.continuous_ofReal.measurable.comp measurable_subtype_coe.norm))
    measurable_const

theorem radial_cartesianCoefficient (g : Angle × ℝ → ℂ) (p : Angle × ℝ) :
    radialCoefficient (cartesianCoefficient g) p = (Prod.snd ⁻¹' Ioi (0 : ℝ)).indicator g p := by
  by_cases hp : 0 < p.2
  · rw [indicator_of_mem (show p ∈ Prod.snd ⁻¹' Ioi (0 : ℝ) from hp), radialCoefficient, ite_eq_left hp]
    let a : Angle × Ioi (0 : ℝ) := (p.1, ⟨p.2, hp⟩)
    let k := directionChart.symm a
    have hk : k.val = p.2 • p.1.val := homeomorphUnitSphereProd_symm_apply_coe Space3 a
    rw [← hk, cartesianCoefficient, Subtype.val_injective.extend_apply,
      directionChart.apply_symm_apply]
    have hn : ‖k.val‖ = p.2 := by
      rw [hk, norm_smul, Real.norm_of_nonneg hp.le, mem_sphere_zero_iff_norm.mp p.1.property, mul_one]
    rw [hn]
    change (p.2 : ℂ) * (g p / (p.2 : ℂ)) = g p
    rw [← mul_div_assoc, mul_comm (p.2 : ℂ), mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]
  · rw [indicator_of_notMem (show p ∉ Prod.snd ⁻¹' Ioi (0 : ℝ) from hp),
      radialCoefficient, ite_eq_right hp]

theorem cartesianCoefficient_memLp {g : Angle × ℝ → ℂ}
    (hg : Measurable g) (hLp : MemLp g 2 RadialMeasure) :
    MemLp (cartesianCoefficient g) 2 volume := by
  apply (radialCoefficient_memLp_iff (cartesianCoefficient_measurable hg)).mp
  have hS : MeasurableSet (Prod.snd ⁻¹' Ioi (0 : ℝ) : Set (Angle × ℝ)) :=
    measurable_snd measurableSet_Ioi
  exact (hLp.indicator hS.nullMeasurableSet).ae_eq (Eventually.of_forall
    fun p => (radial_cartesianCoefficient g p).symm)


private theorem radialCoefficient_add (f g : Space3 → ℂ) (p : Angle × ℝ) :
    radialCoefficient (f + g) p = radialCoefficient f p + radialCoefficient g p := by
  by_cases h : 0 < p.2 <;> simp [radialCoefficient, h, mul_add]

private theorem radialCoefficient_smul (a : ℂ) (f : Space3 → ℂ) (p : Angle × ℝ) :
    radialCoefficient (a • f) p = a • radialCoefficient f p := by
  by_cases h : 0 < p.2 <;> simp [radialCoefficient, h, mul_left_comm, smul_eq_mul]

private theorem radialCoefficient_ae {f g : Space3 → ℂ} (hf : Measurable f) (hg : Measurable g)
    (he : f =ᵐ[volume] g) : radialCoefficient f =ᵐ[RadialMeasure] radialCoefficient g := by
  have hm := radialCoefficient_measurable (hf.sub hg)
  have hz : (∫⁻ p, (‖radialCoefficient (f - g) p‖ₑ ^ (2 : ℕ)) ∂(RadialMeasure)) = 0 := by
    rw [radialCoefficient_lintegral (hf.sub hg)]
    calc
      _ = ∫⁻ _ : Space3, (0 : ℝ≥0∞) ∂volume := by
        apply lintegral_congr_ae
        filter_upwards [he] with k hk
        simp [Pi.sub_apply, hk]
      _ = 0 := lintegral_zero
  filter_upwards [(lintegral_eq_zero_iff (hm.enorm.pow_const 2)).mp hz] with p hp
  have h₀ : radialCoefficient (f - g) p = 0 := by simpa using hp
  by_cases h : 0 < p.2
  · simpa only [radialCoefficient, h, ite_eq_left, Pi.sub_apply, mul_sub, sub_eq_zero] using h₀
  · simp [radialCoefficient, h]

private def radialLp (f : CartesianCoefficients) : RadialCoefficients :=
  ((radialCoefficient_memLp_iff (Lp.stronglyMeasurable f).measurable).mpr (Lp.memLp f)).toLp _

private theorem radialLp_ae (f : CartesianCoefficients) :
    radialLp f =ᵐ[RadialMeasure] radialCoefficient f :=
  MemLp.coeFn_toLp _

/-- Isometric transport to the actual angular and positive-frequency
half-density coefficients in the unweighted product measure. -/
def radialChart : CartesianCoefficients →ₗᵢ[ℂ] RadialCoefficients where
  toFun := radialLp
  map_add' f g := by
    apply Lp.ext
    filter_upwards [radialLp_ae (f + g), radialLp_ae f, radialLp_ae g,
      radialCoefficient_ae (Lp.stronglyMeasurable (f + g)).measurable
        ((Lp.stronglyMeasurable f).measurable.add (Lp.stronglyMeasurable g).measurable) (Lp.coeFn_add f g),
      Lp.coeFn_add (radialLp f) (radialLp g)] with p hfg hf hg h he
    rw [hfg, he, Pi.add_apply, hf, hg, h, radialCoefficient_add]
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [radialLp_ae (a • f), radialLp_ae f,
      radialCoefficient_ae (Lp.stronglyMeasurable (a • f)).measurable
        (measurable_const.smul (Lp.stronglyMeasurable f).measurable) (Lp.coeFn_smul a f),
      Lp.coeFn_smul a (radialLp f)] with p ha hf h he
    change radialLp (a • f) p = (a • radialLp f) p
    rw [ha, he, Pi.smul_apply, hf, h]
    exact radialCoefficient_smul a f p
  norm_map' f := by
    change ‖radialLp f‖ = ‖f‖
    have h := radialCoefficient_lintegral (Lp.stronglyMeasurable f).measurable
    rw [← eLpNorm_two_pow (radialCoefficient_measurable (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable,
      ← eLpNorm_two_pow (Lp.aestronglyMeasurable f), ← Lp.enorm_toLp
        ((radialCoefficient_memLp_iff (Lp.stronglyMeasurable f).measurable).mpr (Lp.memLp f)),
      ← Lp.enorm_def] at h
    have hs := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_pow, ENNReal.toReal_pow, ← ofReal_norm, ← ofReal_norm,
      ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal (norm_nonneg _)] at hs
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

theorem radialChart_ae (f : CartesianCoefficients) :
    radialChart f =ᵐ[RadialMeasure] radialCoefficient f :=
  radialLp_ae f

theorem radialChart_range_iff (g : RadialCoefficients) :
    g ∈ range radialChart ↔ ∀ᵐ p ∂(RadialMeasure), p.2 ≤ 0 → g p = 0 := by
  constructor
  · rintro ⟨f, rfl⟩
    filter_upwards [radialChart_ae f] with p hp hn
    simp [hp, radialCoefficient, not_lt_of_ge hn]
  · intro hg
    let f := cartesianCoefficient g
    have hm := cartesianCoefficient_measurable (Lp.stronglyMeasurable g).measurable
    have hf := cartesianCoefficient_memLp (Lp.stronglyMeasurable g).measurable (Lp.memLp g)
    refine ⟨hf.toLp f, ?_⟩
    apply Lp.ext
    refine (radialChart_ae _).trans ((radialCoefficient_ae
      (Lp.stronglyMeasurable (hf.toLp f)).measurable hm hf.coeFn_toLp).trans ?_)
    filter_upwards [hg] with p hp
    rw [radial_cartesianCoefficient]
    by_cases h : 0 < p.2
    · exact indicator_of_mem (show p ∈ Prod.snd ⁻¹' Ioi (0 : ℝ) from h) _
    · rw [indicator_of_notMem (show p ∉ Prod.snd ⁻¹' Ioi (0 : ℝ) from h), hp (le_of_not_gt h)]


/-- Null sets on Cartesian momentum correspond exactly to null sets
on the positive-radius part of the polar chart. -/
theorem ae_momentum_radial_iff {P : Space3 → Prop} (hP : MeasurableSet {k | P k}) :
    (∀ᵐ k ∂(volume : Measure Space3), P k) ↔
      ∀ᵐ p ∂(RadialMeasure), 0 < p.2 → P (p.2 • p.1.val) := by
  classical
  let f : Space3 → ℂ := {k | P k}ᶜ.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hP.compl
  have hp (k : Space3) : f k = 0 ↔ P k := by
    by_cases h : P k <;> simp [f, h]
  have hr (p : Angle × ℝ) : radialCoefficient f p = 0 ↔
      (0 < p.2 → P (p.2 • p.1.val)) := by
    by_cases h : 0 < p.2
    · simp [radialCoefficient, h, h.ne', hp]
    · simp [radialCoefficient, h]
  have hG := radialCoefficient_measurable hf
  have hC : (∀ᵐ k ∂(volume : Measure Space3), f k = 0) ↔
      (∫⁻ k, (‖f k‖ₑ ^ (2 : ℕ)) ∂volume) = 0 := by
    rw [lintegral_eq_zero_iff (hf.enorm.pow_const 2)]
    refine Filter.eventually_congr (Eventually.of_forall fun k => ?_)
    change f k = 0 ↔ ‖f k‖ₑ ^ (2 : ℕ) = 0
    simp
  have hR : (∀ᵐ p ∂(RadialMeasure), radialCoefficient f p = 0) ↔
      (∫⁻ p, (‖radialCoefficient f p‖ₑ ^ (2 : ℕ)) ∂(RadialMeasure)) = 0 := by
    rw [lintegral_eq_zero_iff (hG.enorm.pow_const 2)]
    refine Filter.eventually_congr (Eventually.of_forall fun p => ?_)
    change radialCoefficient f p = 0 ↔ ‖radialCoefficient f p‖ₑ ^ (2 : ℕ) = 0
    simp
  have he₁ := Filter.eventually_congr (Eventually.of_forall hp : ∀ᵐ k ∂volume, _)
  have he₂ := Filter.eventually_congr (Eventually.of_forall hr : ∀ᵐ p ∂(RadialMeasure), _)
  rw [← he₁, ← he₂, hC, hR, radialCoefficient_lintegral hf]

theorem cartesian_radialCoefficient {f : Space3 → ℂ} :
    cartesianCoefficient (radialCoefficient f) =ᵐ[volume] f := by
  have h : ∀ᵐ k ∂(volume : Measure Space3), k ∉ ({0} : Set Space3) :=
    ae_iff.mpr (by simp)
  filter_upwards [h] with k hk
  let v : NonzeroMomentum := ⟨k, hk⟩
  let a := directionChart v
  have hn : v.val = a.2.val • a.1.val := by
    rw [← homeomorphUnitSphereProd_symm_apply_coe Space3 a, directionChart.symm_apply_apply]
  have hr : a.2.val = ‖k‖ := homeomorphUnitSphereProd_apply_snd_coe _ _
  change cartesianCoefficient (radialCoefficient f) v.val = f v.val
  rw [cartesianCoefficient, Subtype.val_injective.extend_apply]
  change radialCoefficient f (a.1, a.2.val) / (‖k‖ : ℂ) = f v.val
  have ha : 0 < a.2.val := a.2.property
  simp only [radialCoefficient, ha, ite_true]
  rw [← hn, hr, mul_comm, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt (hr ▸ ha)))]

end QG.Scalar.Microscopic
