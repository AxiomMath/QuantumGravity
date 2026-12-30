import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFractionalPlancherel

/-! The real chiral covariance in the physical positive-frequency carrier. -/

noncomputable section

open Function MeasureTheory Set QG.ScalarModel QG.Scalar.Evaporation
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Laboratory

/-- The positive-frequency chiral image with the same half-density as
the physical radial screen. -/
def areaEnclosureChiral (c : Constants) (a b : ℝ) {H : Hilbert}
    (q : ℝ → H.E) (p : ℝ) : H.E :=
  Real.sqrt (2*p/c.hbar) • areaEnclosureCompactFourier a b q p

/-- The positive-frequency chiral image of any real compact profile has
exactly the manuscript's covariance. The real structure is a conjugate
linear isometry and need only fix the given profile. Both integrals are
over Lebesgue measure and the equality also holds at infinite energy. -/
theorem areaEnclosureChiral_norm {H : Hilbert} (c : Constants) {a b : ℝ} {q : ℝ → H.E}
    (J : H.E →ₗᵢ[ℝ] H.E) (hJ : ∀ z : ℂ, ∀ y, J (z • y) = (star z) • J y)
    (hReal : ∀ x, J (q x) = q x) (hq : StronglyMeasurable q) (hi : Integrable q)
    (h₂ : MemLp q 2 volume) (hSupp : support q ⊆ Icc a b) :
    (∫⁻ p in Ioi (0 : ℝ), ENNReal.ofReal (‖areaEnclosureChiral c a b q p‖^2)) =
      ENNReal.ofReal ((2*Real.pi*c.hbar)⁻¹) * areaEnclosureFractionalEnergy q := by
  let F (p : ℝ) := areaEnclosureCompactFourier a b q p
  let m (p : ℝ) := ENNReal.ofReal (2*Real.pi * |p| *‖F p‖^2)
  have hF : Continuous F := by
    have hDiff := areaEnclosureCompactFourier_differentiable (a := a) (b := b) (q := q) hi.integrableOn
    exact hDiff.continuous.comp Complex.continuous_ofReal
  have hm : Measurable m := Measurable.ennreal_ofReal (by fun_prop)
  have hEven (p : ℝ) : m (-p) = m p := by
    have he := areaEnclosureCompactFourier_reflect (a := a) (b := b) q J hJ p
    rw [show (fun y => J (q y)) = q from funext hReal] at he
    change F p = J (F (-p)) at he
    have hn : ‖F p‖ = ‖F (-p)‖ := by rw [he, LinearIsometry.norm_map]
    simp only [m, abs_neg, hn]
  have hNeg : (∫⁻ p in Iio (0 : ℝ), m p) = ∫⁻ p in Ioi (0 : ℝ), m p := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage
      (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))) hm
    have he : (fun p : ℝ => -p) ⁻¹' Ioi (0 : ℝ) = Iio 0 := by
      ext p
      simp
    rw [he] at h
    simpa only [hEven] using h
  have hSplit : (∫⁻ p, m p) = (∫⁻ p in Ioi (0 : ℝ), m p) + ∫⁻ p in Iio (0 : ℝ), m p := by
    rw [← lintegral_add_compl m measurableSet_Ioi, compl_Ioi, ← Iio_union_right]
    rw [lintegral_union (measurableSet_singleton 0) (by simp [Set.disjoint_singleton_right]),
      lintegral_singleton, measure_singleton, mul_zero, add_zero]
  let d : ℝ := (Real.pi*c.hbar)⁻¹
  have hc : 0 < c.hbar := c.quantum
  have hd : 0 ≤ d := by dsimp [d]; positivity
  calc
    _ = ∫⁻ p in Ioi (0 : ℝ), ENNReal.ofReal d * m p := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun p hp => ?_
      have hp₀ : 0 < p := hp
      rw [← ENNReal.ofReal_mul hd]
      congr 1
      rw [areaEnclosureChiral, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2*p/c.hbar)]
      rw [abs_of_pos hp₀]
      dsimp [d, F]
      field_simp [Real.pi_ne_zero, c.quantum.ne']
    _ = ENNReal.ofReal d * ∫⁻ p in Ioi (0 : ℝ), m p := lintegral_const_mul _ hm
    _ = _ := by
      rw [areaEnclosureCompactFourier_fractional hq hi h₂ hSupp]
      change _ = ENNReal.ofReal ((2*Real.pi*c.hbar)⁻¹) * ∫⁻ p, m p
      rw [hSplit, hNeg, ← two_mul, ← mul_assoc, ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2*Real.pi*c.hbar)⁻¹)]
      congr 2
      dsimp [d]
      field_simp [Real.pi_ne_zero, c.quantum.ne']

/-- A finite fractional energy gives an actual vector in the radial
Hilbert space and computes its squared norm using the same real form. -/
theorem areaEnclosureChiral_memLp {H : Hilbert} (c : Constants) {a b : ℝ} {q : ℝ → H.E}
    (J : H.E →ₗᵢ[ℝ] H.E) (hJ : ∀ z : ℂ, ∀ y, J (z • y) = (star z) • J y)
    (hReal : ∀ x, J (q x) = q x) (hq : StronglyMeasurable q) (hi : Integrable q)
    (h₂ : MemLp q 2 volume) (hSupp : support q ⊆ Icc a b)
    (hFinite : areaEnclosureFractionalEnergy q ≠ ⊤) :
    ∃ hK : MemLp (areaEnclosureChiral c a b q) 2 (volume.restrict (Ioi 0)),
      ‖hK.toLp _‖^2 = (2*Real.pi*c.hbar)⁻¹ * (areaEnclosureFractionalEnergy q).toReal := by
  let K := areaEnclosureChiral c a b q
  have hF := (areaEnclosureCompactFourier_differentiable
    (a := a) (b := b) (q := q) hi.integrableOn).continuous.comp Complex.continuous_ofReal
  have hK : Continuous K := by
    have hS : Continuous (fun p : ℝ => Real.sqrt (2*p/c.hbar)) := by fun_prop
    exact hS.smul hF
  have hForm := areaEnclosureChiral_norm c J hJ hReal hq hi h₂ hSupp
  have hSquare : Integrable (fun p => ‖K p‖^2) (volume.restrict (Ioi 0)) := by
    apply (lintegral_ofReal_ne_top_iff_integrable (hK.norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun p => sq_nonneg ‖K p‖)).mp
    change (∫⁻ p in Ioi (0 : ℝ), ENNReal.ofReal (‖K p‖^2)) ≠ ⊤
    rw [hForm]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFinite
  have hKLp := (memLp_two_iff_integrable_sq_norm hK.aestronglyMeasurable).mpr hSquare
  refine ⟨hKLp, ?_⟩
  let u := hKLp.toLp K
  have hIntegral : ‖u‖^2 = ∫ p in Ioi (0 : ℝ), ‖K p‖^2 := by
    have hNorm : ‖u‖ = Real.sqrt (∫ p in Ioi (0 : ℝ), ‖u p‖^2) := by
      rw [Lp.norm_def, toReal_eLpNorm,
        lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp)
          (Lp.aestronglyMeasurable u), Real.sqrt_eq_rpow]
      norm_num [Real.rpow_natCast]
    rw [hNorm, Real.sq_sqrt (integral_nonneg fun p => sq_nonneg ‖u p‖)]
    apply integral_congr_ae
    filter_upwards [hKLp.coeFn_toLp] with p hp
    rw [show u p = K p from hp]
  have hNonneg (p : ℝ) : 0 ≤ ‖K p‖^2 := sq_nonneg _
  rw [hIntegral, ← ENNReal.toReal_ofReal (integral_nonneg hNonneg),
    ofReal_integral_eq_lintegral_ofReal hSquare (ae_of_all _ hNonneg), hForm,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal]
  exact inv_nonneg.mpr (mul_nonneg (by positivity) c.quantum.le)

end QG.Scalar.Laboratory
