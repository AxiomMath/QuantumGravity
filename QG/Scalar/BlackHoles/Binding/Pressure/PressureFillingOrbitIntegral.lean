import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralSpectral

/-! Integrating the actual translation representation against a Fourier profile. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Boson QG.Recognition QG.Spectral Set
open scoped InnerProductSpace

namespace QG.Scalar.Binding.PressureFillingOrbitIntegral

variable {c : Constants} (x : Realized c)
variable {Z : Type*} [TopologicalSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] {ν : Measure Z}

/-- Applying a spectral character at the physical address of each offset. -/
def orbitIntegrand (a : Z → Four) (w : Z → ℂ) (v : x.H.E) (z : Z) : x.H.E :=
  w z • (freeOrbit x.F c.quantum).V (a z) v

theorem orbitIntegrand_integrable {a : Z → Four} {w : Z → ℂ} (ha : Continuous a)
    (hw : Continuous w) (hwI : Integrable w ν) (v : x.H.E) :
    Integrable (orbitIntegrand x a w v) ν := by
  have hc : Continuous (orbitIntegrand x a w v) :=
    hw.smul (((freeOrbit x.F c.quantum).strong v).comp ha)
  refine (hwI.norm.mul_const ‖v‖).mono' hc.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  simp only [orbitIntegrand, norm_smul, LinearIsometryEquiv.norm_map]
  exact le_rfl

private def integratedOrbit {a : Z → Four} {w : Z → ℂ} (ha : Continuous a)
    (hw : Continuous w) (hwI : Integrable w ν) : x.H.E →ₗ[ℂ] x.H.E where
  toFun v := ∫ z, orbitIntegrand x a w v z ∂ν
  map_add' v u := by
    simp only [orbitIntegrand, map_add, smul_add]
    exact integral_add (orbitIntegrand_integrable x ha hw hwI v)
      (orbitIntegrand_integrable x ha hw hwI u)
  map_smul' b v := by
    change (∫ z, orbitIntegrand x a w (b • v) z ∂ν) = b • ∫ z, orbitIntegrand x a w v z ∂ν
    simp_rw [orbitIntegrand, map_smul, smul_comm (w _) b]
    exact integral_smul b _

private theorem integrable_character_product [SigmaFinite ν] {a : Z → Four} {w : Z → ℂ}
    (ha : Continuous a) (hw : Continuous w) (hwI : Integrable w ν)
    (μ : Measure Four) [IsFiniteMeasure μ] :
    Integrable (fun p : Z × Four => w p.1 * character c.hbar (a p.1) p.2) (ν.prod μ) := by
  let G (z : Z) (q : Four) := w z * character c.hbar (a z) q
  have hphase : Continuous (fun p : Z × Four => character c.hbar (a p.1) p.2) := by
    unfold character
    fun_prop
  have hG : Continuous (Function.uncurry G) := (hw.comp continuous_fst).mul hphase
  have hGnorm (z : Z) (q : Four) : ‖G z q‖ = ‖w z‖ := by
    dsimp only [G]
    rw [norm_mul, character, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  refine (integrable_prod_iff hG.aestronglyMeasurable).mpr ⟨ae_of_all _ fun z => ?_, ?_⟩
  · exact (integrable_const ‖w z‖).mono'
      ((hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (ae_of_all _ fun q => le_of_eq (hGnorm z q))
  · simp_rw [Function.uncurry_apply_pair, hGnorm, integral_const, smul_eq_mul]
    exact hwI.norm.const_mul _

private theorem orbit_diag [SigmaFinite ν] {a : Z → Four} {w : Z → ℂ}
    (ha : Continuous a) (hw : Continuous w) (hwI : Integrable w ν)
    {f : Four → ℂ} (hf : IsBoundedBorel f)
    (hSymbol : ∀ q, f q = ∫ z, w z * character c.hbar (a z) q ∂ν) (v : x.H.E) :
    ⟪v, integratedOrbit x ha hw hwI v⟫_ℂ = ⟪v, x.F.charge.bounded f v⟫_ℂ := by
  let μ := x.F.charge.law v
  let : IsFiniteMeasure μ := x.F.charge.finite v
  change ⟪v, ∫ z, orbitIntegrand x a w v z ∂ν⟫_ℂ = _
  rw [← integral_inner (orbitIntegrand_integrable x ha hw hwI v), boundedDiag _ hf]
  calc
    (∫ z, ⟪v, orbitIntegrand x a w v z⟫_ℂ ∂ν) =
        ∫ z, (∫ q, w z * character c.hbar (a z) q ∂μ) ∂ν := by
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        dsimp only
        rw [orbitIntegrand, inner_smul_right, (freeOrbit x.F c.quantum).spectral,
          boundedDiag _ (charBB _ _), integral_const_mul]
    _ = ∫ q, (∫ z, w z * character c.hbar (a z) q ∂ν) ∂μ :=
      integral_integral_swap (integrable_character_product ha hw hwI μ)
    _ = _ := integral_congr_ae (ae_of_all _ fun q => (hSymbol q).symm)

/-- A bounded spectral multiplier with an integrable character representation
acts by the same Bochner integral of the realized translation representation. -/
theorem bounded_eq_orbit_integral [SigmaFinite ν] {a : Z → Four} {w : Z → ℂ}
    (ha : Continuous a) (hw : Continuous w) (hwI : Integrable w ν)
    {f : Four → ℂ} (hf : IsBoundedBorel f)
    (hSymbol : ∀ q, f q = ∫ z, w z * character c.hbar (a z) q ∂ν) (v : x.H.E) :
    x.F.charge.bounded f v = ∫ z, orbitIntegrand x a w v z ∂ν := by
  change x.F.charge.bounded f v = integratedOrbit x ha hw hwI v
  apply ext_inner_left ℂ
  intro u
  rw [polarPair u v (x.F.charge.bounded f u), polarPair u v (integratedOrbit x ha hw hwI u)]
  simp only [← map_add, ← map_sub, ← map_smul, orbit_diag x ha hw hwI hf hSymbol]

end QG.Scalar.Binding.PressureFillingOrbitIntegral
