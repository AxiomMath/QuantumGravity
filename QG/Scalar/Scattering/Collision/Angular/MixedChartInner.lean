import QG.Scalar.Scattering.Collision.Angular.MixedChartInjection

/-! Exact Hilbert pairing in the ordered angular chart. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

private theorem measurable_cartesian_two (c : Constants) {u : Sector 2} {i : Spins 2}
    (hu : Measurable (fun p => u p i)) : Measurable (fun k => cartesian c u k i) := by
  have hj : Measurable (fun k : Shell 2 => (jac c (c.hbar • k) : ℂ)) := by unfold jac; fun_prop
  exact (hu.comp (measurable_const_smul _)).div hj

theorem sectorInner_cartesian_two (c : Constants) {u v : Sector 2}
    (hu : ∀ i, Measurable (fun k => u k i)) (hv : ∀ i, Measurable (fun k => v k i)) :
    sectorInner (cartesian c u) (cartesian c v) =
      ∫ p, ∑ i, conj (u p i) * v p i ∂occupationPacketMeasure 0 := by
  let b (p : Shell 2) : Shell 2 := c.hbar⁻¹ • p
  let W (p : Shell 2) : ℝ≥0∞ := ENNReal.ofReal (jac c p ^ 2)
  let μ := occupationPacketMeasure 0
  have hB : Measurable b := measurable_const_smul _
  have hW : Measurable W := by unfold W jac; fun_prop
  have hmap : (μ.withDensity W).map b = volume := by
    apply Measure.ext_of_lintegral
    intro H hH
    rw [lintegral_map hH hB]
    change (∫⁻ p, (H ∘ b) p ∂μ.withDensity W) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ hW (hH.comp hB)]
    exact lintegral_occupationPacketMeasure_cartesian c 0 hH
  let F (k : Shell 2) := ∑ i, conj (cartesian c u k i) * cartesian c v k i
  have hF : Measurable F := Finset.measurable_sum _ fun i _ =>
    (Complex.continuous_conj.measurable.comp (measurable_cartesian_two c (hu i))).mul
      (measurable_cartesian_two c (hv i))
  change (∫ k, F k ∂volume) = _
  conv_lhs => rw [← hmap, integral_map hB.aemeasurable hF.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hW (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  have hlegs : ∀ᵐ p : Shell 2 ∂μ, ∀ j, p j ≠ 0 :=
    (ae_shell_leg_ne_zero 2).filter_mono
      (withDensity_absolutelyContinuous volume (fun p => ENNReal.ofReal (onShell p))).ae_le
  filter_upwards [hlegs] with p hp
  have hj : 0 < jac c p := by
    unfold jac
    exact Finset.prod_pos fun i _ => Real.sqrt_pos.mpr
      (div_pos (mul_pos (by positivity) (norm_pos_iff.mpr (hp i))) (pow_pos c.quantum _))
  have hcart (w : Sector 2) (i : Spins 2) : cartesian c w (b p) i = w p i / jac c p := by
    simp only [cartesian, b, smul_inv_smul₀ c.quantum.ne']
  simp only [W, ENNReal.toReal_ofReal (sq_nonneg _), F, hcart, Complex.real_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_pow, map_div₀, Complex.conj_ofReal]
  field_simp [Complex.ofReal_ne_zero.mpr hj.ne']

/-- Cartesian square integrability is equivalent to square integrability
of the angular components on their physical common-total measure. -/
theorem mixedChart_memLp (c : Constants) {f : Four → Angular}
    (hf : ∀ i, Measurable (fun z : Four × Angle => f z.1 z.2 i))
    (hf₂ : Ordered (cartesian c (mixedChartLabel f))) (j : Hel) :
    MemLp (fun z : Four × Angle => f z.1 z.2 j) 2 mixedChartMeasure := by
  have htotal : (∫⁻ k, ENNReal.ofReal (∑ i, ‖cartesian c (mixedChartLabel f) k i‖ ^ 2)) < ⊤ := by
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    rw [lintegral_finsetSum _ fun i _ => (measurable_cartesian_two c
      (measurable_mixedChartLabel hf i)).norm.pow_const 2 |>.ennreal_ofReal]
    exact ENNReal.sum_lt_top.mpr fun i _ => (memLp_two_iff_ofReal_sq
      (measurable_cartesian_two c (measurable_mixedChartLabel hf i))).mp (hf₂.1 i)
  rw [lintegral_mixedChartLabel_norm_sq c hf] at htotal
  have hchart : (∫⁻ z : Four × Angle, ENNReal.ofReal (∑ j, ‖f z.1 z.2 j‖ ^ 2)
      ∂mixedChartMeasure) < ⊤ := by
    exact (le_mul_of_one_le_left' (by norm_num)).trans_lt htotal
  apply (memLp_two_iff_ofReal_sq (hf j)).mpr
  exact (lintegral_mono fun z => ENNReal.ofReal_le_ofReal
    (Finset.single_le_sum (fun i _ => sq_nonneg ‖f z.1 z.2 i‖) (Finset.mem_univ j))).trans_lt hchart

theorem integrable_mixedChart_inner (c : Constants) {f g : Four → Angular}
    (hf : ∀ i, Measurable (fun z : Four × Angle => f z.1 z.2 i))
    (hg : ∀ i, Measurable (fun z : Four × Angle => g z.1 z.2 i))
    (hf₂ : Ordered (cartesian c (mixedChartLabel f)))
    (hg₂ : Ordered (cartesian c (mixedChartLabel g))) :
    Integrable (fun z : Four × Angle => ∑ j, conj (f z.1 z.2 j) * g z.1 z.2 j) mixedChartMeasure :=
  integrable_finsetSum _ fun j _ => (mixedChart_memLp c hf hf₂ j).star.integrable_mul
    (mixedChart_memLp c hg hg₂ j)

/-- The physical two-body injection is isometric in the canonical common
total and angle measure on screened ordered scalar–tensor sections. -/
theorem inject_mixedChartLabel_inner {c : Constants} {x : Realized c} (p : Packets x)
    {f g : Four → Angular}
    (hf : ∀ i, Measurable (fun z : Four × Angle => f z.1 z.2 i))
    (hg : ∀ i, Measurable (fun z : Four × Angle => g z.1 z.2 i))
    (hf₂ : Ordered (cartesian c (mixedChartLabel f)))
    (hg₂ : Ordered (cartesian c (mixedChartLabel g))) :
    ⟪p.inject 2 (mixedChartLabel f), p.inject 2 (mixedChartLabel g)⟫_ℂ =
      ∫ z : Four × Angle, ∑ j, conj (f z.1 z.2 j) * g z.1 z.2 j ∂mixedChartMeasure := by
  rw [inject_inner p hf₂ hg₂, sectorInner_mixedChartLabel c hf₂ hg₂,
    sectorInner_cartesian_two c (measurable_mixedChartLabel hf) (measurable_mixedChartLabel hg)]
  let F (p : Shell 2) := ∑ i, conj (mixedChartLabel f p i) * mixedChartLabel g p i
  have hF : Measurable F := Finset.measurable_sum _ fun i _ =>
    (Complex.continuous_conj.measurable.comp (measurable_mixedChartLabel hf i)).mul
      (measurable_mixedChartLabel hg i)
  change (1 / 2 : ℂ) * (∫ p, F p ∂occupationPacketMeasure 0) = _
  rw [occupationPacketMeasure_two_chart, integral_map measurable_boostedRestPair.aemeasurable
    hF.aestronglyMeasurable, ← integral_const_mul]
  have hcone : ∀ᵐ z : Four × Angle ∂mixedChartMeasure, z.1 ∈ futureCone :=
    Measure.ae_smul_measure (Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem isOpen_futureCone.measurableSet)) _
  apply integral_congr_ae
  filter_upwards [hcone] with z hz
  have hslots : F (boostedRestPair z.1 z.2) =
      ∑ j : Hel, conj (mixedChartLabel f (boostedRestPair z.1 z.2) ![sc, .inl j]) *
        mixedChartLabel g (boostedRestPair z.1 z.2) ![sc, .inl j] :=
    sum_scalarTensor_slots _ (fun i hi => by rw [mixedChartLabel_zero_off_slot g _ i hi, mul_zero])
  rw [hslots, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mixedChartLabel_boosted _ hz, map_mul, Complex.conj_ofReal]
  have hsqrt : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  linear_combination (1 / 2 : ℂ) * conj (f z.1 z.2 j) * g z.1 z.2 j * hsqrt

end QG.Scalar.Scattering
