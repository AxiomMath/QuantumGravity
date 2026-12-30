import QG.ScalarModel.BlackHoles.Flight
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Matrix representations of the two optical forms on the finite guide space. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Records
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven MeasureTheory Set Filter

variable {d : Mesh} {R : ℝ}

private def momentum : Wave →ₗ[ℂ] Wave where
  toFun f k := k * f k
  map_add' f g := funext fun k => mul_add _ _ _
  map_smul' c f := funext fun k => by
    change (k : ℂ) * (c * f k) = c * ((k : ℂ) * f k)
    ring

private theorem momentum_apply (f : Wave) (k : ℝ) : momentum f k = k * f k := rfl

private theorem optical_band_integrable {f : Wave} (hf : positiveBand f) :
    Integrable f :=
  (hf.1 0).continuous.integrable_of_hasCompactSupport hf.2.1

private theorem optical_momentum_band {f : Wave} (hf : positiveBand f) :
    positiveBand (momentum f) := by
  have hs : tsupport (momentum f) ⊆ tsupport f := tsupport_mul_subset_right
  exact ⟨fun m => Complex.ofRealCLM.contDiff.mul (hf.1 m),
    hf.2.1.of_isClosed_subset isClosed_closure hs, hs.trans hf.2.2⟩

private theorem optical_cis_continuous : Continuous cis := by
  unfold cis
  fun_prop

private theorem optical_osc_integrable {f : Wave} (hf : Integrable f) (x : ℝ) :
    Integrable (fun k => cis (x * k) * f k) := by
  apply hf.norm.mono'
  · exact (optical_cis_continuous.comp (by fun_prop)).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · exact ae_of_all _ fun k => by simp only [norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul,
      le_rfl]

private theorem optical_Bplus_continuous {f : Wave} (hf : Integrable f) :
    Continuous (Bplus f) := by
  unfold Bplus
  refine Continuous.div_const (continuous_of_dominated
    (bound := fun k => ‖f k‖) ?_ ?_ hf.norm ?_) _
  · exact fun x => (optical_osc_integrable hf x).aestronglyMeasurable
  · exact fun x => ae_of_all _ fun k => by
      simp only [norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul, le_rfl]
  · exact ae_of_all _ fun k => (optical_cis_continuous.comp (by fun_prop)).mul continuous_const

private theorem optical_Bplus_add {f g : Wave} (hf : Integrable f) (hg : Integrable g) :
    Bplus (f + g) = Bplus f + Bplus g := by
  funext x
  simp only [Bplus, Pi.add_apply, mul_add]
  rw [integral_add (optical_osc_integrable hf x) (optical_osc_integrable hg x), add_div]

private theorem optical_Bplus_smul (c : ℂ) (f : Wave) :
    Bplus (c • f) = c • Bplus f := by
  funext x
  have h (k : ℝ) : cis (x * k) * (c • f) k = c * (cis (x * k) * f k) := by
    change _ * (c * f k) = _
    ring
  change (∫ k, cis (x * k) * (c • f) k) / Real.sqrt (2 * Real.pi) =
    c * ((∫ k, cis (x * k) * f k) / Real.sqrt (2 * Real.pi))
  simp only [h, integral_const_mul, mul_div_assoc]

private def opticalWeight (a : Aperture d R) (x : ℝ) : ℂ :=
  ((2 * a.cut (x / Lw d R) * Real.log (x / Lw d R) : ℝ) : ℂ)

private theorem opticalWeight_continuous (a : Aperture d R) : Continuous (opticalWeight a) := by
  have hw : Continuous (fun x : ℝ => 2 * a.cut x * Real.log x) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x = 0
    · subst x
      apply (continuousAt_const (x := (0 : ℝ)) (y := (0 : ℝ))).congr
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 0.6 by norm_num)] with y hy
      have hz : a.cut y = 0 := image_eq_zero_of_notMem_tsupport
        fun hs => (not_le_of_gt hy) (a.plateau.2.2.2 hs).1
      simp [hz]
    · exact ((continuousAt_const.mul (a.plateau.1 0).continuous.continuousAt).mul
        (Real.continuousAt_log hx))
  exact Complex.continuous_ofReal.comp (hw.comp (continuous_id.div_const _))

private theorem opticalWeight_compact (a : Aperture d R) (hR : 0 < R) :
    HasCompactSupport (opticalWeight a) := by
  have hcut : HasCompactSupport a.cut :=
    isCompact_Icc.of_isClosed_subset isClosed_closure a.plateau.2.2.2
  have hL : 0 < Lw d R := Real.rpow_pos_of_pos hR _
  have hscale : HasCompactSupport (fun x : ℝ => a.cut (x / Lw d R)) := by
    simpa only [smul_eq_mul, div_eq_inv_mul] using hcut.comp_smul (inv_ne_zero hL.ne')
  refine hscale.of_isClosed_subset isClosed_closure (closure_mono ?_)
  intro x hx
  change a.cut (x / Lw d R) ≠ 0
  intro hz
  exact hx (by simp [opticalWeight, hz])

private def opticalZIntegrand (a : Aperture d R) (f g : Wave) (x : ℝ) : ℂ :=
  opticalWeight a x * (conj (Bplus (momentum f) x) * Bplus g x +
    conj (Bplus f x) * Bplus (momentum g) x)

private theorem opticalZIntegrand_integrable (a : Aperture d R) (hR : 0 < R)
    {f g : Wave} (hf : positiveBand f) (hg : positiveBand g) :
    Integrable (opticalZIntegrand a f g) := by
  have hf₀ := optical_Bplus_continuous (optical_band_integrable hf)
  have hg₀ := optical_Bplus_continuous (optical_band_integrable hg)
  have hf₁ := optical_Bplus_continuous (optical_band_integrable (optical_momentum_band hf))
  have hg₁ := optical_Bplus_continuous (optical_band_integrable (optical_momentum_band hg))
  refine Continuous.integrable_of_hasCompactSupport ?_ (opticalWeight_compact a hR).mul_right
  exact (opticalWeight_continuous a).mul
    (((Complex.continuous_conj.comp hf₁).mul hg₀).add ((Complex.continuous_conj.comp hf₀).mul hg₁))

private theorem optical_z_eq (a : Aperture d R) (f g : Wave) :
    zForm a f g = -(∫ x, opticalZIntegrand a f g x) / 2 := rfl

private theorem optical_z_add_right (a : Aperture d R) (hR : 0 < R)
    {f g w : Wave} (hf : positiveBand f) (hg : positiveBand g) (hw : positiveBand w) :
    zForm a f (g + w) = zForm a f g + zForm a f w := by
  have h : opticalZIntegrand a f (g + w) = opticalZIntegrand a f g + opticalZIntegrand a f w := by
    funext x
    simp only [opticalZIntegrand, map_add, Pi.add_apply,
      optical_Bplus_add (optical_band_integrable hg) (optical_band_integrable hw),
      optical_Bplus_add (optical_band_integrable (optical_momentum_band hg))
        (optical_band_integrable (optical_momentum_band hw))]
    ring
  simp only [optical_z_eq, h, Pi.add_apply]
  rw [integral_add (opticalZIntegrand_integrable a hR hf hg) (opticalZIntegrand_integrable a hR hf hw)]
  ring

private theorem optical_z_smul_right (a : Aperture d R) (c : ℂ) (f g : Wave) :
    zForm a f (c • g) = c * zForm a f g := by
  have h (x : ℝ) : opticalZIntegrand a f (c • g) x = c * opticalZIntegrand a f g x := by
    simp only [opticalZIntegrand, map_smul, optical_Bplus_smul, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [optical_z_eq, h, integral_const_mul]
  ring

private theorem optical_z_conj (a : Aperture d R) (f g : Wave) :
    conj (zForm a g f) = zForm a f g := by
  simp only [optical_z_eq, map_div₀, map_neg, map_ofNat, ← integral_conj]
  congr 2
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [opticalZIntegrand, opticalWeight, map_mul, map_add, Complex.conj_ofReal,
      Complex.conj_conj]
    ring

private theorem optical_energy_integrable {f g : Wave} (hf : positiveBand f)
    (hg : positiveBand g) :
    IntegrableOn (fun k => conj (f k) * momentum g k) (Ioi 0) := by
  have hc := (optical_momentum_band hg).1 0 |>.continuous
  exact (((Complex.continuous_conj.comp (hf.1 0).continuous).mul hc).integrable_of_hasCompactSupport
    (optical_momentum_band hg).2.1.mul_left).integrableOn

private theorem optical_energy_add_right {f g w : Wave} (hf : positiveBand f)
    (hg : positiveBand g) (hw : positiveBand w) :
    waveGram f (momentum (g + w)) = waveGram f (momentum g) + waveGram f (momentum w) := by
  simp only [waveGram, map_add, Pi.add_apply, mul_add]
  exact integral_add (optical_energy_integrable hf hg) (optical_energy_integrable hf hw)

private theorem optical_energy_smul_right (c : ℂ) (f g : Wave) :
    waveGram f (momentum (c • g)) = c * waveGram f (momentum g) := by
  simp only [waveGram, map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm (conj (f _)) c,
    integral_const_mul]

private theorem optical_energy_conj (f g : Wave) :
    conj (waveGram g (momentum f)) = waveGram f (momentum g) := by
  rw [waveGram, waveGram, ← integral_conj]
  apply integral_congr_ae
  exact ae_of_all _ fun k => by
    simp only [momentum_apply, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    ring

private theorem optical_form_operator {n : ℕ}
    (P : (Dits n).E → ((Dits n).E →ₗ[ℂ] ℂ))
    (hP : ∀ u v, conj (P v u) = P u v) :
    ∃ T : Op (Dits n), IsSelfAdjoint T ∧ ∀ u v, ⟪u, T v⟫_ℂ = P u v := by
  let e := EuclideanSpace.basisFun (Fin n) ℂ
  let T : Op (Dits n) := ∑ j : Fin n, (P (e j)).toContinuousLinearMap.smulRight (e j)
  have hT (u v : (Dits n).E) : ⟪u, T v⟫_ℂ = P u v := by
    calc
      _ = ∑ j : Fin n, ⟪u, e j⟫_ℂ * P (e j) v := by
        simp only [T, sum_apply, ContinuousLinearMap.smulRight_apply, inner_sum,
          inner_smul_right, mul_comm]
        exact Finset.sum_congr rfl fun _ _ => rfl
      _ = conj (P v (∑ j : Fin n, ⟪e j, u⟫_ℂ • e j)) := by
        simp only [map_sum, map_smul, smul_eq_mul, map_mul, inner_conj_symm, hP]
      _ = _ := by rw [e.sum_repr', hP]
  refine ⟨T, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr ?_, hT⟩
  intro u v
  change ⟪T u, v⟫_ℂ = ⟪u, T v⟫_ℂ
  rw [← inner_conj_symm, hT, hP, hT]

/-- The energy and optical transport forms have bounded operator representatives
on every finite positive-band family. -/
theorem optical_forms (a : Aperture d R) (hR : 0 < R) {n : ℕ}
    (V : (Dits n).E →ₗ[ℂ] Wave) (hb : ∀ u, positiveBand (V u)) :
    ∃ H Z : Op (Dits n), IsSelfAdjoint Z ∧ ∀ u v,
      ⟪u, H v⟫_ℂ = waveGram (V u) (fun k => k * V v k) ∧
      ⟪u, Z v⟫_ℂ = zForm a (V u) (V v) := by
  let E (u : (Dits n).E) : (Dits n).E →ₗ[ℂ] ℂ :=
    { toFun := fun v => waveGram (V u) (momentum (V v))
      map_add' := fun v w => by
        rw [map_add V]
        exact optical_energy_add_right (hb u) (hb v) (hb w)
      map_smul' := fun c v => by
        rw [map_smul V]
        exact optical_energy_smul_right c (V u) (V v) }
  let P (u : (Dits n).E) : (Dits n).E →ₗ[ℂ] ℂ :=
    { toFun := fun v => zForm a (V u) (V v)
      map_add' := fun v w => by
        rw [map_add]
        exact optical_z_add_right a hR (hb u) (hb v) (hb w)
      map_smul' := fun c v => by
        rw [map_smul]
        exact optical_z_smul_right a c (V u) (V v) }
  obtain ⟨H, _, hH⟩ := optical_form_operator E (fun u v => optical_energy_conj (V u) (V v))
  obtain ⟨Z, hZ, hP⟩ := optical_form_operator P (fun u v => optical_z_conj a (V u) (V v))
  exact ⟨H, Z, hZ, fun u v => ⟨hH u v, hP u v⟩⟩

end QG.Scalar.Records
