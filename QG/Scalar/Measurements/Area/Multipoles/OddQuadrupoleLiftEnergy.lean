import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleInverse
import QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorNormalization

/-! Polar momentum integration for the normalized odd tensor lift. -/

noncomputable section
open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Barriers
open scoped ComplexConjugate ENNReal Matrix

namespace QG.Scalar.Laboratory

open private oddQuadrupoleDirection oddQuadrupoleLift from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleInverse
open private dipoleRadial from QG.Scalar.Measurements.Area.Multipoles.DipoleReconstruction
open private weightedDipoleRadial from QG.Scalar.Measurements.Area.Multipoles.DipoleAdmission

private theorem oddQuadrupoleLift_radial_norm (H : Harmonics) (j : Fin 5) {R : ℝ → ℂ}
    (h : Amplitude (oddQuadrupoleLift H j R)) :
    IntegrableOn (fun r => r^2 * ‖R r‖^2) (Ioi 0) ∧
      normAmp (oddQuadrupoleLift H j R)^2 = ∫ r in Ioi (0 : ℝ), r^2 * ‖R r‖^2 := by
  let f := oddQuadrupoleLift H j R
  let V (k : Space3) := ∑ a : Component, ‖f k a‖^2
  have hV : Integrable V := integrable_finsetSum _ fun a _ =>
    (memLp_two_iff_integrable_sq_norm (h.1 a).aestronglyMeasurable).mp (h.1 a)
  have hC : pairAmp f f = ((∫ k, V k : ℝ) : ℂ) := by
    calc
      pairAmp f f = ∫ k, (V k : ℂ) := by
        unfold pairAmp
        apply integral_congr_ae
        exact ae_of_all _ fun k => by
          simp only [V, Complex.ofReal_sum, Complex.conj_mul', Complex.ofReal_pow]
      _ = _ := integral_complex_ofReal
  have hNorm : normAmp f ^ 2 = ∫ k, V k := by
    rw [normAmp, hC, Complex.ofReal_re, Real.sq_sqrt (integral_nonneg fun _ => Finset.sum_nonneg
      (fun _ _ => sq_nonneg _))]
  let e := (homeomorphUnitSphereProd Space3).toMeasurableEquiv
  have hm := (volume : Measure Space3).measurePreserving_homeomorphUnitSphereProd
  have hd : Module.finrank ℝ Space3 - 1 = 2 := by simp [Space3]
  rw [hd] at hm
  have hP : Integrable (fun p : Angle × Ioi (0 : ℝ) => V (p.2.val • p.1.val))
      (solid.prod (Measure.volumeIoiPow 2)) := by
    have hV' := (integrableOn_iff_comap_subtypeVal
      (measurableSet_singleton (0 : Space3)).compl).mp hV.integrableOn
    exact ((hm.symm e).integrable_comp_emb e.symm.measurableEmbedding
      (g := V ∘ Subtype.val)).mpr hV'
  have hAngular (r : ℝ) (hr : 0 < r) : (∫ n : Angle, V (r • n.val) ∂solid) = ‖R r‖^2 := by
    have hp (n : Angle) :
        V (r • n.val) = dot3 (tensorHarmonic H (oddQuadrupoleMode j) n.val)
          (tensorHarmonic H (oddQuadrupoleMode j) n.val) * ‖R r‖^2 := by
      have hn := mem_sphere_zero_iff_norm.mp n.property
      simp only [V, f, oddQuadrupoleLift, oddQuadrupoleDirection, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, norm_zero,
        zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero, add_zero,
        norm_smul, hn, mul_one, Real.norm_of_nonneg hr.le, smul_smul, inv_mul_cancel₀ hr.ne',
        one_smul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        dot3, Finset.sum_mul]
      simp only [pow_two]
    have hj : (oddQuadrupoleMode j).type ≠ .scalar := by change Species.odd ≠ Species.scalar; decide
    simp_rw [hp]
    rw [integral_mul_const, tensorHarmonic_orthogonal H _ _ hj hj, ite_eq_left ⟨rfl,rfl,rfl⟩, one_mul]
  have hR : Integrable (fun r : Ioi (0 : ℝ) => ‖R r.val‖^2) (Measure.volumeIoiPow 2) := by
    let : IsFiniteMeasure solid := by unfold solid; infer_instance
    apply hP.integral_prod_right.congr
    exact ae_of_all _ fun r => hAngular r.val r.property
  have hp : Measurable (fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.val^2)) :=
    ENNReal.measurable_ofReal.comp (measurable_subtype_coe.pow_const 2)
  refine ⟨?_, ?_⟩
  · unfold Measure.volumeIoiPow at hR
    have h' := (integrable_withDensity_iff_integrable_smul' hp
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hR
    apply (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr
    change Integrable (fun r : Ioi (0 : ℝ) => r.val^2 * ‖R r.val‖^2)
      ((volume : Measure ℝ).comap Subtype.val)
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul] using h'
  · have he := (hm.symm e).integral_comp' (fun k => V k.val)
    rw [integral_subtype_comap (measurableSet_singleton _).compl V, restrict_compl_singleton] at he
    let : IsFiniteMeasure solid := by unfold solid; infer_instance
    rw [hNorm, ← he]
    change (∫ p : Angle × Ioi (0 : ℝ), V (p.2.val • p.1.val) ∂solid.prod (Measure.volumeIoiPow 2)) = _
    rw [integral_prod_symm _ hP]
    have hRay : (fun r : Ioi (0 : ℝ) => ∫ n : Angle, V (r.val • n.val) ∂solid) =
        fun r => ‖R r.val‖^2 := funext fun r => hAngular r.val r.property
    rw [hRay]
    simp only [Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul ((measurable_subtype_coe.pow_const _).real_toNNReal),
      integral_subtype_comap measurableSet_Ioi
        (fun r : ℝ => Real.toNNReal (r^2) • ‖R r‖^2)]
    simp [NNReal.smul_def, max_eq_left (sq_nonneg _)]

private theorem weightedOddQuadrupoleRadial_eq (c : Constants) (H : Harmonics) (I : Band)
    (j : Fin 5) (g : ℝ → ℝ) (m : ℕ) :
    xWeight m (toEnergy c (oddQuadrupoleAmplitude c H I j g)) =
      oddQuadrupoleLift H j (weightedDipoleRadial c I (transform1 (oddQuadrupoleLine I g)) m) := by
  funext k a
  rcases a with ⟨u,v⟩ | ⟨⟩
  · simp only [oddQuadrupoleAmplitude, oddQuadrupoleLift, xWeight, toEnergy, weightedAmp,
      Pi.smul_apply, Sum.elim_inl, weightedDipoleRadial, bracket, Complex.real_smul]
    ring
  · simp [oddQuadrupoleAmplitude, oddQuadrupoleLift, xWeight, toEnergy, weightedAmp]

end QG.Scalar.Laboratory
